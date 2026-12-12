import QuantifierPatterns

/-!
Kernel-checked paths for the fourth-level upper bounds.

These are syntactic derivations. A primitive names a mathematical reduction
proved in the paper or cited there. Derives.sound separates those mathematical
assumptions from the finite verification.
-/

namespace QP4.FiniteCover

inductive Mode where
  | many | di
  deriving DecidableEq, Repr

inductive Primitive : Mode → Pattern → Pattern → Prop where
  | kihara224 : Primitive .many [.a, .e] [.i]
  | kihara225 : Primitive .di [.e] [.i]
  | kihara422a : Primitive .many [.e, .e, .i] [.e, .a, .e]
  | kihara422b : Primitive .many [.e, .i, .e] [.e, .a, .e]
  | kihara423 : Primitive .many [.f, .i] [.f, .a, .e]
  | kihara424 : Primitive .many [.a, .e, .a] [.i, .e, .a]
  | kihara425 : Primitive .many [.i, .f] [.i, .a]
  | kihara43 : Primitive .di [.e, .a, .e] [.e, .f, .e]
  | kihara46 : Primitive .many [.a, .f, .a] [.i, .f, .a]
  | kihara47 : Primitive .many [.a, .f] [.i, .f]
  | repeatE (p : Pattern) : Primitive .di (.e :: p) (.i :: p)
  | repeatA (p : Pattern) : Primitive .di (.a :: p) (.f :: p)
  | finiteConjunction (p : Pattern) (h : Q.i ∉ p) : Primitive .many (.a :: p) (.i :: p)
  | terminalA : Primitive .di [.a] [.i]
  | delayedPositive : Primitive .many [.a, .f, .e] [.i, .i]

inductive Derives : Mode → Pattern → Pattern → Prop where
  | refl (m : Mode) (p : Pattern) : Derives m p p
  | trans {m p q r} : Derives m p q → Derives m q r → Derives m p r
  | absorbs (m : Mode) {p q} : Absorbs p q → Derives m p q
  | prefix {m p q} (pre : Pattern) : Derives m p q → Derives m (pre ++ p) (pre ++ q)
  | dual {p q} : Derives .di p q → Derives .di (QP4.dual p) (QP4.dual q)
  | relax {p q} : Derives .di p q → Derives .many p q
  | primitive {m p q} : Primitive m p q → Derives m p q

structure RuleModel (R : Mode → Pattern → Pattern → Prop) : Prop where
  refl : ∀ m p, R m p p
  trans : ∀ {m p q r}, R m p q → R m q r → R m p r
  absorbs : ∀ m {p q}, Absorbs p q → R m p q
  underPrefix : ∀ {m p q} (pre : Pattern), R m p q → R m (pre ++ p) (pre ++ q)
  dual : ∀ {p q}, R .di p q → R .di (QP4.dual p) (QP4.dual q)
  relax : ∀ {p q}, R .di p q → R .many p q
  primitive : ∀ {m p q}, Primitive m p q → R m p q

theorem Derives.sound {R : Mode → Pattern → Pattern → Prop} (rules : RuleModel R)
    {m p q} (h : Derives m p q) : R m p q := by
  induction h with
  | refl m p => exact rules.refl m p
  | trans _ _ hp hq => exact rules.trans hp hq
  | absorbs m hp => exact rules.absorbs m hp
  | «prefix» pre _ hp => exact rules.underPrefix pre hp
  | dual _ hp => exact rules.dual hp
  | relax _ hp => exact rules.relax hp
  | primitive hp => exact rules.primitive hp

theorem diStep {p q : Pattern} (h : Step p q) : Derives .di p q :=
  .absorbs .di (.step h (.refl _))

theorem normalized {m p q} (h : Derives m p q) :
    Derives m (normalize p) (normalize q) :=
  .trans (.absorbs m (normalize_absorbs p).2)
    (.trans h (.absorbs m (normalize_absorbs q).1))

/-- Repetition can be applied to a copy of a collapsed ordinary symbol. -/
theorem repeatAt {q j : Q}
    (rule : ∀ s, Primitive .di (q :: s) (j :: s))
    (keepLeft keepRight : Bool) (tail : Pattern) :
    Derives .di (q :: tail)
      ((if keepLeft then [q] else []) ++ [j] ++
        (if keepRight then [q] else []) ++ tail) := by
  cases keepLeft <;> cases keepRight
  · exact .primitive (rule tail)
  · exact .trans (diStep (.insert q (q :: tail))) (.primitive (rule (q :: tail)))
  · exact .trans (diStep (.insert q (q :: tail))) (.prefix [q] (.primitive (rule tail)))
  · exact .trans (diStep (.insert q (q :: tail)))
      (.trans (diStep (.insert q (q :: q :: tail)))
        (.prefix [q] (.primitive (rule (q :: tail)))))

theorem insertInside {q r : Q} (tail : Pattern) :
    Derives .di (q :: tail) (q :: r :: q :: tail) :=
  .trans (diStep (.insert q (q :: tail))) (.prefix [q] (diStep (.insert r (q :: tail))))

structure Entry (m : Mode) where
  word : Pattern
  representative : Pattern
  forward : Derives m word representative
  backward : Derives m representative word

private theorem cover_of_entries (m : Mode) (s : Side)
    (reps : List Pattern) (entries : List (Entry m))
    (hwords : (forms s).all (fun p => (entries.map Entry.word).contains p) = true)
    (hreps : entries.all (fun row => reps.contains row.representative) = true)
    (p : Pattern) (hp : p ∈ forms s) :
    ∃ r ∈ reps, Derives m p r ∧ Derives m r p := by
  have hword : p ∈ entries.map Entry.word :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hwords p hp)
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hword
  exact ⟨row.representative, List.contains_iff_mem.mp (List.all_eq_true.mp hreps row hrow),
    row.forward, row.backward⟩

private theorem cover_full {m : Mode} {s : Side} {reps : List Pattern}
    (cover : ∀ p, p ∈ forms s → ∃ r ∈ reps, Derives m p r ∧ Derives m r p)
    (p : Pattern) (hl : level p = 4) (hs : side p = some s) :
    ∃ r ∈ reps, Derives m p r ∧ Derives m r p := by
  obtain ⟨r, hr, hf, hb⟩ := cover (normalize p) (mem_forms p s hl hs)
  exact ⟨r, hr, .trans (.absorbs m (normalize_absorbs p).1) hf,
    .trans hb (.absorbs m (normalize_absorbs p).2)⟩

-- BEGIN GENERATED CERTIFICATES
private theorem coverEdge83 : Derives .di [.a, .e, .a, .e] [.a, .e, .a, .i, .e] :=
  normalized (Derives.prefix [.a, .e, .a] (diStep (.insert .i [.e])))

private theorem coverEdge86 : Derives .di [.a, .e, .a, .e] [.a, .e, .f, .a, .e] :=
  normalized (Derives.prefix [.a, .e] (diStep (.insert .f [.a, .e])))

private theorem coverEdge88 : Derives .di [.a, .e, .a, .e] [.a, .e, .f, .e] :=
  normalized (Derives.prefix [.a, .e] (repeatAt Primitive.repeatA false false [.e]))

private theorem coverEdge91 : Derives .many [.a, .e, .a, .e] [.a, .e, .i] :=
  normalized (Derives.prefix [.a, .e] (Derives.primitive (.kihara224)))

private theorem coverEdge93 : Derives .di [.a, .e, .a, .e] [.a, .i, .a, .e] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.a, .e]))

private theorem coverEdge94 : Derives .di [.a, .e, .a, .e] [.a, .i, .e, .a, .e] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .a, .e])))

private theorem coverEdge97 : Derives .many [.a, .e, .a, .e] [.i, .e, .a, .e] :=
  normalized (Derives.prefix [] (Derives.primitive (.finiteConjunction [.e, .a, .e] (by decide))))

private theorem coverEdge98 : Derives .di [.a, .e, .a, .i] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [.a, .e, .a] (diStep (.expandI [])))

private theorem coverEdge100 : Derives .di [.a, .e, .a, .i] [.a, .e, .f, .a, .i] :=
  normalized (Derives.prefix [.a, .e] (diStep (.insert .f [.a, .i])))

private theorem coverEdge103 : Derives .di [.a, .e, .a, .i] [.a, .i, .a, .i] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.a, .i]))

private theorem coverEdge104 : Derives .di [.a, .e, .a, .i] [.a, .i, .e, .a, .i] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .a, .i])))

private theorem coverEdge106 : Derives .di [.a, .e, .a, .i, .e] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [.a, .e, .a] (diStep (.expandI [.e])))

private theorem coverEdge107 : Derives .di [.a, .e, .a, .i, .e] [.a, .e, .f, .a, .i, .e] :=
  normalized (Derives.prefix [.a, .e] (diStep (.insert .f [.a, .i, .e])))

private theorem coverEdge110 : Derives .di [.a, .e, .a, .i, .e] [.a, .i, .a, .i, .e] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.a, .i, .e]))

private theorem coverEdge111 : Derives .di [.a, .e, .a, .i, .e] [.a, .i, .e, .a, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .a, .i, .e])))

private theorem coverEdge142 : Derives .di [.a, .e, .f, .a, .e] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [.a, .e] (diStep (.expandF [.a, .e])))

private theorem coverEdge151 : Derives .di [.a, .e, .f, .a, .e] [.a, .i, .e, .f, .a, .e] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .f, .a, .e])))

private theorem coverEdge154 : Derives .di [.a, .e, .f, .a, .e] [.a, .i, .f, .a, .e] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.f, .a, .e]))

private theorem coverEdge155 : Derives .many [.a, .e, .f, .a, .e] [.i, .e, .f, .a, .e] :=
  normalized (Derives.prefix [] (Derives.primitive (.finiteConjunction [.e, .f, .a, .e] (by decide))))

private theorem coverEdge156 : Derives .di [.a, .e, .f, .a, .i] [.a, .e, .a, .i] :=
  normalized (Derives.prefix [.a, .e] (diStep (.expandF [.a, .i])))

private theorem coverEdge159 : Derives .di [.a, .e, .f, .a, .i] [.a, .i, .e, .f, .a, .i] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .f, .a, .i])))

private theorem coverEdge161 : Derives .di [.a, .e, .f, .a, .i] [.a, .i, .f, .a, .i] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.f, .a, .i]))

private theorem coverEdge162 : Derives .di [.a, .e, .f, .a, .i, .e] [.a, .e, .a, .i, .e] :=
  normalized (Derives.prefix [.a, .e] (diStep (.expandF [.a, .i, .e])))

private theorem coverEdge164 : Derives .di [.a, .e, .f, .a, .i, .e] [.a, .i, .e, .f, .a, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .f, .a, .i, .e])))

private theorem coverEdge166 : Derives .di [.a, .e, .f, .a, .i, .e] [.a, .i, .f, .a, .i, .e] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.f, .a, .i, .e]))

private theorem coverEdge167 : Derives .di [.a, .e, .f, .e] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [.a, .e] (diStep (.expandF [.e])))

private theorem coverEdge173 : Derives .di [.a, .e, .f, .e] [.a, .i, .e, .f, .e] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .f, .e])))

private theorem coverEdge176 : Derives .di [.a, .e, .f, .e] [.a, .i, .f, .e] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.f, .e]))

private theorem coverEdge177 : Derives .many [.a, .e, .f, .e] [.i, .e, .f, .e] :=
  normalized (Derives.prefix [] (Derives.primitive (.finiteConjunction [.e, .f, .e] (by decide))))

private theorem coverEdge178 : Derives .di [.a, .e, .f, .i] [.a, .e, .a, .i] :=
  normalized (Derives.prefix [.a, .e] (diStep (.expandF [.i])))

private theorem coverEdge182 : Derives .di [.a, .e, .f, .i] [.a, .e, .f, .i, .e] :=
  normalized (Derives.prefix [.a, .e, .f, .i] (diStep (.insert .e [])))

private theorem coverEdge183 : Derives .di [.a, .e, .f, .i] [.a, .i, .e, .f, .i] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .f, .i])))

private theorem coverEdge185 : Derives .di [.a, .e, .f, .i] [.a, .i, .f, .i] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.f, .i]))

private theorem coverEdge186 : Derives .di [.a, .e, .f, .i, .e] [.a, .e, .a, .i, .e] :=
  normalized (Derives.prefix [.a, .e] (diStep (.expandF [.i, .e])))

private theorem coverEdge189 : Derives .di [.a, .e, .f, .i, .e] [.a, .i, .e, .f, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .f, .i, .e])))

private theorem coverEdge191 : Derives .di [.a, .e, .f, .i, .e] [.a, .i, .f, .i, .e] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.f, .i, .e]))

private theorem coverEdge192 : Derives .di [.a, .e, .i] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [.a, .e] (diStep (.expandI [])))

private theorem coverEdge195 : Derives .di [.a, .e, .i] [.a, .e, .a, .i] :=
  normalized (Derives.prefix [.a, .e] (diStep (.insert .a [.i])))

private theorem coverEdge196 : Derives .di [.a, .e, .i] [.a, .e, .f, .i] :=
  normalized (Derives.prefix [.a, .e] (diStep (.insert .f [.i])))

private theorem coverEdge197 : Derives .di [.a, .e, .i] [.a, .e, .i, .e] :=
  normalized (Derives.prefix [.a, .e, .i] (diStep (.insert .e [])))

private theorem coverEdge198 : Derives .di [.a, .e, .i] [.a, .i, .e, .i] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .i])))

private theorem coverEdge200 : Derives .di [.a, .e, .i] [.a, .i, .i] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.i]))

private theorem coverEdge201 : Derives .di [.a, .e, .i, .e] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [.a, .e] (diStep (.expandI [.e])))

private theorem coverEdge206 : Derives .di [.a, .e, .i, .e] [.a, .i, .e, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.insert .i [.e, .i, .e])))

private theorem coverEdge208 : Derives .di [.a, .e, .i, .e] [.a, .i, .i, .e] :=
  normalized (Derives.prefix [.a] (repeatAt Primitive.repeatE false false [.i, .e]))

private theorem coverEdge245 : Derives .di [.a, .f, .a, .e] [.a, .f, .a, .i, .e] :=
  normalized (Derives.prefix [.a, .f, .a] (diStep (.insert .i [.e])))

private theorem coverEdge248 : Derives .many [.a, .f, .a, .e] [.a, .f, .i] :=
  normalized (Derives.prefix [.a, .f] (Derives.primitive (.kihara224)))

private theorem coverEdge255 : Derives .di [.a, .f, .a, .i] [.a, .f, .a, .e] :=
  normalized (Derives.prefix [.a, .f, .a] (diStep (.expandI [])))

private theorem coverEdge260 : Derives .di [.a, .f, .a, .i, .e] [.a, .f, .a, .e] :=
  normalized (Derives.prefix [.a, .f, .a] (diStep (.expandI [.e])))

private theorem coverEdge274 : Derives .di [.a, .f, .i] [.a, .f, .a, .e] :=
  normalized (Derives.prefix [.a, .f] (diStep (.expandI [])))

private theorem coverEdge276 : Derives .di [.a, .f, .i] [.a, .f, .a, .i] :=
  normalized (Derives.prefix [.a, .f] (diStep (.insert .a [.i])))

private theorem coverEdge277 : Derives .di [.a, .f, .i] [.a, .f, .i, .e] :=
  normalized (Derives.prefix [.a, .f, .i] (diStep (.insert .e [])))

private theorem coverEdge281 : Derives .di [.a, .f, .i, .e] [.a, .f, .a, .e] :=
  normalized (Derives.prefix [.a, .f] (diStep (.expandI [.e])))

private theorem coverEdge318 : Derives .di [.a, .i, .a, .e] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.a, .e])))

private theorem coverEdge331 : Derives .di [.a, .i, .a, .i] [.a, .e, .a, .i] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.a, .i])))

private theorem coverEdge338 : Derives .di [.a, .i, .a, .i, .e] [.a, .e, .a, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.a, .i, .e])))

private theorem coverEdge390 : Derives .di [.a, .i, .e, .a, .e] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .a, .e])))

private theorem coverEdge404 : Derives .di [.a, .i, .e, .a, .i] [.a, .e, .a, .i] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .a, .i])))

private theorem coverEdge410 : Derives .di [.a, .i, .e, .a, .i, .e] [.a, .e, .a, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .a, .i, .e])))

private theorem coverEdge436 : Derives .di [.a, .i, .e, .f, .a, .e] [.a, .e, .f, .a, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .f, .a, .e])))

private theorem coverEdge446 : Derives .di [.a, .i, .e, .f, .a, .i] [.a, .e, .f, .a, .i] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .f, .a, .i])))

private theorem coverEdge450 : Derives .di [.a, .i, .e, .f, .a, .i, .e] [.a, .e, .f, .a, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .f, .a, .i, .e])))

private theorem coverEdge453 : Derives .di [.a, .i, .e, .f, .e] [.a, .e, .f, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .f, .e])))

private theorem coverEdge460 : Derives .di [.a, .i, .e, .f, .i] [.a, .e, .f, .i] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .f, .i])))

private theorem coverEdge466 : Derives .di [.a, .i, .e, .f, .i, .e] [.a, .e, .f, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .f, .i, .e])))

private theorem coverEdge470 : Derives .di [.a, .i, .e, .i] [.a, .e, .i] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .i])))

private theorem coverEdge477 : Derives .di [.a, .i, .e, .i, .e] [.a, .e, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.e, .i, .e])))

private theorem coverEdge507 : Derives .di [.a, .i, .f, .a, .e] [.a, .e, .f, .a, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.f, .a, .e])))

private theorem coverEdge518 : Derives .di [.a, .i, .f, .a, .i] [.a, .e, .f, .a, .i] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.f, .a, .i])))

private theorem coverEdge523 : Derives .di [.a, .i, .f, .a, .i, .e] [.a, .e, .f, .a, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.f, .a, .i, .e])))

private theorem coverEdge527 : Derives .di [.a, .i, .f, .e] [.a, .e, .f, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.f, .e])))

private theorem coverEdge535 : Derives .di [.a, .i, .f, .i] [.a, .e, .f, .i] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.f, .i])))

private theorem coverEdge542 : Derives .di [.a, .i, .f, .i, .e] [.a, .e, .f, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.f, .i, .e])))

private theorem coverEdge547 : Derives .di [.a, .i, .i] [.a, .e, .i] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.i])))

private theorem coverEdge553 : Derives .di [.a, .i, .i, .e] [.a, .e, .i, .e] :=
  normalized (Derives.prefix [.a] (diStep (.expandI [.i, .e])))

private theorem coverEdge626 : Derives .di [.e, .a, .e, .a] [.e, .a, .e, .f] :=
  normalized (Derives.prefix [.e, .a, .e] (repeatAt Primitive.repeatA false false []))

private theorem coverEdge628 : Derives .di [.e, .a, .e, .a] [.e, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.e, .a, .e] (diStep (.insert .f [.a])))

private theorem coverEdge630 : Derives .di [.e, .a, .e, .a] [.e, .a, .i, .a] :=
  normalized (Derives.prefix [.e, .a] (repeatAt Primitive.repeatE false false [.a]))

private theorem coverEdge633 : Derives .di [.e, .a, .e, .a] [.e, .a, .i, .e, .a] :=
  normalized (Derives.prefix [.e, .a] (diStep (.insert .i [.e, .a])))

private theorem coverEdge637 : Derives .di [.e, .a, .e, .a] [.e, .f, .a, .e, .a] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .e, .a])))

private theorem coverEdge639 : Derives .di [.e, .a, .e, .a] [.e, .f, .e, .a] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.e, .a]))

private theorem coverEdge640 : Derives .many [.e, .a, .e, .a] [.e, .i, .e, .a] :=
  normalized (Derives.prefix [.e] (Derives.primitive (.finiteConjunction [.e, .a] (by decide))))

private theorem coverEdge642 : Derives .di [.e, .a, .e, .f] [.e, .a, .e, .a] :=
  normalized (Derives.prefix [.e, .a, .e] (diStep (.expandF [])))

private theorem coverEdge644 : Derives .di [.e, .a, .e, .f] [.e, .a, .i, .e, .f] :=
  normalized (Derives.prefix [.e, .a] (diStep (.insert .i [.e, .f])))

private theorem coverEdge647 : Derives .di [.e, .a, .e, .f] [.e, .a, .i, .f] :=
  normalized (Derives.prefix [.e, .a] (repeatAt Primitive.repeatE false false [.f]))

private theorem coverEdge648 : Derives .di [.e, .a, .e, .f] [.e, .f, .a, .e, .f] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .e, .f])))

private theorem coverEdge650 : Derives .di [.e, .a, .e, .f] [.e, .f, .e, .f] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.e, .f]))

private theorem coverEdge651 : Derives .many [.e, .a, .e, .f] [.e, .i, .e, .f] :=
  normalized (Derives.prefix [.e] (Derives.primitive (.finiteConjunction [.e, .f] (by decide))))

private theorem coverEdge652 : Derives .di [.e, .a, .e, .f, .a] [.e, .a, .e, .a] :=
  normalized (Derives.prefix [.e, .a, .e] (diStep (.expandF [.a])))

private theorem coverEdge653 : Derives .di [.e, .a, .e, .f, .a] [.e, .a, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.e, .a] (diStep (.insert .i [.e, .f, .a])))

private theorem coverEdge656 : Derives .di [.e, .a, .e, .f, .a] [.e, .a, .i, .f, .a] :=
  normalized (Derives.prefix [.e, .a] (repeatAt Primitive.repeatE false false [.f, .a]))

private theorem coverEdge657 : Derives .di [.e, .a, .e, .f, .a] [.e, .f, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .e, .f, .a])))

private theorem coverEdge659 : Derives .di [.e, .a, .e, .f, .a] [.e, .f, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.e, .f, .a]))

private theorem coverEdge660 : Derives .many [.e, .a, .e, .f, .a] [.e, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (Derives.primitive (.finiteConjunction [.e, .f, .a] (by decide))))

private theorem coverEdge667 : Derives .di [.e, .a, .f] [.e, .f, .a, .f] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .f])))

private theorem coverEdge669 : Derives .di [.e, .a, .f] [.e, .f, .f] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.f]))

private theorem coverEdge677 : Derives .di [.e, .a, .f, .a] [.e, .f, .a, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .f, .a])))

private theorem coverEdge679 : Derives .di [.e, .a, .f, .a] [.e, .f, .f, .a] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.f, .a]))

private theorem coverEdge693 : Derives .di [.e, .a, .i, .a] [.e, .a, .e, .a] :=
  normalized (Derives.prefix [.e, .a] (diStep (.expandI [.a])))

private theorem coverEdge699 : Derives .di [.e, .a, .i, .a] [.e, .f, .a, .i, .a] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .i, .a])))

private theorem coverEdge701 : Derives .di [.e, .a, .i, .a] [.e, .f, .i, .a] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.i, .a]))

private theorem coverEdge714 : Derives .di [.e, .a, .i, .e, .a] [.e, .a, .e, .a] :=
  normalized (Derives.prefix [.e, .a] (diStep (.expandI [.e, .a])))

private theorem coverEdge719 : Derives .di [.e, .a, .i, .e, .a] [.e, .f, .a, .i, .e, .a] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .i, .e, .a])))

private theorem coverEdge721 : Derives .di [.e, .a, .i, .e, .a] [.e, .f, .i, .e, .a] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.i, .e, .a]))

private theorem coverEdge722 : Derives .di [.e, .a, .i, .e, .f] [.e, .a, .e, .f] :=
  normalized (Derives.prefix [.e, .a] (diStep (.expandI [.e, .f])))

private theorem coverEdge725 : Derives .di [.e, .a, .i, .e, .f] [.e, .f, .a, .i, .e, .f] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .i, .e, .f])))

private theorem coverEdge727 : Derives .di [.e, .a, .i, .e, .f] [.e, .f, .i, .e, .f] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.i, .e, .f]))

private theorem coverEdge728 : Derives .di [.e, .a, .i, .e, .f, .a] [.e, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.e, .a] (diStep (.expandI [.e, .f, .a])))

private theorem coverEdge730 : Derives .di [.e, .a, .i, .e, .f, .a] [.e, .f, .a, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .i, .e, .f, .a])))

private theorem coverEdge732 : Derives .di [.e, .a, .i, .e, .f, .a] [.e, .f, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.i, .e, .f, .a]))

private theorem coverEdge733 : Derives .di [.e, .a, .i, .f] [.e, .a, .e, .f] :=
  normalized (Derives.prefix [.e, .a] (diStep (.expandI [.f])))

private theorem coverEdge738 : Derives .di [.e, .a, .i, .f] [.e, .f, .a, .i, .f] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .i, .f])))

private theorem coverEdge740 : Derives .di [.e, .a, .i, .f] [.e, .f, .i, .f] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.i, .f]))

private theorem coverEdge741 : Derives .di [.e, .a, .i, .f, .a] [.e, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.e, .a] (diStep (.expandI [.f, .a])))

private theorem coverEdge744 : Derives .di [.e, .a, .i, .f, .a] [.e, .f, .a, .i, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.insert .f [.a, .i, .f, .a])))

private theorem coverEdge746 : Derives .di [.e, .a, .i, .f, .a] [.e, .f, .i, .f, .a] :=
  normalized (Derives.prefix [.e] (repeatAt Primitive.repeatA false false [.i, .f, .a]))

private theorem coverEdge817 : Derives .di [.e, .f, .a, .e, .a] [.e, .a, .e, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .e, .a])))

private theorem coverEdge831 : Derives .di [.e, .f, .a, .e, .f] [.e, .a, .e, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .e, .f])))

private theorem coverEdge839 : Derives .di [.e, .f, .a, .e, .f, .a] [.e, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .e, .f, .a])))

private theorem coverEdge846 : Derives .di [.e, .f, .a, .f] [.e, .a, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .f])))

private theorem coverEdge855 : Derives .di [.e, .f, .a, .f, .a] [.e, .a, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .f, .a])))

private theorem coverEdge872 : Derives .di [.e, .f, .a, .i, .a] [.e, .a, .i, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .i, .a])))

private theorem coverEdge889 : Derives .di [.e, .f, .a, .i, .e, .a] [.e, .a, .i, .e, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .i, .e, .a])))

private theorem coverEdge895 : Derives .di [.e, .f, .a, .i, .e, .f] [.e, .a, .i, .e, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .i, .e, .f])))

private theorem coverEdge899 : Derives .di [.e, .f, .a, .i, .e, .f, .a] [.e, .a, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .i, .e, .f, .a])))

private theorem coverEdge902 : Derives .di [.e, .f, .a, .i, .f] [.e, .a, .i, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .i, .f])))

private theorem coverEdge908 : Derives .di [.e, .f, .a, .i, .f, .a] [.e, .a, .i, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.a, .i, .f, .a])))

private theorem coverEdge926 : Derives .di [.e, .f, .e, .a] [.e, .a, .e, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.e, .a])))

private theorem coverEdge935 : Derives .di [.e, .f, .e, .f] [.e, .a, .e, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.e, .f])))

private theorem coverEdge942 : Derives .di [.e, .f, .e, .f, .a] [.e, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.e, .f, .a])))

private theorem coverEdge948 : Derives .di [.e, .f, .f] [.e, .a, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.f])))

private theorem coverEdge954 : Derives .di [.e, .f, .f, .a] [.e, .a, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.f, .a])))

private theorem coverEdge970 : Derives .di [.e, .f, .i, .a] [.e, .a, .i, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.i, .a])))

private theorem coverEdge989 : Derives .di [.e, .f, .i, .e, .a] [.e, .a, .i, .e, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.i, .e, .a])))

private theorem coverEdge996 : Derives .di [.e, .f, .i, .e, .f] [.e, .a, .i, .e, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.i, .e, .f])))

private theorem coverEdge1001 : Derives .di [.e, .f, .i, .e, .f, .a] [.e, .a, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.i, .e, .f, .a])))

private theorem coverEdge1005 : Derives .di [.e, .f, .i, .f] [.e, .a, .i, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.i, .f])))

private theorem coverEdge1012 : Derives .di [.e, .f, .i, .f, .a] [.e, .a, .i, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandF [.i, .f, .a])))

private theorem coverEdge1033 : Derives .di [.e, .i, .a] [.e, .i, .f] :=
  normalized (Derives.prefix [.e, .i] (repeatAt Primitive.repeatA false false []))

private theorem coverEdge1050 : Derives .di [.e, .i, .e, .a] [.e, .a, .e, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandI [.e, .a])))

private theorem coverEdge1053 : Derives .di [.e, .i, .e, .a] [.e, .i, .e, .f] :=
  normalized (Derives.prefix [.e, .i, .e] (repeatAt Primitive.repeatA false false []))

private theorem coverEdge1055 : Derives .di [.e, .i, .e, .a] [.e, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.e, .i, .e] (diStep (.insert .f [.a])))

private theorem coverEdge1057 : Derives .di [.e, .i, .e, .f] [.e, .a, .e, .f] :=
  normalized (Derives.prefix [.e] (diStep (.expandI [.e, .f])))

private theorem coverEdge1060 : Derives .di [.e, .i, .e, .f] [.e, .i, .e, .a] :=
  normalized (Derives.prefix [.e, .i, .e] (diStep (.expandF [])))

private theorem coverEdge1062 : Derives .di [.e, .i, .e, .f, .a] [.e, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.e] (diStep (.expandI [.e, .f, .a])))

private theorem coverEdge1065 : Derives .di [.e, .i, .e, .f, .a] [.e, .i, .e, .a] :=
  normalized (Derives.prefix [.e, .i, .e] (diStep (.expandF [.a])))

private theorem coverEdge1069 : Derives .many [.e, .i, .f] [.e, .i, .a] :=
  normalized (Derives.prefix [.e] (Derives.primitive (.kihara425)))

private theorem coverEdge1131 : Derives .di [.f, .a, .e, .a] [.f, .a, .e, .f] :=
  normalized (Derives.prefix [.f, .a, .e] (repeatAt Primitive.repeatA false false []))

private theorem coverEdge1133 : Derives .di [.f, .a, .e, .a] [.f, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.f, .a, .e] (diStep (.insert .f [.a])))

private theorem coverEdge1135 : Derives .di [.f, .a, .e, .a] [.f, .a, .i, .a] :=
  normalized (Derives.prefix [.f, .a] (repeatAt Primitive.repeatE false false [.a]))

private theorem coverEdge1138 : Derives .di [.f, .a, .e, .a] [.f, .a, .i, .e, .a] :=
  normalized (Derives.prefix [.f, .a] (diStep (.insert .i [.e, .a])))

private theorem coverEdge1142 : Derives .many [.f, .a, .e, .a] [.f, .i, .e, .a] :=
  normalized (Derives.prefix [.f] (Derives.primitive (.finiteConjunction [.e, .a] (by decide))))

private theorem coverEdge1146 : Derives .di [.f, .a, .e, .f] [.f, .a, .e, .a] :=
  normalized (Derives.prefix [.f, .a, .e] (diStep (.expandF [])))

private theorem coverEdge1148 : Derives .di [.f, .a, .e, .f] [.f, .a, .i, .e, .f] :=
  normalized (Derives.prefix [.f, .a] (diStep (.insert .i [.e, .f])))

private theorem coverEdge1151 : Derives .di [.f, .a, .e, .f] [.f, .a, .i, .f] :=
  normalized (Derives.prefix [.f, .a] (repeatAt Primitive.repeatE false false [.f]))

private theorem coverEdge1152 : Derives .many [.f, .a, .e, .f] [.f, .i, .e, .f] :=
  normalized (Derives.prefix [.f] (Derives.primitive (.finiteConjunction [.e, .f] (by decide))))

private theorem coverEdge1155 : Derives .di [.f, .a, .e, .f, .a] [.f, .a, .e, .a] :=
  normalized (Derives.prefix [.f, .a, .e] (diStep (.expandF [.a])))

private theorem coverEdge1156 : Derives .di [.f, .a, .e, .f, .a] [.f, .a, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.f, .a] (diStep (.insert .i [.e, .f, .a])))

private theorem coverEdge1159 : Derives .di [.f, .a, .e, .f, .a] [.f, .a, .i, .f, .a] :=
  normalized (Derives.prefix [.f, .a] (repeatAt Primitive.repeatE false false [.f, .a]))

private theorem coverEdge1160 : Derives .many [.f, .a, .e, .f, .a] [.f, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.f] (Derives.primitive (.finiteConjunction [.e, .f, .a] (by decide))))

private theorem coverEdge1190 : Derives .di [.f, .a, .i, .a] [.f, .a, .e, .a] :=
  normalized (Derives.prefix [.f, .a] (diStep (.expandI [.a])))

private theorem coverEdge1207 : Derives .di [.f, .a, .i, .e, .a] [.f, .a, .e, .a] :=
  normalized (Derives.prefix [.f, .a] (diStep (.expandI [.e, .a])))

private theorem coverEdge1214 : Derives .di [.f, .a, .i, .e, .f] [.f, .a, .e, .f] :=
  normalized (Derives.prefix [.f, .a] (diStep (.expandI [.e, .f])))

private theorem coverEdge1219 : Derives .di [.f, .a, .i, .e, .f, .a] [.f, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.f, .a] (diStep (.expandI [.e, .f, .a])))

private theorem coverEdge1223 : Derives .di [.f, .a, .i, .f] [.f, .a, .e, .f] :=
  normalized (Derives.prefix [.f, .a] (diStep (.expandI [.f])))

private theorem coverEdge1230 : Derives .di [.f, .a, .i, .f, .a] [.f, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.f, .a] (diStep (.expandI [.f, .a])))

private theorem coverEdge1249 : Derives .di [.f, .e, .a] [.f, .e, .f] :=
  normalized (Derives.prefix [.f, .e] (repeatAt Primitive.repeatA false false []))

private theorem coverEdge1251 : Derives .di [.f, .e, .a] [.f, .e, .f, .a] :=
  normalized (Derives.prefix [.f, .e] (diStep (.insert .f [.a])))

private theorem coverEdge1259 : Derives .di [.f, .e, .f] [.f, .e, .a] :=
  normalized (Derives.prefix [.f, .e] (diStep (.expandF [])))

private theorem coverEdge1267 : Derives .di [.f, .e, .f, .a] [.f, .e, .a] :=
  normalized (Derives.prefix [.f, .e] (diStep (.expandF [.a])))

private theorem coverEdge1299 : Derives .di [.f, .i, .a] [.f, .i, .f] :=
  normalized (Derives.prefix [.f, .i] (repeatAt Primitive.repeatA false false []))

private theorem coverEdge1315 : Derives .di [.f, .i, .e, .a] [.f, .a, .e, .a] :=
  normalized (Derives.prefix [.f] (diStep (.expandI [.e, .a])))

private theorem coverEdge1317 : Derives .di [.f, .i, .e, .a] [.f, .i, .e, .f] :=
  normalized (Derives.prefix [.f, .i, .e] (repeatAt Primitive.repeatA false false []))

private theorem coverEdge1319 : Derives .di [.f, .i, .e, .a] [.f, .i, .e, .f, .a] :=
  normalized (Derives.prefix [.f, .i, .e] (diStep (.insert .f [.a])))

private theorem coverEdge1323 : Derives .di [.f, .i, .e, .f] [.f, .a, .e, .f] :=
  normalized (Derives.prefix [.f] (diStep (.expandI [.e, .f])))

private theorem coverEdge1325 : Derives .di [.f, .i, .e, .f] [.f, .i, .e, .a] :=
  normalized (Derives.prefix [.f, .i, .e] (diStep (.expandF [])))

private theorem coverEdge1329 : Derives .di [.f, .i, .e, .f, .a] [.f, .a, .e, .f, .a] :=
  normalized (Derives.prefix [.f] (diStep (.expandI [.e, .f, .a])))

private theorem coverEdge1331 : Derives .di [.f, .i, .e, .f, .a] [.f, .i, .e, .a] :=
  normalized (Derives.prefix [.f, .i, .e] (diStep (.expandF [.a])))

private theorem coverEdge1336 : Derives .many [.f, .i, .f] [.f, .i, .a] :=
  normalized (Derives.prefix [.f] (Derives.primitive (.kihara425)))

private theorem coverEdge1375 : Derives .di [.i, .a, .e] [.i, .a, .i, .e] :=
  normalized (Derives.prefix [.i, .a] (diStep (.insert .i [.e])))

private theorem coverEdge1382 : Derives .many [.i, .a, .e] [.i, .i] :=
  normalized (Derives.prefix [.i] (Derives.primitive (.kihara224)))

private theorem coverEdge1386 : Derives .di [.i, .a, .i] [.i, .a, .e] :=
  normalized (Derives.prefix [.i, .a] (diStep (.expandI [])))

private theorem coverEdge1394 : Derives .di [.i, .a, .i, .e] [.i, .a, .e] :=
  normalized (Derives.prefix [.i, .a] (diStep (.expandI [.e])))

private theorem coverEdge1435 : Derives .di [.i, .e, .a, .e] [.a, .e, .a, .e] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .a, .e])))

private theorem coverEdge1437 : Derives .di [.i, .e, .a, .e] [.i, .e, .a, .i] :=
  normalized (Derives.prefix [.i, .e, .a] (repeatAt Primitive.repeatE false false []))

private theorem coverEdge1440 : Derives .di [.i, .e, .a, .e] [.i, .e, .a, .i, .e] :=
  normalized (Derives.prefix [.i, .e, .a] (diStep (.insert .i [.e])))

private theorem coverEdge1448 : Derives .many [.i, .e, .a, .e] [.i, .e, .i] :=
  normalized (Derives.prefix [.i, .e] (Derives.primitive (.kihara224)))

private theorem coverEdge1449 : Derives .many [.i, .e, .a, .e] [.i, .e, .i, .e] :=
  normalized (Derives.prefix [.i, .e] (Derives.primitive (.finiteConjunction [.e] (by decide))))

private theorem coverEdge1450 : Derives .di [.i, .e, .a, .i] [.a, .e, .a, .i] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .a, .i])))

private theorem coverEdge1457 : Derives .di [.i, .e, .a, .i, .e] [.a, .e, .a, .i, .e] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .a, .i, .e])))

private theorem coverEdge1482 : Derives .di [.i, .e, .f, .a, .e] [.a, .e, .f, .a, .e] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .f, .a, .e])))

private theorem coverEdge1485 : Derives .di [.i, .e, .f, .a, .e] [.i, .e, .f, .a, .i] :=
  normalized (Derives.prefix [.i, .e, .f, .a] (repeatAt Primitive.repeatE false false []))

private theorem coverEdge1488 : Derives .di [.i, .e, .f, .a, .e] [.i, .e, .f, .a, .i, .e] :=
  normalized (Derives.prefix [.i, .e, .f, .a] (diStep (.insert .i [.e])))

private theorem coverEdge1491 : Derives .many [.i, .e, .f, .a, .e] [.i, .e, .f, .i] :=
  normalized (Derives.prefix [.i, .e, .f] (Derives.primitive (.kihara224)))

private theorem coverEdge1492 : Derives .many [.i, .e, .f, .a, .e] [.i, .e, .f, .i, .e] :=
  normalized (Derives.prefix [.i, .e, .f] (Derives.primitive (.finiteConjunction [.e] (by decide))))

private theorem coverEdge1493 : Derives .di [.i, .e, .f, .a, .i] [.a, .e, .f, .a, .i] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .f, .a, .i])))

private theorem coverEdge1498 : Derives .di [.i, .e, .f, .a, .i, .e] [.a, .e, .f, .a, .i, .e] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .f, .a, .i, .e])))

private theorem coverEdge1502 : Derives .di [.i, .e, .f, .e] [.a, .e, .f, .e] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .f, .e])))

private theorem coverEdge1510 : Derives .di [.i, .e, .f, .i] [.a, .e, .f, .i] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .f, .i])))

private theorem coverEdge1517 : Derives .di [.i, .e, .f, .i, .e] [.a, .e, .f, .i, .e] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .f, .i, .e])))

private theorem coverEdge1522 : Derives .di [.i, .e, .i] [.a, .e, .i] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .i])))

private theorem coverEdge1530 : Derives .di [.i, .e, .i, .e] [.a, .e, .i, .e] :=
  normalized (Derives.prefix [] (diStep (.expandI [.e, .i, .e])))

private theorem coverEdge1566 : Derives .di [.i, .f, .a, .e] [.i, .f, .a, .i, .e] :=
  normalized (Derives.prefix [.i, .f, .a] (diStep (.insert .i [.e])))

private theorem coverEdge1569 : Derives .many [.i, .f, .a, .e] [.i, .f, .i] :=
  normalized (Derives.prefix [.i, .f] (Derives.primitive (.kihara224)))

private theorem coverEdge1575 : Derives .di [.i, .f, .a, .i] [.i, .f, .a, .e] :=
  normalized (Derives.prefix [.i, .f, .a] (diStep (.expandI [])))

private theorem coverEdge1581 : Derives .di [.i, .f, .a, .i, .e] [.i, .f, .a, .e] :=
  normalized (Derives.prefix [.i, .f, .a] (diStep (.expandI [.e])))

private theorem coverEdge1595 : Derives .di [.i, .f, .i] [.i, .f, .a, .e] :=
  normalized (Derives.prefix [.i, .f] (diStep (.expandI [])))

private theorem coverEdge1597 : Derives .di [.i, .f, .i] [.i, .f, .a, .i] :=
  normalized (Derives.prefix [.i, .f] (diStep (.insert .a [.i])))

private theorem coverEdge1598 : Derives .di [.i, .f, .i] [.i, .f, .i, .e] :=
  normalized (Derives.prefix [.i, .f, .i] (diStep (.insert .e [])))

private theorem coverEdge1603 : Derives .di [.i, .f, .i, .e] [.i, .f, .a, .e] :=
  normalized (Derives.prefix [.i, .f] (diStep (.expandI [.e])))

private theorem coverEdge1607 : Derives .di [.i, .i] [.i, .a, .e] :=
  normalized (Derives.prefix [.i] (diStep (.expandI [])))

private theorem coverEdge1608 : Derives .di [.i, .i] [.i, .a, .i] :=
  normalized (Derives.prefix [.i] (diStep (.insert .a [.i])))

private theorem coverEdge1611 : Derives .di [.i, .i] [.i, .i, .e] :=
  normalized (Derives.prefix [.i, .i] (diStep (.insert .e [])))

private theorem coverEdge1614 : Derives .di [.i, .i, .e] [.i, .a, .e] :=
  normalized (Derives.prefix [.i] (diStep (.expandI [.e])))

def sigmaManyReps : List Pattern :=
  [[.f, .f],
   [.e, .a, .f],
   [.e, .i, .a],
   [.f, .a, .f],
   [.f, .e, .a],
   [.f, .f, .a],
   [.f, .i, .a],
   [.e, .a, .e, .a],
   [.e, .a, .f, .a],
   [.e, .i, .f, .a],
   [.f, .a, .e, .a],
   [.f, .a, .f, .a],
   [.f, .i, .f, .a]]

theorem sigma_many_reps_count : sigmaManyReps.length = 13 := by decide

theorem sigma_many_reps_distinct : sigmaManyReps.Nodup := by decide

set_option maxRecDepth 4096 in
theorem sigma_many_reps_in_forms (r : Pattern) (hr : r ∈ sigmaManyReps) :
    r ∈ forms .sigma := by
  have h : sigmaManyReps.all (fun p => (forms .sigma).contains p) = true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)

private def sigmaManyEntries : List (Entry .many) :=
  [

    ⟨[.f, .f], [.f, .f],
      Derives.refl .many [.f, .f],
      Derives.refl .many [.f, .f]⟩,
    ⟨[.e, .a, .f], [.e, .a, .f],
      Derives.refl .many [.e, .a, .f],
      Derives.refl .many [.e, .a, .f]⟩,
    ⟨[.e, .f, .a, .f], [.e, .a, .f],
      (Derives.relax coverEdge846),
      (Derives.relax coverEdge667)⟩,
    ⟨[.e, .f, .f], [.e, .a, .f],
      (Derives.relax coverEdge948),
      (Derives.relax coverEdge669)⟩,
    ⟨[.e, .i, .a], [.e, .i, .a],
      Derives.refl .many [.e, .i, .a],
      Derives.refl .many [.e, .i, .a]⟩,
    ⟨[.e, .i, .f], [.e, .i, .a],
      coverEdge1069,
      (Derives.relax coverEdge1033)⟩,
    ⟨[.f, .a, .f], [.f, .a, .f],
      Derives.refl .many [.f, .a, .f],
      Derives.refl .many [.f, .a, .f]⟩,
    ⟨[.f, .e, .a], [.f, .e, .a],
      Derives.refl .many [.f, .e, .a],
      Derives.refl .many [.f, .e, .a]⟩,
    ⟨[.f, .e, .f], [.f, .e, .a],
      (Derives.relax coverEdge1259),
      (Derives.relax coverEdge1249)⟩,
    ⟨[.f, .e, .f, .a], [.f, .e, .a],
      (Derives.relax coverEdge1267),
      (Derives.relax coverEdge1251)⟩,
    ⟨[.f, .f, .a], [.f, .f, .a],
      Derives.refl .many [.f, .f, .a],
      Derives.refl .many [.f, .f, .a]⟩,
    ⟨[.f, .i, .a], [.f, .i, .a],
      Derives.refl .many [.f, .i, .a],
      Derives.refl .many [.f, .i, .a]⟩,
    ⟨[.f, .i, .f], [.f, .i, .a],
      coverEdge1336,
      (Derives.relax coverEdge1299)⟩,
    ⟨[.e, .a, .e, .a], [.e, .a, .e, .a],
      Derives.refl .many [.e, .a, .e, .a],
      Derives.refl .many [.e, .a, .e, .a]⟩,
    ⟨[.e, .a, .e, .f], [.e, .a, .e, .a],
      (Derives.relax coverEdge642),
      (Derives.relax coverEdge626)⟩,
    ⟨[.e, .a, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.relax coverEdge652),
      (Derives.relax coverEdge628)⟩,
    ⟨[.e, .a, .i, .a], [.e, .a, .e, .a],
      (Derives.relax coverEdge693),
      (Derives.relax coverEdge630)⟩,
    ⟨[.e, .a, .i, .e, .a], [.e, .a, .e, .a],
      (Derives.relax coverEdge714),
      (Derives.relax coverEdge633)⟩,
    ⟨[.e, .a, .i, .e, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge722) (Derives.relax coverEdge642)),
      (Derives.trans (Derives.relax coverEdge626) (Derives.relax coverEdge644))⟩,
    ⟨[.e, .a, .i, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge728) (Derives.relax coverEdge652)),
      (Derives.trans (Derives.relax coverEdge628) (Derives.relax coverEdge653))⟩,
    ⟨[.e, .a, .i, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge733) (Derives.relax coverEdge642)),
      (Derives.trans (Derives.relax coverEdge626) (Derives.relax coverEdge647))⟩,
    ⟨[.e, .a, .i, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge741) (Derives.relax coverEdge652)),
      (Derives.trans (Derives.relax coverEdge628) (Derives.relax coverEdge656))⟩,
    ⟨[.e, .f, .a, .e, .a], [.e, .a, .e, .a],
      (Derives.relax coverEdge817),
      (Derives.relax coverEdge637)⟩,
    ⟨[.e, .f, .a, .e, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge831) (Derives.relax coverEdge642)),
      (Derives.trans (Derives.relax coverEdge626) (Derives.relax coverEdge648))⟩,
    ⟨[.e, .f, .a, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge839) (Derives.relax coverEdge652)),
      (Derives.trans (Derives.relax coverEdge628) (Derives.relax coverEdge657))⟩,
    ⟨[.e, .f, .a, .i, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge872) (Derives.relax coverEdge693)),
      (Derives.trans (Derives.relax coverEdge630) (Derives.relax coverEdge699))⟩,
    ⟨[.e, .f, .a, .i, .e, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge889) (Derives.relax coverEdge714)),
      (Derives.trans (Derives.relax coverEdge633) (Derives.relax coverEdge719))⟩,
    ⟨[.e, .f, .a, .i, .e, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge895) (Derives.trans (Derives.relax coverEdge722) (Derives.relax coverEdge642))),
      (Derives.trans (Derives.relax coverEdge626) (Derives.trans (Derives.relax coverEdge644) (Derives.relax coverEdge725)))⟩,
    ⟨[.e, .f, .a, .i, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge899) (Derives.trans (Derives.relax coverEdge728) (Derives.relax coverEdge652))),
      (Derives.trans (Derives.relax coverEdge628) (Derives.trans (Derives.relax coverEdge653) (Derives.relax coverEdge730)))⟩,
    ⟨[.e, .f, .a, .i, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge902) (Derives.trans (Derives.relax coverEdge733) (Derives.relax coverEdge642))),
      (Derives.trans (Derives.relax coverEdge626) (Derives.trans (Derives.relax coverEdge647) (Derives.relax coverEdge738)))⟩,
    ⟨[.e, .f, .a, .i, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge908) (Derives.trans (Derives.relax coverEdge741) (Derives.relax coverEdge652))),
      (Derives.trans (Derives.relax coverEdge628) (Derives.trans (Derives.relax coverEdge656) (Derives.relax coverEdge744)))⟩,
    ⟨[.e, .f, .e, .a], [.e, .a, .e, .a],
      (Derives.relax coverEdge926),
      (Derives.relax coverEdge639)⟩,
    ⟨[.e, .f, .e, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge935) (Derives.relax coverEdge642)),
      (Derives.trans (Derives.relax coverEdge626) (Derives.relax coverEdge650))⟩,
    ⟨[.e, .f, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge942) (Derives.relax coverEdge652)),
      (Derives.trans (Derives.relax coverEdge628) (Derives.relax coverEdge659))⟩,
    ⟨[.e, .f, .i, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge970) (Derives.relax coverEdge693)),
      (Derives.trans (Derives.relax coverEdge630) (Derives.relax coverEdge701))⟩,
    ⟨[.e, .f, .i, .e, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge989) (Derives.relax coverEdge714)),
      (Derives.trans (Derives.relax coverEdge633) (Derives.relax coverEdge721))⟩,
    ⟨[.e, .f, .i, .e, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge996) (Derives.trans (Derives.relax coverEdge722) (Derives.relax coverEdge642))),
      (Derives.trans (Derives.relax coverEdge626) (Derives.trans (Derives.relax coverEdge644) (Derives.relax coverEdge727)))⟩,
    ⟨[.e, .f, .i, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1001) (Derives.trans (Derives.relax coverEdge728) (Derives.relax coverEdge652))),
      (Derives.trans (Derives.relax coverEdge628) (Derives.trans (Derives.relax coverEdge653) (Derives.relax coverEdge732)))⟩,
    ⟨[.e, .f, .i, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1005) (Derives.trans (Derives.relax coverEdge733) (Derives.relax coverEdge642))),
      (Derives.trans (Derives.relax coverEdge626) (Derives.trans (Derives.relax coverEdge647) (Derives.relax coverEdge740)))⟩,
    ⟨[.e, .f, .i, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1012) (Derives.trans (Derives.relax coverEdge741) (Derives.relax coverEdge652))),
      (Derives.trans (Derives.relax coverEdge628) (Derives.trans (Derives.relax coverEdge656) (Derives.relax coverEdge746)))⟩,
    ⟨[.e, .i, .e, .a], [.e, .a, .e, .a],
      (Derives.relax coverEdge1050),
      coverEdge640⟩,
    ⟨[.e, .i, .e, .f], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1057) (Derives.relax coverEdge642)),
      (Derives.trans (Derives.relax coverEdge626) coverEdge651)⟩,
    ⟨[.e, .i, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1062) (Derives.relax coverEdge652)),
      (Derives.trans (Derives.relax coverEdge628) coverEdge660)⟩,
    ⟨[.e, .a, .f, .a], [.e, .a, .f, .a],
      Derives.refl .many [.e, .a, .f, .a],
      Derives.refl .many [.e, .a, .f, .a]⟩,
    ⟨[.e, .f, .a, .f, .a], [.e, .a, .f, .a],
      (Derives.relax coverEdge855),
      (Derives.relax coverEdge677)⟩,
    ⟨[.e, .f, .f, .a], [.e, .a, .f, .a],
      (Derives.relax coverEdge954),
      (Derives.relax coverEdge679)⟩,
    ⟨[.e, .i, .f, .a], [.e, .i, .f, .a],
      Derives.refl .many [.e, .i, .f, .a],
      Derives.refl .many [.e, .i, .f, .a]⟩,
    ⟨[.f, .a, .e, .a], [.f, .a, .e, .a],
      Derives.refl .many [.f, .a, .e, .a],
      Derives.refl .many [.f, .a, .e, .a]⟩,
    ⟨[.f, .a, .e, .f], [.f, .a, .e, .a],
      (Derives.relax coverEdge1146),
      (Derives.relax coverEdge1131)⟩,
    ⟨[.f, .a, .e, .f, .a], [.f, .a, .e, .a],
      (Derives.relax coverEdge1155),
      (Derives.relax coverEdge1133)⟩,
    ⟨[.f, .a, .i, .a], [.f, .a, .e, .a],
      (Derives.relax coverEdge1190),
      (Derives.relax coverEdge1135)⟩,
    ⟨[.f, .a, .i, .e, .a], [.f, .a, .e, .a],
      (Derives.relax coverEdge1207),
      (Derives.relax coverEdge1138)⟩,
    ⟨[.f, .a, .i, .e, .f], [.f, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1214) (Derives.relax coverEdge1146)),
      (Derives.trans (Derives.relax coverEdge1131) (Derives.relax coverEdge1148))⟩,
    ⟨[.f, .a, .i, .e, .f, .a], [.f, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1219) (Derives.relax coverEdge1155)),
      (Derives.trans (Derives.relax coverEdge1133) (Derives.relax coverEdge1156))⟩,
    ⟨[.f, .a, .i, .f], [.f, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1223) (Derives.relax coverEdge1146)),
      (Derives.trans (Derives.relax coverEdge1131) (Derives.relax coverEdge1151))⟩,
    ⟨[.f, .a, .i, .f, .a], [.f, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1230) (Derives.relax coverEdge1155)),
      (Derives.trans (Derives.relax coverEdge1133) (Derives.relax coverEdge1159))⟩,
    ⟨[.f, .i, .e, .a], [.f, .a, .e, .a],
      (Derives.relax coverEdge1315),
      coverEdge1142⟩,
    ⟨[.f, .i, .e, .f], [.f, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1323) (Derives.relax coverEdge1146)),
      (Derives.trans (Derives.relax coverEdge1131) coverEdge1152)⟩,
    ⟨[.f, .i, .e, .f, .a], [.f, .a, .e, .a],
      (Derives.trans (Derives.relax coverEdge1329) (Derives.relax coverEdge1155)),
      (Derives.trans (Derives.relax coverEdge1133) coverEdge1160)⟩,
    ⟨[.f, .a, .f, .a], [.f, .a, .f, .a],
      Derives.refl .many [.f, .a, .f, .a],
      Derives.refl .many [.f, .a, .f, .a]⟩,
    ⟨[.f, .i, .f, .a], [.f, .i, .f, .a],
      Derives.refl .many [.f, .i, .f, .a],
      Derives.refl .many [.f, .i, .f, .a]⟩
  ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sigma_many_cover (p : Pattern) (h : p ∈ forms .sigma) :
    ∃ r ∈ sigmaManyReps, Derives .many p r ∧ Derives .many r p :=
  cover_of_entries .many .sigma sigmaManyReps sigmaManyEntries (by decide) (by decide) p h

theorem sigma_many_cover_full (p : Pattern) (hl : level p = 4) (hs : side p = some .sigma) :
    ∃ r ∈ sigmaManyReps, Derives .many p r ∧ Derives .many r p :=
  cover_full sigma_many_cover p hl hs

def piManyReps : List Pattern :=
  [[.i, .i],
   [.a, .e, .i],
   [.a, .f, .e],
   [.a, .f, .i],
   [.i, .f, .e],
   [.i, .f, .i]]

theorem pi_many_reps_count : piManyReps.length = 6 := by decide

theorem pi_many_reps_distinct : piManyReps.Nodup := by decide

set_option maxRecDepth 4096 in
theorem pi_many_reps_in_forms (r : Pattern) (hr : r ∈ piManyReps) :
    r ∈ forms .pi := by
  have h : piManyReps.all (fun p => (forms .pi).contains p) = true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)

private def piManyEntries : List (Entry .many) :=
  [

    ⟨[.i, .a, .e], [.i, .i],
      coverEdge1382,
      (Derives.relax coverEdge1607)⟩,
    ⟨[.i, .a, .i], [.i, .i],
      (Derives.trans (Derives.relax coverEdge1386) coverEdge1382),
      (Derives.relax coverEdge1608)⟩,
    ⟨[.i, .a, .i, .e], [.i, .i],
      (Derives.trans (Derives.relax coverEdge1394) coverEdge1382),
      (Derives.trans (Derives.relax coverEdge1607) (Derives.relax coverEdge1375))⟩,
    ⟨[.i, .i], [.i, .i],
      Derives.refl .many [.i, .i],
      Derives.refl .many [.i, .i]⟩,
    ⟨[.i, .i, .e], [.i, .i],
      (Derives.trans (Derives.relax coverEdge1614) coverEdge1382),
      (Derives.relax coverEdge1611)⟩,
    ⟨[.a, .e, .a, .e], [.a, .e, .i],
      coverEdge91,
      (Derives.relax coverEdge192)⟩,
    ⟨[.a, .e, .a, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge98) coverEdge91),
      (Derives.relax coverEdge195)⟩,
    ⟨[.a, .e, .a, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge106) coverEdge91),
      (Derives.trans (Derives.relax coverEdge192) (Derives.relax coverEdge83))⟩,
    ⟨[.a, .e, .f, .a, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge142) coverEdge91),
      (Derives.trans (Derives.relax coverEdge192) (Derives.relax coverEdge86))⟩,
    ⟨[.a, .e, .f, .a, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge156) (Derives.trans (Derives.relax coverEdge98) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge195) (Derives.relax coverEdge100))⟩,
    ⟨[.a, .e, .f, .a, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge162) (Derives.trans (Derives.relax coverEdge106) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge83) (Derives.relax coverEdge107)))⟩,
    ⟨[.a, .e, .f, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge167) coverEdge91),
      (Derives.trans (Derives.relax coverEdge192) (Derives.relax coverEdge88))⟩,
    ⟨[.a, .e, .f, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge178) (Derives.trans (Derives.relax coverEdge98) coverEdge91)),
      (Derives.relax coverEdge196)⟩,
    ⟨[.a, .e, .f, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge186) (Derives.trans (Derives.relax coverEdge106) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge196) (Derives.relax coverEdge182))⟩,
    ⟨[.a, .e, .i], [.a, .e, .i],
      Derives.refl .many [.a, .e, .i],
      Derives.refl .many [.a, .e, .i]⟩,
    ⟨[.a, .e, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge201) coverEdge91),
      (Derives.relax coverEdge197)⟩,
    ⟨[.a, .i, .a, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge318) coverEdge91),
      (Derives.trans (Derives.relax coverEdge192) (Derives.relax coverEdge93))⟩,
    ⟨[.a, .i, .a, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge331) (Derives.trans (Derives.relax coverEdge98) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge195) (Derives.relax coverEdge103))⟩,
    ⟨[.a, .i, .a, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge338) (Derives.trans (Derives.relax coverEdge106) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge83) (Derives.relax coverEdge110)))⟩,
    ⟨[.a, .i, .e, .a, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge390) coverEdge91),
      (Derives.trans (Derives.relax coverEdge192) (Derives.relax coverEdge94))⟩,
    ⟨[.a, .i, .e, .a, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge404) (Derives.trans (Derives.relax coverEdge98) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge195) (Derives.relax coverEdge104))⟩,
    ⟨[.a, .i, .e, .a, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge410) (Derives.trans (Derives.relax coverEdge106) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge83) (Derives.relax coverEdge111)))⟩,
    ⟨[.a, .i, .e, .f, .a, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge436) (Derives.trans (Derives.relax coverEdge142) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge86) (Derives.relax coverEdge151)))⟩,
    ⟨[.a, .i, .e, .f, .a, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge446) (Derives.trans (Derives.relax coverEdge156) (Derives.trans (Derives.relax coverEdge98) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge195) (Derives.trans (Derives.relax coverEdge100) (Derives.relax coverEdge159)))⟩,
    ⟨[.a, .i, .e, .f, .a, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge450) (Derives.trans (Derives.relax coverEdge162) (Derives.trans (Derives.relax coverEdge106) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge83) (Derives.trans (Derives.relax coverEdge107) (Derives.relax coverEdge164))))⟩,
    ⟨[.a, .i, .e, .f, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge453) (Derives.trans (Derives.relax coverEdge167) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge88) (Derives.relax coverEdge173)))⟩,
    ⟨[.a, .i, .e, .f, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge460) (Derives.trans (Derives.relax coverEdge178) (Derives.trans (Derives.relax coverEdge98) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge196) (Derives.relax coverEdge183))⟩,
    ⟨[.a, .i, .e, .f, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge466) (Derives.trans (Derives.relax coverEdge186) (Derives.trans (Derives.relax coverEdge106) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge196) (Derives.trans (Derives.relax coverEdge182) (Derives.relax coverEdge189)))⟩,
    ⟨[.a, .i, .e, .i], [.a, .e, .i],
      (Derives.relax coverEdge470),
      (Derives.relax coverEdge198)⟩,
    ⟨[.a, .i, .e, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge477) (Derives.trans (Derives.relax coverEdge201) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge197) (Derives.relax coverEdge206))⟩,
    ⟨[.a, .i, .f, .a, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge507) (Derives.trans (Derives.relax coverEdge142) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge86) (Derives.relax coverEdge154)))⟩,
    ⟨[.a, .i, .f, .a, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge518) (Derives.trans (Derives.relax coverEdge156) (Derives.trans (Derives.relax coverEdge98) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge195) (Derives.trans (Derives.relax coverEdge100) (Derives.relax coverEdge161)))⟩,
    ⟨[.a, .i, .f, .a, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge523) (Derives.trans (Derives.relax coverEdge162) (Derives.trans (Derives.relax coverEdge106) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge83) (Derives.trans (Derives.relax coverEdge107) (Derives.relax coverEdge166))))⟩,
    ⟨[.a, .i, .f, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge527) (Derives.trans (Derives.relax coverEdge167) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge88) (Derives.relax coverEdge176)))⟩,
    ⟨[.a, .i, .f, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge535) (Derives.trans (Derives.relax coverEdge178) (Derives.trans (Derives.relax coverEdge98) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge196) (Derives.relax coverEdge185))⟩,
    ⟨[.a, .i, .f, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge542) (Derives.trans (Derives.relax coverEdge186) (Derives.trans (Derives.relax coverEdge106) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge196) (Derives.trans (Derives.relax coverEdge182) (Derives.relax coverEdge191)))⟩,
    ⟨[.a, .i, .i], [.a, .e, .i],
      (Derives.relax coverEdge547),
      (Derives.relax coverEdge200)⟩,
    ⟨[.a, .i, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge553) (Derives.trans (Derives.relax coverEdge201) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge197) (Derives.relax coverEdge208))⟩,
    ⟨[.i, .e, .a, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1435) coverEdge91),
      (Derives.trans (Derives.relax coverEdge192) coverEdge97)⟩,
    ⟨[.i, .e, .a, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1450) (Derives.trans (Derives.relax coverEdge98) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans coverEdge97 (Derives.relax coverEdge1437)))⟩,
    ⟨[.i, .e, .a, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1457) (Derives.trans (Derives.relax coverEdge106) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans coverEdge97 (Derives.relax coverEdge1440)))⟩,
    ⟨[.i, .e, .f, .a, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1482) (Derives.trans (Derives.relax coverEdge142) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge86) coverEdge155))⟩,
    ⟨[.i, .e, .f, .a, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1493) (Derives.trans (Derives.relax coverEdge156) (Derives.trans (Derives.relax coverEdge98) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge86) (Derives.trans coverEdge155 (Derives.relax coverEdge1485))))⟩,
    ⟨[.i, .e, .f, .a, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1498) (Derives.trans (Derives.relax coverEdge162) (Derives.trans (Derives.relax coverEdge106) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge86) (Derives.trans coverEdge155 (Derives.relax coverEdge1488))))⟩,
    ⟨[.i, .e, .f, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1502) (Derives.trans (Derives.relax coverEdge167) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge88) coverEdge177))⟩,
    ⟨[.i, .e, .f, .i], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1510) (Derives.trans (Derives.relax coverEdge178) (Derives.trans (Derives.relax coverEdge98) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge86) (Derives.trans coverEdge155 coverEdge1491)))⟩,
    ⟨[.i, .e, .f, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1517) (Derives.trans (Derives.relax coverEdge186) (Derives.trans (Derives.relax coverEdge106) coverEdge91))),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans (Derives.relax coverEdge86) (Derives.trans coverEdge155 coverEdge1492)))⟩,
    ⟨[.i, .e, .i], [.a, .e, .i],
      (Derives.relax coverEdge1522),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans coverEdge97 coverEdge1448))⟩,
    ⟨[.i, .e, .i, .e], [.a, .e, .i],
      (Derives.trans (Derives.relax coverEdge1530) (Derives.trans (Derives.relax coverEdge201) coverEdge91)),
      (Derives.trans (Derives.relax coverEdge192) (Derives.trans coverEdge97 coverEdge1449))⟩,
    ⟨[.a, .f, .e], [.a, .f, .e],
      Derives.refl .many [.a, .f, .e],
      Derives.refl .many [.a, .f, .e]⟩,
    ⟨[.a, .f, .a, .e], [.a, .f, .i],
      coverEdge248,
      (Derives.relax coverEdge274)⟩,
    ⟨[.a, .f, .a, .i], [.a, .f, .i],
      (Derives.trans (Derives.relax coverEdge255) coverEdge248),
      (Derives.relax coverEdge276)⟩,
    ⟨[.a, .f, .a, .i, .e], [.a, .f, .i],
      (Derives.trans (Derives.relax coverEdge260) coverEdge248),
      (Derives.trans (Derives.relax coverEdge274) (Derives.relax coverEdge245))⟩,
    ⟨[.a, .f, .i], [.a, .f, .i],
      Derives.refl .many [.a, .f, .i],
      Derives.refl .many [.a, .f, .i]⟩,
    ⟨[.a, .f, .i, .e], [.a, .f, .i],
      (Derives.trans (Derives.relax coverEdge281) coverEdge248),
      (Derives.relax coverEdge277)⟩,
    ⟨[.i, .f, .e], [.i, .f, .e],
      Derives.refl .many [.i, .f, .e],
      Derives.refl .many [.i, .f, .e]⟩,
    ⟨[.i, .f, .a, .e], [.i, .f, .i],
      coverEdge1569,
      (Derives.relax coverEdge1595)⟩,
    ⟨[.i, .f, .a, .i], [.i, .f, .i],
      (Derives.trans (Derives.relax coverEdge1575) coverEdge1569),
      (Derives.relax coverEdge1597)⟩,
    ⟨[.i, .f, .a, .i, .e], [.i, .f, .i],
      (Derives.trans (Derives.relax coverEdge1581) coverEdge1569),
      (Derives.trans (Derives.relax coverEdge1595) (Derives.relax coverEdge1566))⟩,
    ⟨[.i, .f, .i], [.i, .f, .i],
      Derives.refl .many [.i, .f, .i],
      Derives.refl .many [.i, .f, .i]⟩,
    ⟨[.i, .f, .i, .e], [.i, .f, .i],
      (Derives.trans (Derives.relax coverEdge1603) coverEdge1569),
      (Derives.relax coverEdge1598)⟩
  ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem pi_many_cover (p : Pattern) (h : p ∈ forms .pi) :
    ∃ r ∈ piManyReps, Derives .many p r ∧ Derives .many r p :=
  cover_of_entries .many .pi piManyReps piManyEntries (by decide) (by decide) p h

theorem pi_many_cover_full (p : Pattern) (hl : level p = 4) (hs : side p = some .pi) :
    ∃ r ∈ piManyReps, Derives .many p r ∧ Derives .many r p :=
  cover_full pi_many_cover p hl hs

def sigmaDiReps : List Pattern :=
  [[.f, .f],
   [.e, .a, .f],
   [.e, .i, .a],
   [.e, .i, .f],
   [.f, .a, .f],
   [.f, .e, .a],
   [.f, .f, .a],
   [.f, .i, .a],
   [.f, .i, .f],
   [.e, .a, .e, .a],
   [.e, .a, .f, .a],
   [.e, .i, .e, .a],
   [.e, .i, .f, .a],
   [.f, .a, .e, .a],
   [.f, .a, .f, .a],
   [.f, .i, .e, .a],
   [.f, .i, .f, .a]]

theorem sigma_di_reps_count : sigmaDiReps.length = 17 := by decide

theorem sigma_di_reps_distinct : sigmaDiReps.Nodup := by decide

set_option maxRecDepth 4096 in
theorem sigma_di_reps_in_forms (r : Pattern) (hr : r ∈ sigmaDiReps) :
    r ∈ forms .sigma := by
  have h : sigmaDiReps.all (fun p => (forms .sigma).contains p) = true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)

private def sigmaDiEntries : List (Entry .di) :=
  [

    ⟨[.f, .f], [.f, .f],
      Derives.refl .di [.f, .f],
      Derives.refl .di [.f, .f]⟩,
    ⟨[.e, .a, .f], [.e, .a, .f],
      Derives.refl .di [.e, .a, .f],
      Derives.refl .di [.e, .a, .f]⟩,
    ⟨[.e, .f, .a, .f], [.e, .a, .f],
      coverEdge846,
      coverEdge667⟩,
    ⟨[.e, .f, .f], [.e, .a, .f],
      coverEdge948,
      coverEdge669⟩,
    ⟨[.e, .i, .a], [.e, .i, .a],
      Derives.refl .di [.e, .i, .a],
      Derives.refl .di [.e, .i, .a]⟩,
    ⟨[.e, .i, .f], [.e, .i, .f],
      Derives.refl .di [.e, .i, .f],
      Derives.refl .di [.e, .i, .f]⟩,
    ⟨[.f, .a, .f], [.f, .a, .f],
      Derives.refl .di [.f, .a, .f],
      Derives.refl .di [.f, .a, .f]⟩,
    ⟨[.f, .e, .a], [.f, .e, .a],
      Derives.refl .di [.f, .e, .a],
      Derives.refl .di [.f, .e, .a]⟩,
    ⟨[.f, .e, .f], [.f, .e, .a],
      coverEdge1259,
      coverEdge1249⟩,
    ⟨[.f, .e, .f, .a], [.f, .e, .a],
      coverEdge1267,
      coverEdge1251⟩,
    ⟨[.f, .f, .a], [.f, .f, .a],
      Derives.refl .di [.f, .f, .a],
      Derives.refl .di [.f, .f, .a]⟩,
    ⟨[.f, .i, .a], [.f, .i, .a],
      Derives.refl .di [.f, .i, .a],
      Derives.refl .di [.f, .i, .a]⟩,
    ⟨[.f, .i, .f], [.f, .i, .f],
      Derives.refl .di [.f, .i, .f],
      Derives.refl .di [.f, .i, .f]⟩,
    ⟨[.e, .a, .e, .a], [.e, .a, .e, .a],
      Derives.refl .di [.e, .a, .e, .a],
      Derives.refl .di [.e, .a, .e, .a]⟩,
    ⟨[.e, .a, .e, .f], [.e, .a, .e, .a],
      coverEdge642,
      coverEdge626⟩,
    ⟨[.e, .a, .e, .f, .a], [.e, .a, .e, .a],
      coverEdge652,
      coverEdge628⟩,
    ⟨[.e, .a, .i, .a], [.e, .a, .e, .a],
      coverEdge693,
      coverEdge630⟩,
    ⟨[.e, .a, .i, .e, .a], [.e, .a, .e, .a],
      coverEdge714,
      coverEdge633⟩,
    ⟨[.e, .a, .i, .e, .f], [.e, .a, .e, .a],
      (Derives.trans coverEdge722 coverEdge642),
      (Derives.trans coverEdge626 coverEdge644)⟩,
    ⟨[.e, .a, .i, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge728 coverEdge652),
      (Derives.trans coverEdge628 coverEdge653)⟩,
    ⟨[.e, .a, .i, .f], [.e, .a, .e, .a],
      (Derives.trans coverEdge733 coverEdge642),
      (Derives.trans coverEdge626 coverEdge647)⟩,
    ⟨[.e, .a, .i, .f, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge741 coverEdge652),
      (Derives.trans coverEdge628 coverEdge656)⟩,
    ⟨[.e, .f, .a, .e, .a], [.e, .a, .e, .a],
      coverEdge817,
      coverEdge637⟩,
    ⟨[.e, .f, .a, .e, .f], [.e, .a, .e, .a],
      (Derives.trans coverEdge831 coverEdge642),
      (Derives.trans coverEdge626 coverEdge648)⟩,
    ⟨[.e, .f, .a, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge839 coverEdge652),
      (Derives.trans coverEdge628 coverEdge657)⟩,
    ⟨[.e, .f, .a, .i, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge872 coverEdge693),
      (Derives.trans coverEdge630 coverEdge699)⟩,
    ⟨[.e, .f, .a, .i, .e, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge889 coverEdge714),
      (Derives.trans coverEdge633 coverEdge719)⟩,
    ⟨[.e, .f, .a, .i, .e, .f], [.e, .a, .e, .a],
      (Derives.trans coverEdge895 (Derives.trans coverEdge722 coverEdge642)),
      (Derives.trans coverEdge626 (Derives.trans coverEdge644 coverEdge725))⟩,
    ⟨[.e, .f, .a, .i, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge899 (Derives.trans coverEdge728 coverEdge652)),
      (Derives.trans coverEdge628 (Derives.trans coverEdge653 coverEdge730))⟩,
    ⟨[.e, .f, .a, .i, .f], [.e, .a, .e, .a],
      (Derives.trans coverEdge902 (Derives.trans coverEdge733 coverEdge642)),
      (Derives.trans coverEdge626 (Derives.trans coverEdge647 coverEdge738))⟩,
    ⟨[.e, .f, .a, .i, .f, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge908 (Derives.trans coverEdge741 coverEdge652)),
      (Derives.trans coverEdge628 (Derives.trans coverEdge656 coverEdge744))⟩,
    ⟨[.e, .f, .e, .a], [.e, .a, .e, .a],
      coverEdge926,
      coverEdge639⟩,
    ⟨[.e, .f, .e, .f], [.e, .a, .e, .a],
      (Derives.trans coverEdge935 coverEdge642),
      (Derives.trans coverEdge626 coverEdge650)⟩,
    ⟨[.e, .f, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge942 coverEdge652),
      (Derives.trans coverEdge628 coverEdge659)⟩,
    ⟨[.e, .f, .i, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge970 coverEdge693),
      (Derives.trans coverEdge630 coverEdge701)⟩,
    ⟨[.e, .f, .i, .e, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge989 coverEdge714),
      (Derives.trans coverEdge633 coverEdge721)⟩,
    ⟨[.e, .f, .i, .e, .f], [.e, .a, .e, .a],
      (Derives.trans coverEdge996 (Derives.trans coverEdge722 coverEdge642)),
      (Derives.trans coverEdge626 (Derives.trans coverEdge644 coverEdge727))⟩,
    ⟨[.e, .f, .i, .e, .f, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge1001 (Derives.trans coverEdge728 coverEdge652)),
      (Derives.trans coverEdge628 (Derives.trans coverEdge653 coverEdge732))⟩,
    ⟨[.e, .f, .i, .f], [.e, .a, .e, .a],
      (Derives.trans coverEdge1005 (Derives.trans coverEdge733 coverEdge642)),
      (Derives.trans coverEdge626 (Derives.trans coverEdge647 coverEdge740))⟩,
    ⟨[.e, .f, .i, .f, .a], [.e, .a, .e, .a],
      (Derives.trans coverEdge1012 (Derives.trans coverEdge741 coverEdge652)),
      (Derives.trans coverEdge628 (Derives.trans coverEdge656 coverEdge746))⟩,
    ⟨[.e, .a, .f, .a], [.e, .a, .f, .a],
      Derives.refl .di [.e, .a, .f, .a],
      Derives.refl .di [.e, .a, .f, .a]⟩,
    ⟨[.e, .f, .a, .f, .a], [.e, .a, .f, .a],
      coverEdge855,
      coverEdge677⟩,
    ⟨[.e, .f, .f, .a], [.e, .a, .f, .a],
      coverEdge954,
      coverEdge679⟩,
    ⟨[.e, .i, .e, .a], [.e, .i, .e, .a],
      Derives.refl .di [.e, .i, .e, .a],
      Derives.refl .di [.e, .i, .e, .a]⟩,
    ⟨[.e, .i, .e, .f], [.e, .i, .e, .a],
      coverEdge1060,
      coverEdge1053⟩,
    ⟨[.e, .i, .e, .f, .a], [.e, .i, .e, .a],
      coverEdge1065,
      coverEdge1055⟩,
    ⟨[.e, .i, .f, .a], [.e, .i, .f, .a],
      Derives.refl .di [.e, .i, .f, .a],
      Derives.refl .di [.e, .i, .f, .a]⟩,
    ⟨[.f, .a, .e, .a], [.f, .a, .e, .a],
      Derives.refl .di [.f, .a, .e, .a],
      Derives.refl .di [.f, .a, .e, .a]⟩,
    ⟨[.f, .a, .e, .f], [.f, .a, .e, .a],
      coverEdge1146,
      coverEdge1131⟩,
    ⟨[.f, .a, .e, .f, .a], [.f, .a, .e, .a],
      coverEdge1155,
      coverEdge1133⟩,
    ⟨[.f, .a, .i, .a], [.f, .a, .e, .a],
      coverEdge1190,
      coverEdge1135⟩,
    ⟨[.f, .a, .i, .e, .a], [.f, .a, .e, .a],
      coverEdge1207,
      coverEdge1138⟩,
    ⟨[.f, .a, .i, .e, .f], [.f, .a, .e, .a],
      (Derives.trans coverEdge1214 coverEdge1146),
      (Derives.trans coverEdge1131 coverEdge1148)⟩,
    ⟨[.f, .a, .i, .e, .f, .a], [.f, .a, .e, .a],
      (Derives.trans coverEdge1219 coverEdge1155),
      (Derives.trans coverEdge1133 coverEdge1156)⟩,
    ⟨[.f, .a, .i, .f], [.f, .a, .e, .a],
      (Derives.trans coverEdge1223 coverEdge1146),
      (Derives.trans coverEdge1131 coverEdge1151)⟩,
    ⟨[.f, .a, .i, .f, .a], [.f, .a, .e, .a],
      (Derives.trans coverEdge1230 coverEdge1155),
      (Derives.trans coverEdge1133 coverEdge1159)⟩,
    ⟨[.f, .a, .f, .a], [.f, .a, .f, .a],
      Derives.refl .di [.f, .a, .f, .a],
      Derives.refl .di [.f, .a, .f, .a]⟩,
    ⟨[.f, .i, .e, .a], [.f, .i, .e, .a],
      Derives.refl .di [.f, .i, .e, .a],
      Derives.refl .di [.f, .i, .e, .a]⟩,
    ⟨[.f, .i, .e, .f], [.f, .i, .e, .a],
      coverEdge1325,
      coverEdge1317⟩,
    ⟨[.f, .i, .e, .f, .a], [.f, .i, .e, .a],
      coverEdge1331,
      coverEdge1319⟩,
    ⟨[.f, .i, .f, .a], [.f, .i, .f, .a],
      Derives.refl .di [.f, .i, .f, .a],
      Derives.refl .di [.f, .i, .f, .a]⟩
  ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sigma_di_cover (p : Pattern) (h : p ∈ forms .sigma) :
    ∃ r ∈ sigmaDiReps, Derives .di p r ∧ Derives .di r p :=
  cover_of_entries .di .sigma sigmaDiReps sigmaDiEntries (by decide) (by decide) p h

theorem sigma_di_cover_full (p : Pattern) (hl : level p = 4) (hs : side p = some .sigma) :
    ∃ r ∈ sigmaDiReps, Derives .di p r ∧ Derives .di r p :=
  cover_full sigma_di_cover p hl hs
-- END GENERATED CERTIFICATES

end QP4.FiniteCover
