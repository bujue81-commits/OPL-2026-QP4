import Std

namespace QP4

inductive Q where
  | e | a | i | f
  deriving DecidableEq, Repr

abbrev Pattern := List Q

def Q.dual : Q → Q
  | .e => .a
  | .a => .e
  | .i => .f
  | .f => .i

def dual (p : Pattern) : Pattern := p.map Q.dual

theorem dual_dual (p : Pattern) : dual (dual p) = p := by
  induction p with
  | nil => rfl
  | cons q p ih => cases q <;> simp [dual, Q.dual] at ih ⊢ <;> exact ih

def Q.expand : Q → Pattern
  | .e => [.e]
  | .a => [.a]
  | .i => [.a, .e]
  | .f => [.e, .a]

def expand (p : Pattern) : Pattern := p.flatMap Q.expand

inductive Side where
  | sigma | pi
  deriving DecidableEq, Repr

def Q.first : Q → Side
  | .e | .f => .sigma
  | .a | .i => .pi

def Q.last : Q → Side
  | .e | .i => .sigma
  | .a | .f => .pi

def Q.internalChanges : Q → Nat
  | .e | .a => 0
  | .i | .f => 1

def changesBetween (q r : Q) : Nat := if q.last = r.first then 0 else 1

/-- Number of changes in the ordinary expansion, with no leading boundary. -/
def changes : Pattern → Nat
  | [] => 0
  | [q] => q.internalChanges
  | q :: r :: p => q.internalChanges + changesBetween q r + changes (r :: p)

def level (p : Pattern) : Nat := if p.isEmpty then 0 else changes p + 1

def side (p : Pattern) : Option Side := p.head?.map Q.first

def ordinaryRepeat : Q → Q → Bool
  | .e, .e | .a, .a => true
  | _, _ => false

def reduced : Pattern → Bool
  | [] | [_] => true
  | q :: r :: p => !ordinaryRepeat q r && reduced (r :: p)

def push (q : Q) : Pattern → Pattern
  | [] => [q]
  | r :: p => if ordinaryRepeat q r then r :: p else q :: r :: p

def normalize : Pattern → Pattern
  | [] => []
  | q :: p => push q (normalize p)

private theorem reduced_push (q : Q) (p : Pattern) (h : reduced p = true) :
    reduced (push q p) = true := by
  cases p with
  | nil => rfl
  | cons r p => cases q <;> cases r <;> simp [push, ordinaryRepeat, reduced, h]

theorem reduced_normalize (p : Pattern) : reduced (normalize p) = true := by
  induction p with
  | nil => rfl
  | cons q p ih => exact reduced_push q (normalize p) ih

private theorem head_push (q : Q) (p : Pattern) : (push q p).head? = some q := by
  cases p with
  | nil => rfl
  | cons r p => cases q <;> cases r <;> rfl

theorem head_normalize (p : Pattern) : (normalize p).head? = p.head? := by
  cases p with
  | nil => rfl
  | cons q p => exact head_push q (normalize p)

private theorem changes_push (q : Q) (p : Pattern) :
    changes (push q p) = changes (q :: p) := by
  cases p with
  | nil => rfl
  | cons r p => cases q <;> cases r <;>
      simp [push, ordinaryRepeat, changes, changesBetween, Q.first, Q.last, Q.internalChanges]

theorem changes_normalize (p : Pattern) : changes (normalize p) = changes p := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change changes (push q (normalize p)) = changes (q :: p)
    rw [changes_push]
    have hh := head_normalize p
    cases p with
    | nil => rfl
    | cons r p =>
      cases hn : normalize (r :: p) with
      | nil => simp [hn] at hh
      | cons r' p' =>
        simp [hn] at hh
        subst r'
        rw [hn] at ih
        simp only [changes, ih]

theorem level_normalize (p : Pattern) : level (normalize p) = level p := by
  have hh := head_normalize p
  have hc := changes_normalize p
  cases p with
  | nil => rfl
  | cons q p => cases hn : normalize (q :: p) <;> simp_all [level]

theorem side_normalize (p : Pattern) : side (normalize p) = side p := by
  simp [side, head_normalize]

/-- Kihara's five elementary absorption operations, with arbitrary prefix. -/
inductive Step : Pattern → Pattern → Prop where
  | expandI (p : Pattern) : Step (.i :: p) (.a :: .e :: p)
  | expandF (p : Pattern) : Step (.f :: p) (.e :: .a :: p)
  | mergeE (p : Pattern) : Step (.e :: .e :: p) (.e :: p)
  | mergeA (p : Pattern) : Step (.a :: .a :: p) (.a :: p)
  | insert (q : Q) (p : Pattern) : Step p (q :: p)
  | under (q : Q) {p r : Pattern} : Step p r → Step (q :: p) (q :: r)

inductive Absorbs : Pattern → Pattern → Prop where
  | refl (p : Pattern) : Absorbs p p
  | step {p r s : Pattern} : Step p r → Absorbs r s → Absorbs p s

theorem Absorbs.trans {p r s : Pattern} (h : Absorbs p r) (k : Absorbs r s) :
    Absorbs p s := by
  induction h with
  | refl => exact k
  | step h _ ih => exact .step h (ih k)

theorem Absorbs.under (q : Q) {p r : Pattern} (h : Absorbs p r) :
    Absorbs (q :: p) (q :: r) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.under q h) ih

theorem Step.dual {p r : Pattern} (h : Step p r) : Step (dual p) (dual r) := by
  induction h with
  | expandI p => exact .expandF (QP4.dual p)
  | expandF p => exact .expandI (QP4.dual p)
  | mergeE p => exact .mergeA (QP4.dual p)
  | mergeA p => exact .mergeE (QP4.dual p)
  | insert q p => exact .insert q.dual (QP4.dual p)
  | under q _ ih => exact .under q.dual ih

theorem Absorbs.dual {p r : Pattern} (h : Absorbs p r) : Absorbs (dual p) (dual r) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step h.dual ih

def MutualAbsorption (p r : Pattern) : Prop := Absorbs p r ∧ Absorbs r p

theorem mutualAbsorption_isEquivalence : Equivalence MutualAbsorption := by
  exact ⟨fun p => ⟨.refl p, .refl p⟩, fun h => ⟨h.2, h.1⟩,
    fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

theorem absorbs_expand (p : Pattern) : Absorbs p (expand p) := by
  induction p with
  | nil => exact .refl _
  | cons q p ih =>
    cases q with
    | e => exact ih.under .e
    | a => exact ih.under .a
    | i => exact .step (.expandI p) ((ih.under .e).under .a)
    | f => exact .step (.expandF p) ((ih.under .a).under .e)

private theorem push_absorbs (q : Q) (p : Pattern) :
    Absorbs (q :: p) (push q p) ∧ Absorbs (push q p) (q :: p) := by
  cases p with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons r p =>
    cases q <;> cases r <;> simp [push, ordinaryRepeat]
    all_goals first
      | exact ⟨.step (.mergeE p) (.refl _), .step (.insert .e _) (.refl _)⟩
      | exact ⟨.step (.mergeA p) (.refl _), .step (.insert .a _) (.refl _)⟩
      | exact .refl _
      | exact ⟨.refl _, .refl _⟩

theorem normalize_absorbs (p : Pattern) :
    Absorbs p (normalize p) ∧ Absorbs (normalize p) p := by
  induction p with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons q p ih =>
    exact ⟨(ih.1.under q).trans (push_absorbs q (normalize p)).1,
           (push_absorbs q (normalize p)).2.trans (ih.2.under q)⟩

private theorem reduced_length_charge (q : Q) (p : Pattern) (h : reduced (q :: p) = true) :
    (q :: p).length + q.internalChanges ≤ 2 * changes (q :: p) + 1 := by
  induction p generalizing q with
  | nil => cases q <;> decide
  | cons r p ih =>
    have hh : (!ordinaryRepeat q r) = true ∧ reduced (r :: p) = true := by
      simpa only [reduced, Bool.and_eq_true] using h
    have hr := ih r hh.2
    have cost : 1 ≤ q.internalChanges + r.internalChanges + 2 * changesBetween q r := by
      have hd := hh.1
      cases q <;> cases r <;> simp_all [ordinaryRepeat, changesBetween, Q.first, Q.last,
        Q.internalChanges]
    simp only [List.length_cons, changes] at hr ⊢
    omega

theorem reduced_length (q : Q) (p : Pattern) (h : reduced (q :: p) = true) :
    (q :: p).length ≤ 2 * level (q :: p) - 1 := by
  have hc := reduced_length_charge q p h
  simp only [level, List.isEmpty_cons, Bool.false_eq_true, if_false]
  omega

theorem levelFour_cover (p : Pattern) (h : level p = 4) :
    Absorbs p (normalize p) ∧ Absorbs (normalize p) p ∧
      side (normalize p) = side p ∧ level (normalize p) = 4 ∧
      reduced (normalize p) = true ∧ (normalize p).length ≤ 7 := by
  have hl : level (normalize p) = 4 := (level_normalize p).trans h
  have hr := reduced_normalize p
  refine ⟨(normalize_absorbs p).1, (normalize_absorbs p).2, side_normalize p, hl, hr, ?_⟩
  cases he : normalize p with
  | nil => simp [he]
  | cons q r =>
    rw [he] at hl hr
    simpa [hl] using reduced_length q r hr

def alphabet : List Q := [.e, .a, .i, .f]

def admissible (p : Pattern) : Bool := reduced p && decide (changes p ≤ 3)

/-- Generate words through level four, pruning ordinary repetitions and excess changes. -/
def words : Nat → List Pattern
  | 0 => [[]]
  | n + 1 => [] :: alphabet.flatMap (fun q => ((words n).map (List.cons q)).filter admissible)

private theorem admissible_tail (q : Q) (p : Pattern) (ha : admissible (q :: p) = true) :
    admissible p = true := by
  cases p with
  | nil => rfl
  | cons r p =>
    simp only [admissible, reduced, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    refine ⟨ha.1.2, ?_⟩
    simp only [changes] at ha
    omega

theorem mem_words (p : Pattern) (n : Nat) (h : p.length ≤ n) (ha : admissible p = true) :
    p ∈ words n := by
  induction n generalizing p with
  | zero => have hp : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
            simp [words, hp]
  | succ n ih =>
    cases p with
    | nil => simp [words]
    | cons q p =>
      simp only [words, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap, List.mem_filter]
      have hq : q ∈ alphabet := by cases q <;> simp [alphabet]
      have hm := ih p (by simpa using h) (admissible_tail q p ha)
      exact ⟨q, hq, List.mem_map.mpr ⟨p, hm, rfl⟩, ha⟩

def forms (s : Side) : List Pattern := (words 7).filter fun p =>
  reduced p && decide (level p = 4) && decide (side p = some s)

theorem mem_forms (p : Pattern) (s : Side) (h : level p = 4) (hs : side p = some s) :
    normalize p ∈ forms s := by
  obtain ⟨_, _, hside, hlevel, hred, hlen⟩ := levelFour_cover p h
  have hc : changes (normalize p) ≤ 3 := by
    unfold level at hlevel
    split at hlevel <;> omega
  have ha : admissible (normalize p) = true := by simp [admissible, hred, hc]
  simp [forms, mem_words (normalize p) 7 hlen ha, hside, hlevel, hred, hs]

set_option maxRecDepth 4096 in
theorem sigma_forms_count : (forms .sigma).length = 61 := by decide

set_option maxRecDepth 4096 in
theorem pi_forms_count : (forms .pi).length = 61 := by decide

set_option maxRecDepth 4096 in
theorem sigma_forms_distinct : (forms .sigma).Nodup := by decide

set_option maxRecDepth 4096 in
theorem pi_forms_distinct : (forms .pi).Nodup := by decide

/-- Semantic witness types. An empty matrix has a trivial witness when true. -/
def Witness : Pattern → Type
  | [] => Unit
  | .e :: p => Nat × Witness p
  | .a :: p => Nat → Witness p
  | .i :: p => Nat → Nat × Witness p
  | .f :: p => Nat × (Nat → Witness p)

abbrev Matrix := List Nat → Prop

def Valid : (p : Pattern) → Matrix → Witness p → Prop
  | [], rel, _ => rel []
  | .e :: p, rel, w => Valid p (fun t => rel (w.1 :: t)) w.2
  | .a :: p, rel, w => ∀ i, Valid p (fun t => rel (i :: t)) (w i)
  | .i :: p, rel, w => ∀ b, b ≤ (w b).1 ∧ Valid p (fun t => rel ((w b).1 :: t)) (w b).2
  | .f :: p, rel, w => ∀ i, w.1 ≤ i → Valid p (fun t => rel (i :: t)) (w.2 i)

def insertDummy (rel : Matrix) : Matrix
  | [] => rel []
  | _ :: t => rel t

def insertWitness (p : Pattern) (w : Witness p) : (q : Q) → Witness (q :: p)
  | .e => (0, w)
  | .a => fun _ => w
  | .i => fun b => (b, w)
  | .f => (0, fun _ => w)

def removeWitness (p : Pattern) : (q : Q) → Witness (q :: p) → Witness p
  | .e, w => w.2
  | .a, w => w 0
  | .i, w => (w 0).2
  | .f, w => w.2 w.1

theorem insertWitness_valid (q : Q) (p : Pattern) (rel : Matrix) (w : Witness p)
    (h : Valid p rel w) : Valid (q :: p) (insertDummy rel) (insertWitness p w q) := by
  cases q <;> simp [Valid, insertDummy, insertWitness, h]

theorem removeWitness_valid (q : Q) (p : Pattern) (rel : Matrix) (w : Witness (q :: p))
    (h : Valid (q :: p) (insertDummy rel) w) : Valid p rel (removeWitness p q w) := by
  cases q with
  | e => exact h
  | a => exact h 0
  | i => exact (h 0).2
  | f => exact h w.1 (Nat.le_refl _)

def repeatRows (row : Nat → Nat) (rel : Matrix) : Matrix
  | [] => rel []
  | i :: t => rel (row i :: t)

def repeatEForward (p : Pattern) (pick : Nat → Nat → Nat)
    (w : Witness (.e :: p)) : Witness (.i :: p) := fun b => (pick w.1 b, w.2)

def repeatEBackward (p : Pattern) (row : Nat → Nat)
    (w : Witness (.i :: p)) : Witness (.e :: p) := (row (w 0).1, (w 0).2)

def repeatAForward (p : Pattern) (row : Nat → Nat)
    (w : Witness (.a :: p)) : Witness (.f :: p) := (0, fun t => w (row t))

def repeatABackward (p : Pattern) (pick : Nat → Nat → Nat)
    (w : Witness (.f :: p)) : Witness (.a :: p) := fun i => w.2 (pick i w.1)

section Repetition

variable (p : Pattern) (rel : Matrix) (row : Nat → Nat) (pick : Nat → Nat → Nat)
theorem repeatEForward_valid (roundtrip : ∀ i b, row (pick i b) = i)
    (large : ∀ i b, b ≤ pick i b) (w : Witness (.e :: p)) (h : Valid (.e :: p) rel w) :
    Valid (.i :: p) (repeatRows row rel) (repeatEForward p pick w) := by
  intro b
  refine ⟨large w.1 b, ?_⟩
  simpa [Valid, repeatEForward, repeatRows, roundtrip] using h

theorem repeatEBackward_valid (w : Witness (.i :: p))
    (h : Valid (.i :: p) (repeatRows row rel) w) :
    Valid (.e :: p) rel (repeatEBackward p row w) :=
  (h 0).2

theorem repeatAForward_valid (w : Witness (.a :: p)) (h : Valid (.a :: p) rel w) :
    Valid (.f :: p) (repeatRows row rel) (repeatAForward p row w) := by
  intro t _
  exact h (row t)

theorem repeatABackward_valid (roundtrip : ∀ i b, row (pick i b) = i)
    (large : ∀ i b, b ≤ pick i b) (w : Witness (.f :: p))
    (h : Valid (.f :: p) (repeatRows row rel) w) :
    Valid (.a :: p) rel (repeatABackward p pick w) := by
  intro i
  have hw := h (pick i w.1) (large i w.1)
  simpa [repeatRows, repeatABackward, roundtrip] using hw

theorem repeatE_iff (roundtrip : ∀ i b, row (pick i b) = i) (large : ∀ i b, b ≤ pick i b) :
    (∃ w, Valid (.e :: p) rel w) ↔ (∃ w, Valid (.i :: p) (repeatRows row rel) w) := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨_, repeatEForward_valid p rel row pick roundtrip large w h⟩
  · rintro ⟨w, h⟩
    exact ⟨_, repeatEBackward_valid p rel row w h⟩

theorem repeatA_iff (roundtrip : ∀ i b, row (pick i b) = i) (large : ∀ i b, b ≤ pick i b) :
    (∃ w, Valid (.a :: p) rel w) ↔ (∃ w, Valid (.f :: p) (repeatRows row rel) w) := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨_, repeatAForward_valid p rel row w h⟩
  · rintro ⟨w, h⟩
    exact ⟨_, repeatABackward_valid p rel row pick roundtrip large w h⟩

end Repetition

/-! Witness patching for the `FIA` separation. -/

abbrev FIASelector := Nat → Nat → Nat

def FIAValid (rel : Matrix) (cutoff : Nat) (select : FIASelector) : Prop :=
  ∀ j, cutoff ≤ j → ∀ d,
    d ≤ select j d ∧ ∀ t, rel [j, select j d, t]

def makeFIAWitness (cutoff : Nat) (select : FIASelector) : Witness [.f, .i, .a] :=
  (cutoff, fun j d => (select j d, fun _ => ()))

theorem fia_valid_iff (rel : Matrix) (cutoff : Nat) (select : FIASelector) :
    Valid [.f, .i, .a] rel (makeFIAWitness cutoff select) ↔ FIAValid rel cutoff select := by
  rfl

theorem fia_raise_cutoff (rel : Matrix) (old new : Nat) (select : FIASelector)
    (hcutoff : old ≤ new) (hvalid : FIAValid rel old select) : FIAValid rel new select := by
  intro j hj d
  exact hvalid j (Nat.le_trans hcutoff hj) d

def patchFIA (select : FIASelector) (keep : Nat → Nat → Option Nat) : FIASelector :=
  fun j d => (keep j d).getD (select j d)

theorem fia_patch_valid (rel : Matrix) (cutoff : Nat) (select : FIASelector)
    (keep : Nat → Nat → Option Nat) (hvalid : FIAValid rel cutoff select)
    (hkeep : ∀ j, cutoff ≤ j → ∀ d k, keep j d = some k → d ≤ k ∧ ∀ t, rel [j, k, t]) :
    FIAValid rel cutoff (patchFIA select keep) := by
  intro j hj d
  cases h : keep j d with
  | none => simpa [patchFIA, h] using hvalid j hj d
  | some k => simpa [patchFIA, h] using hkeep j hj d k h

theorem fia_closed_test (approximation : Nat → Matrix) (limit : Matrix) (j k : Nat)
    (stable : ∀ t, ∃ stage, ∀ n, stage ≤ n →
      (approximation n [j, k, t] ↔ limit [j, k, t]))
    (accepted : ∀ n t, approximation n [j, k, t]) : ∀ t, limit [j, k, t] := by
  intro t
  obtain ⟨stage, h⟩ := stable t
  exact (h stage (Nat.le_refl stage)).mp (accepted stage t)

/-- Retained fields bridge the interval before the replacement cutoff. -/
theorem cofinite_scalar_patch (accepted : Nat → Nat → Prop)
    (cutoff replacementCutoff : Nat) (replacement : Nat → Nat)
    (retained : Nat → Option Nat)
    (validReplacement : ∀ j, replacementCutoff ≤ j → accepted j (replacement j))
    (validRetained : ∀ j k, cutoff ≤ j → retained j = some k → accepted j k)
    (bridged : ∀ j, cutoff ≤ j → j < replacementCutoff → ∃ k, retained j = some k) :
    ∀ j, cutoff ≤ j → accepted j ((retained j).getD (replacement j)) := by
  intro j hj
  cases h : retained j with
  | some k => simpa [h] using validRetained j k hj h
  | none =>
    have hCutoff : replacementCutoff ≤ j := by
      by_cases late : replacementCutoff ≤ j
      · exact late
      · obtain ⟨k, hk⟩ := bridged j hj (Nat.lt_of_not_ge late)
        simp [h] at hk
    simpa [h] using validReplacement j hCutoff

/-- Raise a cutoff past each subrow without observed positive evidence. -/
def cutoffEstimate (seen : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 => if seen b then cutoffEstimate seen b else b + 1

theorem cutoffEstimate_le_iff (seen : Nat → Bool) (bound cutoff : Nat) :
    cutoffEstimate seen bound ≤ cutoff ↔
      ∀ t, t < bound → cutoff ≤ t → seen t = true := by
  induction bound with
  | zero => simp [cutoffEstimate]
  | succ b ih =>
    by_cases observed : seen b = true
    · simp only [cutoffEstimate, observed, if_true, ih]
      constructor
      · intro before t ht hc
        by_cases last : t = b
        · subst t
          exact observed
        · exact before t (by omega) hc
      · intro through t ht hc
        exact through t (by omega) hc
    · have unseen : seen b = false := by
        cases value : seen b <;> simp_all
      simp only [cutoffEstimate, unseen, Bool.false_eq_true, if_false]
      constructor
      · intro h t ht hc
        omega
      · intro h
        by_cases late : b + 1 ≤ cutoff
        · exact late
        · exact False.elim (observed (h b (by omega) (by omega)))

theorem cutoffEstimate_le_bound (seen : Nat → Bool) (bound : Nat) :
    cutoffEstimate seen bound ≤ bound := by
  apply (cutoffEstimate_le_iff seen bound bound).mpr
  intro t ht hc
  omega

theorem cutoffEstimate_antitone (earlier later : Nat → Bool) (bound : Nat)
    (evidencePersists : ∀ t, earlier t = true → later t = true) :
    cutoffEstimate later bound ≤ cutoffEstimate earlier bound := by
  apply (cutoffEstimate_le_iff later bound (cutoffEstimate earlier bound)).mpr
  have valid := (cutoffEstimate_le_iff earlier bound _).mp (Nat.le_refl _)
  intro t ht hc
  exact evidencePersists t (valid t ht hc)

theorem cutoffEstimate_eventuallyStable (evidence : Nat → Nat → Bool) (final : Nat → Bool)
    (bound : Nat) (stable : ∀ t, t < bound → ∃ start, ∀ s, start ≤ s → evidence s t = final t) :
    ∃ start, ∀ s, start ≤ s → cutoffEstimate (evidence s) bound = cutoffEstimate final bound := by
  induction bound with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ b ih =>
    obtain ⟨prefixStart, prefixStable⟩ := ih (fun t ht => stable t (by omega))
    obtain ⟨lastStart, lastStable⟩ := stable b (by omega)
    refine ⟨max prefixStart lastStart, ?_⟩
    intro s hs
    rw [cutoffEstimate, cutoffEstimate, lastStable s (by omega), prefixStable s (by omega)]

/-- Extend a frozen prefix of an II witness once its labels survive at a new input. -/
theorem extendSurvivingPrefix (allowed : Nat → Prop) (h : Nat → Nat) (m : Nat)
    (bound : ∀ d, d ≤ h d) (survive : ∀ d, d < m → allowed (h d))
    (cofinal : ∀ d, ∃ k, d ≤ k ∧ allowed k) :
    ∃ u : Nat → Nat, (∀ d, d < m → u d = h d) ∧ (∀ d, d ≤ u d ∧ allowed (u d)) := by
  classical
  let u := fun d => if d < m then h d else Classical.choose (cofinal d)
  refine ⟨u, ?_, ?_⟩
  · intro d hd
    simp [u, hd]
  · intro d
    by_cases hd : d < m
    · simpa [u, hd] using And.intro (bound d) (survive d hd)
    · simpa [u, hd] using Classical.choose_spec (cofinal d)

/-- Excluding a bounded set of labels gives one estimate for every late coordinate. -/
theorem uniformTailOfEscape (h : Nat → Nat → Nat) (exceptional : Nat → Prop) (D : Nat)
    (selector : ∀ j d, d ≤ h j d)
    (below : ∀ k, exceptional k → k < D)
    (escape : ∀ j d, h j d ≤ j → exceptional (h j d)) :
    ∀ M j, M ≤ j → ∀ d, D ≤ d → M < h j d := by
  intro M j hMj d hDd
  apply Nat.lt_of_not_ge
  intro small
  have member := escape j d (Nat.le_trans small hMj)
  have ltD := below (h j d) member
  have bound := selector j d
  omega

/-- Positive evidence on the missing interval lowers a valid cutoff. -/
theorem lowerCutoffWithEvidence (present : Nat → Prop) (q p : Nat)
    (tail : ∀ i, p ≤ i → present i)
    (interval : ∀ i, q ≤ i → i < p → present i) :
    ∀ i, q ≤ i → present i := by
  intro i hqi
  rcases Nat.lt_or_ge i p with before | after
  · exact interval i hqi before
  · exact tail i after

/-- An interval of positive evidence certifies that a lower estimate has reached the least cutoff. -/
theorem lowerEstimate_eq_cutoff (present : Nat → Prop) (estimate cutoff bound : Nat)
    (lower : estimate ≤ cutoff) (upper : cutoff ≤ bound)
    (lastGap : 0 < cutoff → ¬ present (cutoff - 1))
    (interval : ∀ i, estimate ≤ i → i < bound → present i) :
    estimate = cutoff := by
  apply Nat.le_antisymm lower
  apply Nat.le_of_not_gt
  intro strict
  exact lastGap (by omega) (interval (cutoff - 1) (by omega) (by omega))

/-- A label requiring certificates through its index cannot pass the first failed row. -/
theorem labelBelowFailedRow (admitted rowHasCutoff : Nat → Prop)
    (gate : ∀ k, admitted k → ∀ n, n ≤ k → rowHasCutoff n)
    (failed : Nat) (missing : ¬ rowHasCutoff failed) :
    ∀ k, admitted k → k < failed := by
  intro k hk
  apply Nat.lt_of_not_ge
  intro h
  exact missing (gate k hk failed h)

/-- A successful label can serve at every selector position up to its own index. -/
theorem extendConstantSelector (allowed : Nat → Prop) (k : Nat) (valid : allowed k)
    (cofinal : ∀ d, ∃ j, d ≤ j ∧ allowed j) :
    ∃ h : Nat → Nat, (∀ d, d ≤ k → h d = k) ∧ (∀ d, d ≤ h d ∧ allowed (h d)) := by
  obtain ⟨h, agrees, legal⟩ :=
    extendSurvivingPrefix allowed (fun d => max d k) (k + 1)
      (fun d => Nat.le_max_left d k)
      (fun d hd => by simpa [Nat.max_eq_right (Nat.le_of_lt_succ hd)] using valid)
      cofinal
  refine ⟨h, ?_, legal⟩
  intro d hd
  simpa [Nat.max_eq_right hd] using agrees d (Nat.lt_succ_of_le hd)

/-- Place a unique positive so a finite initial segment agrees with a requested trace. -/
theorem matchSingletonTrace (actual requested : Option Nat) (floor bound : Nat)
    (supported : ∀ t, requested = some t → ∃ u, actual = some u)
    (late : ∀ t, requested = some t → floor ≤ t) :
    ∃ placed : Option Nat,
      (placed = none ↔ actual = none) ∧
      (∀ t, placed = some t → floor ≤ t) ∧
      (∀ t, t < bound → (placed = some t ↔ requested = some t)) := by
  cases requested with
  | some v =>
    obtain ⟨u, rfl⟩ := supported v rfl
    exact ⟨some v, by simp, late, fun _ _ => Iff.rfl⟩
  | none =>
    cases actual with
    | none => exact ⟨none, Iff.rfl, late, fun _ _ => Iff.rfl⟩
    | some u =>
      refine ⟨some (max floor bound), by simp, ?_, ?_⟩
      · intro t ht
        cases ht
        exact Nat.le_max_left _ _
      · intro t ht
        have hne : max floor bound ≠ t := by
          have hb := Nat.le_max_right floor bound
          omega
        simp [hne]

/-- The row accepting precisely i + observedWeight ≥ j has least cutoff j - observedWeight. -/
theorem leastCutoffOfWeight (j observedWeight : Nat) (bounded : observedWeight ≤ j) :
    (∀ i, j - observedWeight ≤ i → j ≤ i + observedWeight) ∧
    (∀ b, (∀ i, b ≤ i → j ≤ i + observedWeight) → j - observedWeight ≤ b) ∧
    j - (j - observedWeight) = observedWeight := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    omega
  · intro b tail
    have atBound := tail b (Nat.le_refl b)
    omega
  · omega

/-- Validity of a tail cutoff in a finite-prefix conjunction row. -/
def rowTail (hit : Nat → Nat → Nat → Bool) (n c : Nat) : Prop :=
  ∀ i, c ≤ i → ∃ t, hit n i t = true

/-- Every hit in the predecessor subrow must give a valid backup cutoff.
    Checking just the first hit is equivalent since a tail persists at larger bounds. -/
def delayedLabel (hit : Nat → Nat → Nat → Bool) (n c : Nat) : Prop :=
  rowTail hit n c ∧
    (0 < c → ∀ t, hit n (c - 1) t = true → rowTail hit (max n c) t)

def delayedChoice (hit : Nat → Nat → Nat → Bool) (bounds : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 =>
    if (List.range (bounds (max n (c + 1)) + 1)).any (hit n c) then
      delayedChoice hit bounds n c
    else c + 1

theorem delayedChoice_correct (hit : Nat → Nat → Nat → Bool) (bounds : Nat → Nat) (n : Nat)
    (valid : ∀ m, rowTail hit m (bounds m)) (c : Nat) :
    rowTail hit n c → delayedLabel hit n (delayedChoice hit bounds n c) := by
  induction c with
  | zero =>
    intro tail
    exact ⟨tail, by simp [delayedChoice]⟩
  | succ c ih =>
    intro tail
    unfold delayedChoice
    split
    · rename_i early
      obtain ⟨t, _, ht⟩ := List.any_eq_true.mp early
      apply ih
      intro i hci
      by_cases eq : i = c
      · subst i
        exact ⟨t, ht⟩
      · exact tail i (by omega)
    · rename_i missed
      refine ⟨tail, ?_⟩
      intro _ t ht i hti
      apply valid (max n (c + 1)) i
      by_cases before : t ≤ bounds (max n (c + 1))
      · exact False.elim (missed (List.any_eq_true.mpr
          ⟨t, List.mem_range.mpr (by omega), ht⟩))
      · omega

theorem delayedLabel_recoversBackup (hit : Nat → Nat → Nat → Bool) (n c q b : Nat)
    (accepted : delayedLabel hit n c) (bound : rowTail hit n b)
    (largeCutoff : b < c) (reaches : q ≤ c) :
    ∃ t, hit n (c - 1) t = true ∧ q ≤ max n c ∧ rowTail hit (max n c) t := by
  obtain ⟨t, ht⟩ := bound (c - 1) (by omega)
  exact ⟨t, ht, Nat.le_trans reaches (Nat.le_max_right n c), accepted.2 (by omega) t ht⟩

/-- A subrow accepts after all challenges through its index have received an answer. -/
def prefixHit (r : Nat → Nat → Bool) (i t : Nat) : Bool :=
  (List.range (i + 1)).all fun u => (List.range (t + 1)).any (r u)

theorem prefixHit_iff (r : Nat → Nat → Bool) (i t : Nat) :
    prefixHit r i t = true ↔ ∀ u, u ≤ i → ∃ v, v ≤ t ∧ r u v = true := by
  simp only [prefixHit, List.all_eq_true, List.any_eq_true, List.mem_range,
    Nat.lt_succ_iff]

theorem finiteResponseBound (r : Nat → Nat → Bool) (answers : ∀ u, ∃ v, r u v = true)
    (i : Nat) : ∃ t, prefixHit r i t = true := by
  induction i with
  | zero =>
    obtain ⟨v, hv⟩ := answers 0
    exact ⟨v, (prefixHit_iff ..).mpr (by
      intro u hu
      have : u = 0 := by omega
      subst u
      exact ⟨v, Nat.le_refl _, hv⟩)⟩
  | succ i ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨v, hv⟩ := answers (i + 1)
    refine ⟨max t v, (prefixHit_iff ..).mpr ?_⟩
    intro u hu
    by_cases eq : u = i + 1
    · exact ⟨v, Nat.le_max_right _ _, eq ▸ hv⟩
    · obtain ⟨w, hw, hit⟩ := (prefixHit_iff ..).mp ht u (by omega)
      exact ⟨w, Nat.le_trans hw (Nat.le_max_left _ _), hit⟩

/-- Even a tail of successful subrows certifies every challenge in a candidate row. -/
theorem prefixRowTail_iff (r : Nat → Nat → Bool) (b : Nat) :
    rowTail (fun _ => prefixHit r) 0 b ↔ ∀ u, ∃ v, r u v = true := by
  constructor
  · intro tail u
    obtain ⟨t, ht⟩ := tail (max b u) (Nat.le_max_left _ _)
    obtain ⟨v, _, hv⟩ := (prefixHit_iff ..).mp ht u (Nat.le_max_right _ _)
    exact ⟨v, hv⟩
  · intro answers i _
    exact finiteResponseBound r answers i

/-- Read one coordinate from each cofinally long table. Different tables may disagree. -/
def pickFromTables {α : Type} (level : Nat → Nat) (reaches : ∀ d, d ≤ level d)
    (tables : (d : Nat) → Fin (level d + 1) → α) (d : Nat) : α :=
  tables d ⟨d, Nat.lt_succ_of_le (reaches d)⟩

theorem pickFromTables_valid {α : Type} (allowed : Nat → α → Prop)
    (level : Nat → Nat) (reaches : ∀ d, d ≤ level d)
    (tables : (d : Nat) → Fin (level d + 1) → α)
    (valid : ∀ d i, allowed i.val (tables d i)) :
    ∀ d, allowed d (pickFromTables level reaches tables d) :=
  fun d => valid d ⟨d, Nat.lt_succ_of_le (reaches d)⟩

/-- At stage t, write in the visible square except at the reserved subrow. -/
def reservedHit (marker : Nat → Nat) (j i t : Nat) : Bool :=
  decide (j ≤ t ∧ i ≤ t ∧ marker t ≠ i)

theorem reservedRowAtMostOneGap (marker : Nat → Nat) (j i k : Nat)
    (gapI : ∀ t, reservedHit marker j i t = false)
    (gapK : ∀ t, reservedHit marker j k t = false) : i = k := by
  let t := max j (max i k)
  have hj : j ≤ t := Nat.le_max_left ..
  have hi : i ≤ t := Nat.le_trans (Nat.le_max_left i k) (Nat.le_max_right ..)
  have hk : k ≤ t := Nat.le_trans (Nat.le_max_right i k) (Nat.le_max_right ..)
  have eqI : marker t = i := by simpa [reservedHit, hj, hi] using gapI t
  have eqK : marker t = k := by simpa [reservedHit, hj, hk] using gapK t
  exact eqI.symm.trans eqK

/-- Every reservation schedule leaves a valid cutoff, before any finiteness promise is used. -/
theorem reservedRowHasCutoff (marker : Nat → Nat) (j : Nat) :
    ∃ b, rowTail (reservedHit marker) j b := by
  classical
  have gap (i : Nat) (missing : ¬ ∃ t, reservedHit marker j i t = true) :
      ∀ t, reservedHit marker j i t = false := by
    intro t
    cases eq : reservedHit marker j i t with
    | false => rfl
    | true => exact False.elim (missing ⟨t, eq⟩)
  by_cases holes : ∃ i, ∀ t, reservedHit marker j i t = false
  · obtain ⟨k, hk⟩ := holes
    refine ⟨k + 1, ?_⟩
    intro i hi
    apply Classical.byContradiction
    intro missing
    have := reservedRowAtMostOneGap marker j i k (gap i missing) hk
    omega
  · refine ⟨0, ?_⟩
    intro i _
    exact Classical.byContradiction fun missing => holes ⟨i, gap i missing⟩

/-- Threshold tests on the streams leave precisely the first quietCount subrows empty. -/
theorem sortThresholdHit (streamCount quietCount i : Nat) (bounded : quietCount ≤ streamCount) :
    (streamCount ≤ i ∨ streamCount - i ≤ streamCount - quietCount) ↔ quietCount ≤ i := by
  omega

theorem sortThresholdLeastCutoff (quietCount b : Nat) :
    (∀ i, b ≤ i → quietCount ≤ i) ↔ quietCount ≤ b := by
  exact ⟨fun h => h b (Nat.le_refl b), fun hb _ hi => Nat.le_trans hb hi⟩

/-- A single reserved empty position refutes every cutoff up to its index. -/
theorem boundedOutputsMissGap (hit : Nat → Nat → Nat → Bool) (gap limit : Nat)
    (large : limit ≤ gap) (empty : ∀ j t, hit j gap t = false)
    (j b : Nat) (listed : b ≤ limit) : ¬ rowTail hit j b := by
  intro tail
  obtain ⟨t, ht⟩ := tail gap (Nat.le_trans listed large)
  simp [empty j t] at ht

/-- Reuse a verified tag up to its index, then consult an independent selector. -/
def prefixOnSelector (k : Nat) (background : Nat → Nat) (q : Nat) : Nat :=
  if q ≤ k then k else background q

theorem prefixOnSelector_valid (success : Nat → Prop) (k : Nat) (valid : success k)
    (background : Nat → Nat) (legal : ∀ q, q ≤ background q ∧ success (background q))
    (q : Nat) : q ≤ prefixOnSelector k background q ∧ success (prefixOnSelector k background q) := by
  unfold prefixOnSelector
  split
  · exact ⟨by assumption, valid⟩
  · exact legal q

/-- In the reference-row construction, accepting a provisional list either identifies
    every gap exactly or is justified by a later observable drop in the budget. -/
theorem gapsExactOrBudgetDrops (budget : Nat → Nat) (b : Nat)
    (gaps unseen : List Nat) (retained : gaps.Sublist unseen)
    (stopped : unseen.length ≤ budget b)
    (eventual : ∃ s, budget (b + s) ≤ gaps.length) :
    gaps = unseen ∨ ∃ t, b < t ∧ budget t < budget (t - 1) := by
  by_cases drops : ∃ t, b < t ∧ budget t < budget (t - 1)
  · exact Or.inr drops
  · left
    have persistent (s : Nat) : budget b ≤ budget (b + s) := by
      induction s with
      | zero => simp
      | succ s ih =>
        have step : budget (b + s) ≤ budget (b + s + 1) := by
          apply Nat.le_of_not_gt
          intro lower
          exact drops ⟨b + s + 1, by omega, by simpa using lower⟩
        exact Nat.le_trans ih step
    obtain ⟨s, small⟩ := eventual
    exact retained.eq_of_length_le (Nat.le_trans stopped (Nat.le_trans (persistent s) small))

/-- A revised finite-choice guess may restore one unit when a stream first produces zero. -/
theorem exceptionCutoffReset (before after oldAllowance newAllowance : Nat)
    (revised : after < before) (bit : newAllowance ≤ 1) :
    after + newAllowance ≤ before + oldAllowance := by omega

/-- Once a tentative cutoff is valid, its predecessor detects exactly whether it is minimal. -/
theorem leastTail_iff_predecessor (hit : Nat → Nat → Nat → Bool) (j c : Nat)
    (tail : rowTail hit j c) :
    (∀ b, rowTail hit j b → c ≤ b) ↔
      (c = 0 ∨ ¬ ∃ t, hit j (c - 1) t = true) := by
  cases c with
  | zero => simp
  | succ c =>
    simp only [Nat.succ_ne_zero, false_or, Nat.add_one_sub_one]
    constructor
    · intro least positive
      have smaller : rowTail hit j c := by
        intro i hi
        by_cases eq : i = c
        · simpa [eq] using positive
        · exact tail i (by omega)
      have := least c smaller
      omega
    · intro empty b hb
      apply Nat.le_of_not_gt
      intro small
      exact empty (hb c (by omega))

/-- Number of changes seen after the initial guess, through the indicated stage. -/
def guessChanges (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => guessChanges g s + (if g (s + 1) = g s then 0 else 1)

theorem nextChangeWithinBudget (g : Nat → Nat) (s distance budget : Nat)
    (room : guessChanges g s < budget)
    (steady : ∀ i, s ≤ i → i < s + distance → g (i + 1) = g i)
    (changed : g (s + distance + 1) ≠ g (s + distance)) :
    guessChanges g (s + distance + 1) ≤ budget := by
  have count (d : Nat) (hd : d ≤ distance) :
      guessChanges g (s + d) = guessChanges g s := by
    induction d with
    | zero => simp
    | succ d ih =>
      have same := steady (s + d) (by omega) (by omega)
      change guessChanges g (s + d) + (if g (s + d + 1) = g (s + d) then 0 else 1)
        = guessChanges g s
      rw [if_pos same, Nat.add_zero]
      exact ih (by omega)
  have unchanged := count distance (Nat.le_refl _)
  simp only [guessChanges, if_neg changed]
  omega

/-- Each actual gap bounds the smaller candidate if its own row supplied its exact cutoff. -/
theorem pooledCandidateBound (left right : Nat) (leftGap rightGap : Option Nat)
    (exactLeft : ∀ g, leftGap = some g → left = g + 1)
    (exactRight : ∀ g, rightGap = some g → right = g + 1) :
    (∀ g, leftGap = some g → min left right ≤ g + 1) ∧
    (∀ g, rightGap = some g → min left right ≤ g + 1) := by
  constructor
  · intro g hg
    exact (exactLeft g hg) ▸ Nat.min_le_left left right
  · intro g hg
    exact (exactRight g hg) ▸ Nat.min_le_right left right

/-- A cofinal selector reaches arbitrarily long records when short legal codes are bounded. -/
theorem cofinalRecordLengths (pick length : Nat → Nat) (legal : Nat → Prop)
    (cofinal : ∀ d, d ≤ pick d) (sound : ∀ d, legal (pick d))
    (bounded : ∀ e, ∃ B, ∀ n, legal n → length n ≤ e → n ≤ B) :
    ∀ e, ∃ d, e < length (pick d) := by
  intro e
  obtain ⟨B, bound⟩ := bounded e
  refine ⟨B + 1, ?_⟩
  have large := cofinal (B + 1)
  have small := bound (pick (B + 1)) (sound (B + 1))
  omega

/-- Recording all guesses through a stabilization stage captures every value ever guessed. -/
theorem stableGuessRange {α : Type} (guess : Nat → α) (s : Nat)
    (stable : ∀ t, s ≤ t → guess t = guess s) (a : α) :
    (∃ t, guess t = a) ↔ ∃ t, t ≤ s ∧ guess t = a := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases h : t ≤ s
    · exact ⟨t, h, ht⟩
    · exact ⟨s, Nat.le_refl _, (stable t (by omega)).symm.trans ht⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

/-- One legal step beyond each marked history makes later marked depths unbounded. -/
theorem markedDepthsUnbounded {α : Type} (depth : α → Nat) (advance : α → α)
    (grows : ∀ a, depth a < depth (advance a)) (start : α) :
    ∀ n, ∃ a, depth start + n ≤ depth a := by
  intro n
  induction n with
  | zero => exact ⟨start, by omega⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    have hg := grows a
    exact ⟨advance a, by omega⟩

/-- If a label needs a row outside the common stem, disjoint pools cannot both emit it. -/
theorem disjointPoolsSeparate (essential stem left right : Nat → Prop)
    (needed : ∃ n, essential n ∧ ¬ stem n)
    (fromLeft : ∀ n, essential n → stem n ∨ left n)
    (fromRight : ∀ n, essential n → stem n ∨ right n)
    (disjoint : ∀ n, left n → ¬ right n) : False := by
  obtain ⟨n, hn, outside⟩ := needed
  exact disjoint n ((fromLeft n hn).resolve_left outside)
    ((fromRight n hn).resolve_left outside)

/-- On the chosen cylinder the omitted colour fails, and eventual constancy rules out the rest. -/
theorem emptyThinnedGroup {α : Type} (kept recurrent : α → Prop) (i : α)
    (omitted : ¬ kept i) (sound : ∀ j, kept j → recurrent j)
    (only : ∀ j, recurrent j → j = i) : ∀ j, ¬ kept j := by
  intro j hj
  have eq := only j (sound j hj)
  exact omitted (eq ▸ hj)

/-- With a known successful colour missed by the head, the winner distinguishes
    a singleton success set from the set of all colours. -/
theorem winnerDetectsAll {α : Type} (head missed winner : α) (flag : Prop)
    (active : α → Prop) (miss : head ≠ missed)
    (rule : ∀ i, active i ↔ i = missed ∨ flag)
    (valid : active winner) (first : active head → winner = head) :
    winner ≠ missed ↔ flag := by
  constructor
  · intro different
    exact ((rule winner).mp valid).resolve_left different
  · intro on
    have eq := first ((rule head).mpr (Or.inr on))
    exact eq ▸ miss

/-- All first positions in the current family, with harmless repetitions. -/
def priorityHeads (orders : List (List Nat)) : List Nat :=
  orders.filterMap List.head?

def remainingPriorities (orders : List (List Nat)) : Nat → List (List Nat)
  | 0 => orders
  | t + 1 =>
    let current := remainingPriorities orders t
    let heads := priorityHeads current
    current.map fun row => row.filter fun c => !(heads.contains c)

/-- Follow one order through the same simultaneous deletions as the whole family. -/
def remainingOrder (orders : List (List Nat)) (row : List Nat) : Nat → List Nat
  | 0 => row
  | t + 1 =>
    let heads := priorityHeads (remainingPriorities orders t)
    (remainingOrder orders row t).filter fun c => !(heads.contains c)

theorem remainingOrder_mem (orders : List (List Nat)) (row : List Nat)
    (member : row ∈ orders) (t : Nat) :
    remainingOrder orders row t ∈ remainingPriorities orders t := by
  induction t with
  | zero => exact member
  | succ t ih => exact List.mem_map.mpr ⟨_, ih, rfl⟩

theorem suffixWinnerInLayer (orders : List (List Nat)) (row : List Nat)
    (member : row ∈ orders) (t c : Nat)
    (winner : (remainingOrder orders row t).head? = some c) :
    c ∈ priorityHeads (remainingPriorities orders t) := by
  exact List.mem_filterMap.mpr ⟨_, remainingOrder_mem orders row member t, winner⟩

/-- Start from an admitted cutoff. For each trial c a source witness supplies
    a backup row and cutoff at demand max n c. -/
def intervalChoice (hit : Nat → Nat → Nat → Bool) (backup : Nat → Nat × Nat)
    (n : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 =>
    let pair := backup (max n (c + 1))
    if (List.range (max pair.1 pair.2 + 1)).any (hit n c) then
      intervalChoice hit backup n c
    else c + 1

theorem intervalChoice_withinBudget (hit : Nat → Nat → Nat → Bool)
    (backup : Nat → Nat × Nat) (n limit : Nat)
    (valid : ∀ d, d ≤ (backup d).1 ∧ rowTail hit (backup d).1 (backup d).2)
    (r : Nat) (admitted : r ≤ limit) (tail : rowTail hit n r) :
    let c := intervalChoice hit backup n r
    c ≤ limit ∧ rowTail hit n c ∧
      (0 < c → ∀ t, hit n (c - 1) t = true →
        ∃ j, max n c ≤ j ∧ j ≤ t ∧ rowTail hit j t) := by
  induction r with
  | zero => exact ⟨admitted, tail, by simp [intervalChoice]⟩
  | succ r ih =>
    simp only [intervalChoice]
    split
    · rename_i early
      obtain ⟨t, _, ht⟩ := List.any_eq_true.mp early
      apply ih (by omega)
      intro i hi
      by_cases eq : i = r
      · exact eq ▸ ⟨t, ht⟩
      · exact tail i (by omega)
    · rename_i late
      refine ⟨admitted, tail, ?_⟩
      intro _ t ht
      let pair := backup (max n (r + 1))
      have after : max pair.1 pair.2 < t := by
        apply Nat.lt_of_not_ge
        intro small
        apply late
        exact List.any_eq_true.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le small), ht⟩
      obtain ⟨large, certified⟩ := valid (max n (r + 1))
      exact ⟨pair.1, large, by omega, fun i hi => certified i (by
        change pair.2 ≤ i
        omega)⟩

/-- A masked proxy has a valid tail exactly when all challenges pass and the
    exceptional holes lie strictly below the proposed cutoff. -/
theorem proxyTail_iff (r : Nat → Nat → Bool) (hole : Nat → Prop) (b : Nat) :
    (∀ i, b ≤ i → (∃ t, prefixHit r i t = true) ∧ ¬ hole i) ↔
    (∀ u, ∃ v, r u v = true) ∧ (∀ i, hole i → i < b) := by
  constructor
  · intro tail
    constructor
    · exact (prefixRowTail_iff r b).mp (fun i hi => (tail i hi).1)
    · intro i missing
      by_cases before : i < b
      · exact before
      · exact False.elim ((tail i (by omega)).2 missing)
  · rintro ⟨answers, below⟩ i hi
    exact ⟨finiteResponseBound r answers i, fun missing => by
      have := below i missing
      omega⟩

/-- A bound above the listed holes and the residual holes covers the original row. -/
theorem restoreResidualCutoff (hole listed : Nat → Prop) (listedBound residualBound : Nat)
    (listBound : ∀ i, listed i → i < listedBound)
    (restBound : ∀ i, hole i → ¬ listed i → i < residualBound) :
    ∀ i, hole i → i < max listedBound residualBound := by
  intro i hi
  by_cases known : listed i
  · exact Nat.lt_of_lt_of_le (listBound i known) (Nat.le_max_left _ _)
  · exact Nat.lt_of_lt_of_le (restBound i hi known) (Nat.le_max_right _ _)

/-- An all-or-nothing block of length 2 * error + 1 can be decoded from its overlap. -/
theorem decodeApproximateGapBlock (emptyBlock : Prop) (error overlap : Nat)
    (fewOmissions : emptyBlock → 2 * error + 1 - overlap ≤ error)
    (fewAdditions : ¬ emptyBlock → overlap ≤ error) :
    emptyBlock ↔ error < overlap := by
  constructor
  · intro yes
    have bound := fewOmissions yes
    omega
  · intro large
    by_cases yes : emptyBlock
    · exact yes
    · have bound := fewAdditions yes
      omega

/-- Any one surviving trace certifies the maximum cutoff of a finite family. -/
theorem survivingTraceCertifiesMax (hit : Nat → Nat → Nat → Bool) (k b : Nat)
    (recordBounds : List Nat) (record : b ∈ recordBounds) (valid : rowTail hit k b) :
    rowTail hit k (recordBounds.foldr max 0) := by
  have upper : b ≤ recordBounds.foldr max 0 := by
    induction recordBounds with
    | nil => simp at record
    | cons head tail ih =>
      rcases List.mem_cons.mp record with eq | later
      · subst head
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)
  intro i hi
  exact valid i (Nat.le_trans upper hi)

/-- A marker monitored by finitely many eventually constant progress counters
    has a stage after which none of them changes. -/
theorem finiteMarkerStabilization (progress : Nat → Nat → Nat) (k : Nat)
    (stable : ∀ a < k, ∃ s, ∀ t, s ≤ t → progress a t = progress a s) :
    ∃ s, ∀ a < k, ∀ t, s ≤ t → progress a t = progress a s := by
  induction k with
  | zero => exact ⟨0, by omega⟩
  | succ k ih =>
    obtain ⟨s, all⟩ := ih (fun a ha => stable a (by omega))
    obtain ⟨u, last⟩ := stable k (by omega)
    refine ⟨max s u, ?_⟩
    intro a ha t ht
    by_cases eq : a = k
    · subst a
      exact (last t (by omega)).trans (last (max s u) (by omega)).symm
    · exact (all a (by omega) t (by omega)).trans
        (all a (by omega) (max s u) (by omega)).symm

/-- The diagonal complement on an unbounded set violates false-input
    boundedness or the requirement that a true input hit one good row. -/
theorem diagonalRowContradiction (indices good named : Nat → Prop)
    (unbounded : ∀ d, ∃ n, d ≤ n ∧ indices n)
    (diagonal : ∀ n, good n ↔ indices n ∧ ¬ named n)
    (finiteOnFalse : (∃ d, ∀ n, d ≤ n → ¬ good n) →
      ∃ d, ∀ n, d ≤ n → ¬ named n)
    (hit : (∀ d, ∃ n, d ≤ n ∧ good n) → ∃ n, good n ∧ named n) : False := by
  classical
  by_cases cofinal : ∀ d, ∃ n, d ≤ n ∧ good n
  · obtain ⟨n, hn, yes⟩ := hit cofinal
    exact ((diagonal n).mp hn).2 yes
  · have bounded : ∃ d, ∀ n, d ≤ n → ¬ good n := by
      apply Classical.byContradiction
      intro noBound
      apply cofinal
      intro d
      apply Classical.byContradiction
      intro none
      exact noBound ⟨d, fun n hn hg => none ⟨n, hn, hg⟩⟩
    obtain ⟨d, noGood⟩ := bounded
    obtain ⟨b, noName⟩ := finiteOnFalse ⟨d, noGood⟩
    obtain ⟨n, hn, member⟩ := unbounded (max d b)
    exact noGood n (by omega) ((diagonal n).mpr ⟨member, noName n (by omega)⟩)

/-- Advice may specify a smaller cutoff if every newly included subrow has a hit. -/
def restorePairAdvice (left right cutoff demand row guess : Nat) (checked : Bool) :
    Nat × Nat :=
  if (row = left ∨ row = right) ∧ demand ≤ row ∧ checked = true then
    (row, guess)
  else (max left right, cutoff)

theorem restorePairAdvice_valid (hit : Nat → Nat → Nat → Bool)
    (left right cutoff demand row guess : Nat) (checked : Bool)
    (both : ∀ m, m = left ∨ m = right → rowTail hit m cutoff)
    (large : demand ≤ max left right)
    (evidence : checked = true → ∀ i, guess ≤ i → i < cutoff →
      ∃ t, hit row i t = true) :
    let answer := restorePairAdvice left right cutoff demand row guess checked
    demand ≤ answer.1 ∧ rowTail hit answer.1 answer.2 := by
  unfold restorePairAdvice
  split
  · rename_i accepted
    refine ⟨accepted.2.1, ?_⟩
    intro i hi
    by_cases prior : i < cutoff
    · exact evidence accepted.2.2 i hi prior
    · exact both row accepted.1 i (by omega)
  · exact ⟨large, both _ (by omega)⟩

theorem restorePairAdvice_exact (left right cutoff demand row guess : Nat)
    (endpoint : row = left ∨ row = right) (large : demand ≤ row) :
    restorePairAdvice left right cutoff demand row guess true = (row, guess) := by
  simp [restorePairAdvice, endpoint, large]

/-- A positive finite certificate disjoint from the erased labels is still usable. -/
theorem recoverAfterErasure
    (generated erased valid : Nat → Prop) (cert : Nat → List Nat → Prop)
    (sound : ∀ a ds, cert a ds → (∀ k ∈ ds, generated k) → valid a)
    (survives : ∀ a, valid a → ∃ ds, cert a ds ∧
      ∀ k ∈ ds, generated k ∧ ¬ erased k) (a : Nat) :
    (∃ ds, cert a ds ∧ ∀ k ∈ ds, generated k ∧ ¬ erased k) ↔ valid a := by
  constructor
  · rintro ⟨ds, record, kept⟩
    exact sound a ds record (fun k hk => (kept k hk).1)
  · exact survives a

/-- Projecting surviving copies loses exactly the labels whose whole fiber was erased. -/
theorem projectSurvivingCopies (owner : Nat → Nat) (label erased : Nat → Prop)
    (k : Nat) :
    (∃ j, owner j = k ∧ label (owner j) ∧ ¬ erased j) ↔
      label k ∧ ¬ (∀ j, owner j = k → erased j) := by
  classical
  constructor
  · rintro ⟨j, h, live, kept⟩
    exact ⟨h ▸ live, fun all => kept (all j h)⟩
  · rintro ⟨live, survives⟩
    apply Classical.byContradiction
    intro absent
    apply survives
    intro j h
    apply Classical.byContradiction
    intro kept
    exact absent ⟨j, h, h.symm ▸ live, kept⟩

/-- If every possible label has its owner in a swallowed block, no label survives. -/
theorem swallowedSupport (owner : Nat → Nat) (selected emitted exceptional erased : Nat → Prop)
    (support : ∀ k, emitted k → exceptional k ∨ selected (owner k))
    (clear : ∀ k, exceptional k → erased k)
    (whole : ∀ k, selected (owner k) → erased k) :
    ∀ k, ¬ (emitted k ∧ ¬ erased k) := by
  rintro k ⟨live, kept⟩
  exact kept ((support k live).elim (clear k) (whole k))

/-- On a finite residual alphabet, fix the finite generation records of all
    surviving tags. Dropping a row outside these records gives the same input
    to the decoder, although exact decoding must distinguish the two supports. -/
theorem finiteResidualPreventsExactDecoding
    (full without : Nat → Prop) (erased : Nat → Prop) (tags : List Nat)
    (decode : (Nat → Prop) → Prop)
    (subset : ∀ k, without k → full k)
    (cover : ∀ k, full k → ¬ erased k → k ∈ tags)
    (replay : ∀ k ∈ tags, full k → ¬ erased k → without k)
    (present : decode (fun k => full k ∧ ¬ erased k))
    (absent : ¬ decode (fun k => without k ∧ ¬ erased k)) : False := by
  have same : (fun k => full k ∧ ¬ erased k) = (fun k => without k ∧ ¬ erased k) := by
    funext k
    apply propext
    constructor
    · rintro ⟨h, kept⟩
      exact ⟨replay k (cover k h kept) h kept, kept⟩
    · rintro ⟨h, kept⟩
      exact ⟨subset k h, kept⟩
  exact absent (same ▸ present)

/-- A row accepts its least cutoff and every valid cutoff inside its budget. -/
def budgetCutoff (least budget answer : Nat) : Prop :=
  least ≤ answer ∧ (answer = least ∨ answer ≤ budget)

/-- Transfer a target cutoff across a padded row. A late change of the target
    budget guarantees that the supplied source bound is covered. -/
theorem transferBudgetCutoff (least bound sourceBudget targetBudget stage t : Nat)
    (valid : least ≤ bound)
    (change : stage < targetBudget → bound ≤ sourceBudget)
    (reply : budgetCutoff (stage + 1 + least) targetBudget t) :
    budgetCutoff least sourceBudget (min bound (t - (stage + 1))) := by
  rcases reply with ⟨above, exactReply | inside⟩
  · constructor
    · omega
    · left
      omega
  · constructor
    · omega
    · right
      have h := change (by omega)
      omega

def packCutoffs : List (Nat × Nat) → Nat
  | [] => 0
  | (bound, digit) :: rest => digit + (bound + 1) * packCutoffs rest

def unpackCutoffs : List Nat → Nat → List Nat
  | [], _ => []
  | bound :: rest, code =>
    code % (bound + 1) :: unpackCutoffs rest (code / (bound + 1))

/-- A single exact padded-row answer recovers all the finite cutoff digits,
    including forced zero digits whose base is one. -/
theorem unpackPackedCutoffs (fields : List (Nat × Nat))
    (valid : ∀ f ∈ fields, f.2 ≤ f.1) :
    unpackCutoffs (fields.map Prod.fst) (packCutoffs fields) = fields.map Prod.snd := by
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨b, c⟩ := f
    have small : c < b + 1 := Nat.lt_succ_of_le (valid (b, c) (by simp))
    have tail := ih (fun f hf => valid f (List.mem_cons_of_mem _ hf))
    simp only [List.map_cons, packCutoffs, unpackCutoffs, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt small, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ b),
      Nat.div_eq_of_lt small, Nat.zero_add, tail]

/-- A failed challenge bounds both indices of a label whose horizon is their maximum. -/
theorem failedChallengeBoundsLabel (pass : Nat → Prop) (n hole failure : Nat)
    (failed : ¬ pass failure) (checks : ∀ i, i < max n hole → pass i) :
    n ≤ failure ∧ hole ≤ failure := by
  have bound : max n hole ≤ failure := by
    apply Nat.le_of_not_gt
    intro before
    exact failed (checks failure before)
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) bound,
    Nat.le_trans (Nat.le_max_right _ _) bound⟩

/-- Earliest verification prevents an unbounded time field from duplicating a label. -/
theorem firstVerificationUnique (verified : Nat → Prop) (s t : Nat)
    (hs : verified s) (ht : verified t)
    (firstS : ∀ u, u < s → ¬ verified u)
    (firstT : ∀ u, u < t → ¬ verified u) : s = t := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun lt => firstS t lt ht)
  · exact Nat.le_of_not_gt (fun lt => firstT s lt hs)

/-- The k-th label requires cutoff k in rows 0 through k. -/
def prefixTailLabel (hit : Nat → Nat → Nat → Bool) (k : Nat) : Prop :=
  ∀ a, a ≤ k → rowTail hit a k

theorem prefixTailLabelDecodes (hit : Nat → Nat → Nat → Bool) (k : Nat)
    (label : prefixTailLabel hit k) : rowTail hit k k :=
  label k (Nat.le_refl k)

theorem failedRowBoundsPrefixTailLabels (hit : Nat → Nat → Nat → Bool) (a k : Nat)
    (failed : ∀ b, ¬ rowTail hit a b) (label : prefixTailLabel hit k) : k < a :=
  Nat.lt_of_not_ge (fun le => failed k (label a le))

theorem prefixTailLabelsOfCommonCutoff (hit : Nat → Nat → Nat → Bool) (c k : Nat)
    (common : ∀ a b, rowTail hit a b ↔ c ≤ b) : prefixTailLabel hit k ↔ c ≤ k :=
  ⟨fun label => (common k k).mp (prefixTailLabelDecodes hit k label),
    fun enough a _ => (common a k).mpr enough⟩

/-- Copy the observed initial rectangle in a common row, putting the sole hole
    at a fresh subrow and supplying hits after the observed time horizon. -/
def putCommonHole (hit : Nat → Nat → Nat → Bool) (hole last : Nat)
    (_row i t : Nat) : Bool :=
  if i = hole then false else if t ≤ last then hit 0 i t else true

theorem commonHolePreservesObservations (hit : Nat → Nat → Nat → Bool)
    (sameRows : ∀ a i t, hit a i t = hit 0 i t) (hole last a i t : Nat)
    (fresh : i < hole) (observed : t ≤ last) :
    putCommonHole hit hole last a i t = hit a i t := by
  simpa [putCommonHole, Nat.ne_of_lt fresh, observed] using (sameRows a i t).symm

theorem commonHoleCutoffs (hit : Nat → Nat → Nat → Bool) (hole last a b : Nat) :
    rowTail (putCommonHole hit hole last) a b ↔ hole < b := by
  constructor
  · intro tail
    apply Nat.lt_of_not_ge
    intro before
    obtain ⟨t, seen⟩ := tail hole before
    simp [putCommonHole] at seen
  · intro fresh i above
    have different : i ≠ hole := by omega
    exact ⟨last + 1, by simp [putCommonHole, different]⟩

/-- For pairwise disjoint sets of values read by finite computations, a shorter
    list of spurious labels leaves at least one computation untouched. -/
theorem existsTraceWithoutSpuriousLabels (traces : List (List Nat)) (bad : List Nat)
    (disjoint : traces.Pairwise (fun a b => ∀ k ∈ a, k ∉ b))
    (more : bad.length < traces.length) :
    ∃ trace ∈ traces, ∀ k ∈ trace, k ∉ bad := by
  induction traces generalizing bad with
  | nil => simp at more
  | cons first rest ih =>
    by_cases dirty : ∃ k ∈ first, k ∈ bad
    · obtain ⟨k, inFirst, inBad⟩ := dirty
      obtain ⟨apart, restApart⟩ := List.pairwise_cons.mp disjoint
      have positive : 0 < bad.length := List.length_pos_of_mem inBad
      have shorter : (bad.erase k).length < rest.length := by
        rw [List.length_erase_of_mem inBad]
        simp only [List.length_cons] at more
        omega
      obtain ⟨trace, member, clean⟩ := ih (bad.erase k) restApart shorter
      refine ⟨trace, List.mem_cons_of_mem _ member, ?_⟩
      intro j inTrace inOriginal
      have diff : j ≠ k := fun same => apart trace member k inFirst (same ▸ inTrace)
      exact clean j inTrace ((List.mem_erase_of_ne diff).mpr inOriginal)
    · exact ⟨first, List.mem_cons_self, fun k hk hb => dirty ⟨k, hk, hb⟩⟩

end QP4
namespace QP4

/- T101. Keep one distinguished row intact. On other rows late hits
   satisfy even the unverified cutoff answers in a syntactic trace. -/
def repairOffRow (x : Nat → Nat → Nat → Bool) (n last a i t : Nat) : Bool :=
  if a = n ∨ t ≤ last then x a i t else true

theorem repairOffRow_fixed (x : Nat → Nat → Nat → Bool) (n last a i t : Nat)
    (seen : t ≤ last) : repairOffRow x n last a i t = x a i t := by
  simp [repairOffRow, seen]

theorem repairOffRow_tail (x : Nat → Nat → Nat → Bool) (n last a b : Nat) :
    rowTail (repairOffRow x n last) a b ↔ (a = n → rowTail x a b) := by
  by_cases eq : a = n
  · simp [rowTail, repairOffRow, eq]
  · constructor
    · exact fun _ h => False.elim (eq h)
    · intro _ i _
      exact ⟨last + 1, by simp [repairOffRow, eq]⟩

/-- A disjoint family of forward records isolates the one label that
    cannot be replaced by an arbitrary syntactic record avoiding n. -/
theorem isolateReadLabel (labels : List Nat) (uses : Nat → Nat → Prop) (n : Nat)
    (apart : ∀ k ∈ labels, ∀ j ∈ labels, uses k n → uses j n → k = j)
    (needed : ∃ k ∈ labels, uses k n) :
    ∃ k ∈ labels, uses k n ∧ ∀ j ∈ labels, j ≠ k → ¬ uses j n := by
  obtain ⟨k, hk, hn⟩ := needed
  exact ⟨k, hk, hn, fun j hj diff used => diff (apart j hj k hk used hn)⟩

/-- A finite obstruction to pairwise disjoint supports gives a finite
    hitting set when the chosen family is maximal among nonempty supports. -/
theorem unionHitsRemaining (chosen : List Nat) (rows : Nat → List Nat)
    (bad : Nat → Prop)
    (maximal : ∀ k, bad k → k ∉ chosen →
      ¬ (∀ j ∈ chosen, ∀ n ∈ rows k, n ∉ rows j)) :
    ∀ k, bad k → k ∉ chosen → ∃ n ∈ rows k, n ∈ chosen.flatMap rows := by
  intro k hk fresh
  apply Classical.byContradiction
  intro miss
  exact maximal k hk fresh (fun j hj n hn shared =>
    miss ⟨n, hn, List.mem_flatMap.mpr ⟨j, hj, shared⟩⟩)

/-- T102. The freshly selected petal distinguishes rows with a shared core. -/
theorem distinctPetalRows (core : List Nat) (a b : Nat)
    (fresh : a ∉ core) (different : a ≠ b) :
    ¬ (∀ n, n ∈ a :: core ↔ n ∈ b :: core) := by
  intro same
  have mem := (same a).mp List.mem_cons_self
  simp [different, fresh] at mem

/-- Interpret a packed row by simultaneous finite-search deadlines. -/
def packedRow (x : Nat → Nat → Nat → Bool) (rows : List Nat) (i t : Nat) : Prop :=
  ∀ a ∈ rows, ∃ s ≤ t, x a i s = true

theorem packedRow_hits (x : Nat → Nat → Nat → Bool) (rows : List Nat) (i : Nat) :
    (∃ t, packedRow x rows i t) ↔ ∀ a ∈ rows, ∃ s, x a i s = true := by
  constructor
  · rintro ⟨t, hit⟩ a ha
    obtain ⟨s, _, found⟩ := hit a ha
    exact ⟨s, found⟩
  · induction rows with
    | nil => exact fun _ => ⟨0, by simp [packedRow]⟩
    | cons a tail ih =>
      intro allHit
      obtain ⟨s, hs⟩ := allHit a List.mem_cons_self
      obtain ⟨t, rest⟩ := ih (fun j hj => allHit j (List.mem_cons_of_mem a hj))
      refine ⟨max s t, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with same | member
      · subst j
        exact ⟨s, Nat.le_max_left _ _, hs⟩
      · obtain ⟨v, bound, hv⟩ := rest j member
        exact ⟨v, Nat.le_trans bound (Nat.le_max_right _ _), hv⟩

theorem packedRow_tail (x : Nat → Nat → Nat → Bool) (rows : List Nat) (b : Nat) :
    (∀ i, b ≤ i → ∃ t, packedRow x rows i t) ↔ ∀ a ∈ rows, rowTail x a b := by
  constructor
  · exact fun tail a ha i hi => (packedRow_hits x rows i).mp (tail i hi) a ha
  · exact fun tail i hi => (packedRow_hits x rows i).mpr (fun a ha => tail a ha i hi)

theorem restoreTaggedCutoff (x : Nat → Nat → Nat → Bool) (n b c : Nat)
    (tail : rowTail x n c) :
    rowTail x n b ↔ ∀ i, b ≤ i → i < c → ∃ t, x n i t = true := by
  constructor
  · exact fun valid i hi _ => valid i hi
  · intro checked i hi
    by_cases small : i < c
    · exact checked i hi small
    · exact tail i (Nat.le_of_not_lt small)

end QP4

namespace QP4

/-- The containment test needs only one initial support and a finite
    collection of positive witnesses (membership or an avoiding record). -/
theorem mandatoryContainment (record : List Nat → Prop) (start : List Nat)
    (first : record start) (budget : Nat → Prop) :
    (∀ n, (∀ s, record s → n ∈ s) → budget n) ↔
      ∀ n ∈ start, budget n ∨ ∃ s, record s ∧ n ∉ s := by
  constructor
  · intro included n _
    by_cases avoid : ∃ s, record s ∧ n ∉ s
    · exact Or.inr avoid
    · exact Or.inl (included n (fun s hs => Classical.byContradiction
        (fun absent => avoid ⟨s, hs, absent⟩)))
  · intro test n mandatory
    rcases test n (mandatory start first) with good | ⟨s, hs, absent⟩
    · exact good
    · exact False.elim (absent (mandatory s hs))

/-- T103: adding the first supports for small labels to a row budget
    forces both the label and some mandatory row above that budget. -/
theorem simultaneousEscape (k bound : Nat) (mandatory certified budget : Nat → Prop)
    (escape : ¬ (∀ n, mandatory n → budget n))
    (low : ∀ n, n ≤ bound → budget n)
    (small : k ≤ bound → ∀ n, mandatory n → budget n)
    (cap : ∀ n, certified n → n ≤ bound) :
    bound < k ∧ ∃ n, mandatory n ∧ ¬ certified n ∧ bound < n := by
  refine ⟨Nat.lt_of_not_ge (fun h => escape (small h)), ?_⟩
  apply Classical.byContradiction
  intro none
  apply escape
  intro n hn
  by_cases within : n ≤ bound
  · exact low n within
  · exact False.elim (none ⟨n, hn, fun h => within (cap n h), Nat.lt_of_not_ge within⟩)

end QP4
