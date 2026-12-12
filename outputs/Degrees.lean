import FiniteCover

/-!
Exact counts for relations obeying the positive rules and the listed
nonreductions. The parameters are explicit: the negative premises are
NOT conclusions about the absence of paths in a finite search.
-/

namespace QP4.Classification
open FiniteCover

abbrev Relation := Mode → Pattern → Pattern → Prop

def Same (R : Relation) (m : Mode) (p q : Pattern) : Prop :=
  R m p q ∧ R m q p

abbrev AtFour (s : Side) := {p : Pattern // level p = 4 ∧ side p = some s}

def degreeSetoid {R : Relation} (rules : RuleModel R) (m : Mode) (s : Side) :
    Setoid (AtFour s) where
  r p q := Same R m p.val q.val
  iseqv := {
    refl := fun _ => ⟨rules.refl _ _, rules.refl _ _⟩
    symm := fun h => ⟨h.2,h.1⟩
    trans := fun h k => ⟨rules.trans h.1 k.1, rules.trans k.2 h.2⟩
  }

abbrev Degrees {R : Relation} (rules : RuleModel R) (m : Mode) (s : Side) :=
  Quotient (degreeSetoid rules m s)

/-- An actual bijection with Fin n, without any finiteness package. -/
def HasExactly (X : Type) (n : Nat) : Prop :=
  ∃ f : Fin n → X, (∀ i j, f i = f j → i = j) ∧ ∀ x, ∃ i, f i = x

def InSide (s : Side) (l : List Pattern) : Prop :=
  ∀ p ∈ l, level p = 4 ∧ side p = some s

theorem ofRepresentatives {R : Relation} (rules : RuleModel R)
    {m : Mode} {s : Side} (l : List Pattern)
    (ok : InSide s l)
    (cover : ∀ p, level p = 4 → side p = some s →
      ∃ q ∈ l, Derives m p q ∧ Derives m q p)
    (apart : List.Pairwise (fun p q => ¬ Same R m p q) l) :
    HasExactly (Degrees rules m s) l.length := by
  let pick : Fin l.length → AtFour s := fun i => ⟨l.get i, ok _ (l.get_mem i)⟩
  let f := fun i => Quotient.mk (degreeSetoid rules m s) (pick i)
  have lt : ∀ i j : Fin l.length, i.val < j.val → f i ≠ f j := by
    intro i j hij h
    have he : Same R m (l.get i) (l.get j) :=
      Quotient.exact (s := degreeSetoid rules m s) (a := pick i) (b := pick j) h
    exact List.pairwise_iff_getElem.mp apart _ _ i.isLt j.isLt hij he
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    have hn := mt (lt i j) (fun k => k h)
    have hm := mt (lt j i) (fun k => k h.symm)
    omega
  · intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨q,hq,hf,hb⟩ := cover p.val p.property.1 p.property.2
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
      exact ⟨i, Quotient.sound (s := degreeSetoid rules m s) (a := pick i) (b := p)
        ⟨hb.sound rules, hf.sound rules⟩⟩

/-- An obstruction to a reduction is transported along two positive paths. -/
theorem block {R : Relation} (rules : RuleModel R) {a b p q : Pattern}
    (h : ¬ R .many a b) (left : Derives .many a p) (right : Derives .many q b) :
    ¬ R .many p q :=
  fun e => h (rules.trans (left.sound rules) (rules.trans e (right.sound rules)))

theorem headCases {α : Type} {x : α} {xs : List α} {P : α → Prop}
    (h : P x) (t : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hh
  · exact h
  · exact t y hh

theorem emptyCases {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y :=
  fun _ h => nomatch h

end QP4.Classification
