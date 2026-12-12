import RuleAlgebra

/-!
An executable equivalence test. This is a test for mutual derivability,
not for the existence of an arbitrary one-way semantic reduction.
-/
namespace QP4.Algebra
open Classification FiniteCover

theorem modelBarriers : Separations Compare := by
  constructor <;> decide

def equivalent (m : Mode) (p q : Pattern) : Bool :=
  decide (Compare m p q ∧ Compare m q p)

theorem same_symm {R : Relation} {m p q} (h : Same R m p q) :
    Same R m q p := ⟨h.2,h.1⟩

theorem unique {R : Relation} {m : Mode} {l : List Pattern}
    (pairwise : List.Pairwise (fun p q => ¬ Same R m p q) l)
    {p q : Pattern} (hp : p ∈ l) (hq : q ∈ l) (h : Same R m p q) : p = q := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hq
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact (List.pairwise_iff_getElem.mp pairwise i j hi hj lt h).elim
  · subst j; rfl
  · exact (List.pairwise_iff_getElem.mp pairwise j i hj hi gt (same_symm h)).elim

theorem viaReps {R : Relation} (rules : RuleModel R)
    {m : Mode} {l : List Pattern}
    (pairwise : List.Pairwise (fun p q => ¬ Same R m p q) l)
    {p q a b : Pattern} (ha : a ∈ l) (hb : b ∈ l)
    (pa : Derives m p a) (ap : Derives m a p)
    (qb : Derives m q b) (bq : Derives m b q) :
    Same R m p q ↔ a = b := by
  constructor
  · intro h
    apply unique pairwise ha hb
    exact ⟨rules.trans (ap.sound rules) (rules.trans h.1 (qb.sound rules)),
           rules.trans (bq.sound rules) (rules.trans h.2 (pa.sound rules))⟩
  · intro h
    subst b
    exact ⟨(pa.trans bq).sound rules, (qb.trans ap).sound rules⟩

theorem testWith {R : Relation} (rules : RuleModel R)
    {s : Side} {m : Mode} (l : List Pattern)
    (cover : ∀ p, level p = 4 → side p = some s →
      ∃ q ∈ l, Derives m p q ∧ Derives m q p)
    (apart : List.Pairwise (fun p q => ¬ Same R m p q) l)
    (modelApart : List.Pairwise (fun p q => ¬ Same Compare m p q) l)
    (p q : AtFour s) :
    equivalent m p.val q.val = true ↔ Same R m p.val q.val := by
  obtain ⟨a,ha,pa,ap⟩ := cover p.val p.property.1 p.property.2
  obtain ⟨b,hb,qb,bq⟩ := cover q.val q.property.1 q.property.2
  unfold equivalent
  rw [decide_eq_true_eq]
  exact (viaReps model modelApart ha hb pa ap qb bq).trans
    (viaReps rules apart ha hb pa ap qb bq).symm

def Supported (s : Side) (m : Mode) := s = .sigma ∨ m = .many

theorem test_spec {R : Relation} (rules : RuleModel R) (neg : Separations R)
    (s : Side) (m : Mode) (ok : Supported s m) (p q : AtFour s) :
    equivalent m p.val q.val = true ↔ Same R m p.val q.val := by
  cases s <;> cases m
  · exact testWith rules sigmaManyReps sigma_many_cover_full
      (sigma_many_apart rules neg) (sigma_many_apart model modelBarriers) p q
  · exact testWith rules sigmaDiReps sigma_di_cover_full
      (sigma_di_apart rules neg) (sigma_di_apart model modelBarriers) p q
  · exact testWith rules piManyReps pi_many_cover_full
      (pi_many_apart rules neg.pi) (pi_many_apart model modelBarriers.pi) p q
  · simp [Supported] at ok

theorem rule_test (s : Side) (m : Mode) (ok : Supported s m) (p q : AtFour s) :
    equivalent m p.val q.val = true ↔ Same Derives m p.val q.val :=
  test_spec calculus barriers s m ok p q

-- EIA and EIF coincide for ordinary equivalence, and split for di-equivalence.
example : equivalent .many [.e,.i,.a] [.e,.i,.f] = true := by decide
example : equivalent .di [.e,.i,.a] [.e,.i,.f] = false := by decide
example : equivalent .many [.i,.i] [.i,.f,.e] = false := by decide

end QP4.Algebra
