import Classifier

/-! The four ordinary classes that split, and the dual count. -/
namespace QP4.Algebra
open Classification FiniteCover

def splits : List (Pattern × Pattern) :=
  [([.e,.i,.a], [.e,.i,.f]), ([.f,.i,.a], [.f,.i,.f]),
   ([.e,.a,.e,.a], [.e,.i,.e,.a]), ([.f,.a,.e,.a], [.f,.i,.e,.a])]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Compare *every* ordinary representative with every di-representative. -/
theorem split_table {R : Relation} (rules : RuleModel R) (B : Separations R)
    {p q : Pattern} (hp : p ∈ sigmaManyReps) (hq : q ∈ sigmaDiReps) :
    Same R .many p q ↔ p = q ∨ (p,q) ∈ splits := by
  have checked : ∀ a ∈ sigmaManyReps, ∀ b ∈ sigmaDiReps,
      equivalent .many a b = true ↔ a = b ∨ (a,b) ∈ splits := by decide
  have ms : InSide .sigma sigmaManyReps := by unfold InSide; decide
  have ds : InSide .sigma sigmaDiReps := by unfold InSide; decide
  exact (test_spec rules B .sigma .many (.inl rfl) ⟨p,ms p hp⟩ ⟨q,ds q hq⟩).symm.trans
    (checked p hp q hq)

theorem changes_dual (p : Pattern) : changes (dual p) = changes p := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    cases p with
    | nil => cases q <;> rfl
    | cons r p =>
      change _ + _ + changes (dual (r :: p)) = _ + _ + changes (r :: p)
      rw [ih]
      cases q <;> cases r <;> rfl

theorem level_dual (p : Pattern) : level (dual p) = level p := by
  unfold level
  rw [changes_dual]
  cases p <;> rfl

theorem pi_di_cover_full (p : Pattern) (hl : level p = 4) (hs : side p = some .pi) :
    ∃ r ∈ sigmaDiReps.map dual, Derives .di p r ∧ Derives .di r p := by
  have sd : side (dual p) = some .sigma := by
    cases p with
    | nil => contradiction
    | cons q p => cases q <;> simp [side, dual, Q.dual, Q.first] at hs ⊢
  obtain ⟨r,h,a,b⟩ := sigma_di_cover_full (dual p) ((level_dual p).trans hl) sd
  exact ⟨dual r,List.mem_map.mpr ⟨r,h,rfl⟩,by simpa only [dual_dual] using a.dual,
    by simpa only [dual_dual] using b.dual⟩

theorem pi_di_apart {R : Relation} (rules : RuleModel R) (B : Separations R) :
    List.Pairwise (fun p q => ¬ Same R .di p q) (sigmaDiReps.map dual) := by
  rw [List.pairwise_map]
  refine (sigma_di_apart rules B).imp ?_
  intro p q h d
  apply h
  simpa only [dual_dual] using And.intro (rules.dual d.1) (rules.dual d.2)

theorem pi_di_count {R : Relation} (rules : RuleModel R) (B : Separations R) :
    HasExactly (Degrees rules .di .pi) 17 := by
  apply ofRepresentatives rules (sigmaDiReps.map dual) _ pi_di_cover_full
  · exact pi_di_apart rules B
  · unfold InSide
    decide

theorem pi_di_rule_count : HasExactly (Degrees calculus .di .pi) 17 :=
  pi_di_count calculus barriers

/-- Extension of test_spec to the dual side of di-many-one equivalence. -/
theorem test_all {R : Relation} (rules : RuleModel R) (B : Separations R)
    (s : Side) (m : Mode) (p q : AtFour s) :
    equivalent m p.val q.val = true ↔ Same R m p.val q.val := by
  by_cases h : Supported s m
  · exact test_spec rules B s m h p q
  cases s <;> cases m <;> simp [Supported] at h
  exact testWith rules (sigmaDiReps.map dual) pi_di_cover_full
    (pi_di_apart rules B) (pi_di_apart model modelBarriers) p q

theorem rule_test_all (s : Side) (m : Mode) (p q : AtFour s) :
    equivalent m p.val q.val = true ↔ Same Derives m p.val q.val :=
  test_all calculus barriers s m p q

end QP4.Algebra
