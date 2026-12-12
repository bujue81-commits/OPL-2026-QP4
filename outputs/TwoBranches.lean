import Std

namespace QP4.TwoBranches

abbrev Matrix := Nat → Nat → Nat → Nat → Bool
abbrev Source := Nat × (Nat → Nat)
abbrev Target := Nat × (Nat → Nat → Nat)

/-- This rectangle of queried coordinates contains any specified finite
    collection of matrix queries, with no bound needed on the branch. -/
def MatrixAgree (s : Nat) (x y : Matrix) : Prop :=
  ∀ a i k t, i < s → k < s → t < s → x a i k t = y a i k t

theorem matrixAgreeMono {s u : Nat} {x y : Matrix}
    (le : s ≤ u) (h : MatrixAgree u x y) : MatrixAgree s x y :=
  fun a i k t hi hk ht => h a i k t
    (Nat.lt_of_lt_of_le hi le) (Nat.lt_of_lt_of_le hk le) (Nat.lt_of_lt_of_le ht le)

def SourceAgree (s : Nat) (u v : Source) : Prop :=
  u.1 = v.1 ∧ ∀ i, i < s → u.2 i = v.2 i

def TargetAgree (s : Nat) (u v : Target) : Prop :=
  u.1 = v.1 ∧ ∀ j i, j < s → i < s → u.2 j i = v.2 j i

def Branch (x : Matrix) (a : Nat) (g : Nat → Nat) : Prop :=
  ∀ i t, x a i (g i) t = false

def WitnessEAEA (x : Matrix) (w : Source) : Prop :=
  Branch x w.1 w.2

def Field (y : Matrix) (j i k : Nat) : Prop :=
  ∀ t, y j i k t = false

def WitnessFAEA (y : Matrix) (h : Target) : Prop :=
  ∀ j, h.1 ≤ j → ∀ i, Field y j i (h.2 j i)

/-- Each output bit of the instance map is locally determined by the input. -/
def MatrixLocal (η : Matrix → Matrix) : Prop :=
  ∀ x a i k t, ∃ s, ∀ y, MatrixAgree s x y → η x a i k t = η y a i k t

/-- Finite-use conditions needed by the paper's two-branch proof. The
    backward condition only concerns the chosen source branch. -/
structure Converters (η : Matrix → Matrix) where
  forward : Matrix → Source → Target
  backward : Matrix → Target → Source
  forward_ok : ∀ x w, WitnessEAEA x w → WitnessFAEA (η x) (forward x w)
  backward_ok : ∀ x h, WitnessFAEA (η x) h → WitnessEAEA x (backward x h)
  forward_local : ∀ x w, WitnessEAEA x w → ∀ d, ∃ s, ∀ y v,
    WitnessEAEA y v → MatrixAgree s x y → SourceAgree s w v →
    TargetAgree d (forward x w) (forward y v)
  backward_local : ∀ x h, WitnessFAEA (η x) h → ∃ s, ∀ y v,
    WitnessFAEA (η y) v → MatrixAgree s x y → TargetAgree s h v →
    (backward x h).1 = (backward y v).1

def withCutoff (b : Nat) (h : Target) : Target := (b, h.2)

theorem raiseCutoff {y : Matrix} {h : Target} {b : Nat}
    (valid : WitnessFAEA y h) (le : h.1 ≤ b) : WitnessFAEA y (withCutoff b h) :=
  fun j hj i => valid j (Nat.le_trans le hj) i

def patch (b d : Nat) (saved fill : Target) : Target :=
  (b, fun j i => if j < d ∧ i < d then saved.2 j i else fill.2 j i)

theorem patchAgree (b d : Nat) (saved fill : Target) :
    TargetAgree d (withCutoff b saved) (patch b d saved fill) := by
  refine ⟨rfl, ?_⟩
  intro j i hj hi
  simp [withCutoff, patch, hj, hi]

theorem patchValid {y : Matrix} {b d : Nat} {saved fill : Target}
    (saved_ok : ∀ j, b ≤ j → j < d → ∀ i, i < d → Field y j i (saved.2 j i))
    (fill_ok : WitnessFAEA y fill) (le : fill.1 ≤ b) :
    WitnessFAEA y (patch b d saved fill) := by
  intro j hj i
  change b ≤ j at hj
  change Field y j i (if j < d ∧ i < d then saved.2 j i else fill.2 j i)
  split
  · rename_i h
    exact saved_ok j hj h.1 i h.2
  · exact fill_ok j (Nat.le_trans le hj) i

def zero : Matrix := fun _ _ _ _ => false
def constantBranch (a : Nat) : Source := (a, fun _ => 0)

theorem constantOnZero (a : Nat) : WitnessEAEA zero (constantBranch a) :=
  fun _ _ => rfl

/-- Put a positive bit on every choice at one coordinate of one branch. -/
def kill (a i : Nat) : Matrix :=
  fun v j _ t => decide (v = a ∧ j = i ∧ t = 0)

theorem killAgree (a i s : Nat) (fresh : s ≤ i) :
    MatrixAgree s zero (kill a i) := by
  intro v j k t hj _ _
  have ne : j ≠ i := Nat.ne_of_lt (Nat.lt_of_lt_of_le hj fresh)
  simp [zero, kill, ne]

theorem killOther (a i v : Nat) (ne : v ≠ a) :
    WitnessEAEA (kill a i) (constantBranch v) := by
  intro j t
  change decide (v = a ∧ j = i ∧ t = 0) = false
  simp [ne]

theorem killed (a i : Nat) (g : Nat → Nat) : ¬ Branch (kill a i) a g := by
  intro valid
  have bad := valid i 0
  simp [kill] at bad

/-- A finite-choice approximation to eliminating the zero branch. -/
def approximate (i L : Nat) : Matrix :=
  fun a j k t => decide (a = 0 ∧ j = i ∧ k < L ∧ t = 0)

def avoiding (i L : Nat) : Source := (0, fun j => if j = i then L else 0)

theorem avoidingValid (i L : Nat) : WitnessEAEA (approximate i L) (avoiding i L) := by
  intro j t
  by_cases eq : j = i
  · simp [approximate, avoiding, eq]
  · simp [approximate, avoiding, eq]

theorem avoidingAgree (i L s : Nat) (fresh : s ≤ i) :
    SourceAgree s (constantBranch 0) (avoiding i L) := by
  refine ⟨rfl, ?_⟩
  intro j hj
  have ne : j ≠ i := Nat.ne_of_lt (Nat.lt_of_lt_of_le hj fresh)
  simp [constantBranch, avoiding, ne]

theorem approximateAgree (i L s : Nat) (fresh : s ≤ i) :
    MatrixAgree s zero (approximate i L) := by
  intro a j k t hj _ _
  have ne : j ≠ i := Nat.ne_of_lt (Nat.lt_of_lt_of_le hj fresh)
  simp [zero, approximate, ne]

theorem limitAgree (i s : Nat) : MatrixAgree s (kill 0 i) (approximate i s) := by
  intro a j k t _ hk _
  simp [kill, approximate, hk]

/-- A closed target test survives passage from the finite approximations
    to the matrix on which the first branch has no witness. -/
theorem fieldAtLimit {η : Matrix → Matrix} (localη : MatrixLocal η)
    (i j d k : Nat) (valid : ∀ L, Field (η (approximate i L)) j d k) :
    Field (η (kill 0 i)) j d k := by
  intro t
  obtain ⟨s, stable⟩ := localη (kill 0 i) j d k t
  exact (stable (approximate i s) (limitAgree i s)).trans (valid s t)

/-- The two-branch obstruction to an EAEA-to-FAEA reduction, in the local
    simplified witness model. -/
theorem eaea_not_le_faea (η : Matrix → Matrix) (localη : MatrixLocal η) :
    ¬ Nonempty (Converters η) := by
  rintro ⟨cv⟩
  let w₀ := constantBranch 0
  let w₁ := constantBranch 1
  let h₀ := cv.forward zero w₀
  let h₁ := cv.forward zero w₁
  let b := max h₀.1 h₁.1
  let h := withCutoff b h₀
  have zeroValid : WitnessFAEA (η zero) h :=
    raiseCutoff (cv.forward_ok zero w₀ (constantOnZero 0)) (Nat.le_max_left _ _)
  obtain ⟨d, back⟩ := cv.backward_local zero h zeroValid
  obtain ⟨s₀, keep₀⟩ := cv.forward_local zero w₀ (constantOnZero 0) d
  obtain ⟨s₁, keep₁⟩ := cv.forward_local zero w₁ (constantOnZero 1) 0
  let fresh := max d (max s₀ s₁)
  have hd : d ≤ fresh := Nat.le_max_left _ _
  have hs₀ : s₀ ≤ fresh := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hs₁ : s₁ ≤ fresh := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let a := (cv.backward zero h).1
  have aZero : a = 0 := by
    by_cases eq : a = 0
    · exact eq
    · let y := kill a fresh
      have still : WitnessEAEA y w₀ := killOther a fresh 0 (Ne.symm eq)
      have keep := keep₀ y w₀ still (killAgree a fresh s₀ hs₀)
        ⟨rfl, fun _ _ => rfl⟩
      let v := withCutoff b (cv.forward y w₀)
      have cutoff : (cv.forward y w₀).1 ≤ b :=
        Nat.le_trans (Nat.le_of_eq keep.1.symm) (Nat.le_max_left _ _)
      have valid : WitnessFAEA (η y) v := raiseCutoff (cv.forward_ok y w₀ still) cutoff
      have preserved : TargetAgree d h v := ⟨rfl, keep.2⟩
      have ret : (cv.backward y v).1 = a := (back y v valid (killAgree a fresh d hd) preserved).symm
      have chosen := cv.backward_ok y v valid
      change Branch y (cv.backward y v).1 (cv.backward y v).2 at chosen
      rw [ret] at chosen
      exact False.elim (killed a fresh _ chosen)
  let y := kill 0 fresh
  have oneValid : WitnessEAEA y w₁ := killOther 0 fresh 1 (by decide)
  let fill := cv.forward y w₁
  have keep := keep₁ y w₁ oneValid (killAgree 0 fresh s₁ hs₁) ⟨rfl, fun _ _ => rfl⟩
  have fillCutoff : fill.1 ≤ b :=
    Nat.le_trans (Nat.le_of_eq keep.1.symm) (Nat.le_max_right _ _)
  have saved (j : Nat) (bj : b ≤ j) (jd : j < d) (i : Nat) (id : i < d) :
      Field (η y) j i (h₀.2 j i) := by
    apply fieldAtLimit localη
    intro L
    let z := approximate fresh L
    let w := avoiding fresh L
    have still : WitnessEAEA z w := avoidingValid fresh L
    have stable := keep₀ z w still (approximateAgree fresh L s₀ hs₀)
      (avoidingAgree fresh L s₀ hs₀)
    have late : (cv.forward z w).1 ≤ j :=
      Nat.le_trans (Nat.le_of_eq stable.1.symm) (Nat.le_trans (Nat.le_max_left _ _) bj)
    rw [stable.2 j i jd id]
    exact cv.forward_ok z w still j late i
  let v := patch b d h₀ fill
  have valid : WitnessFAEA (η y) v :=
    patchValid saved (cv.forward_ok y w₁ oneValid) fillCutoff
  have ret : (cv.backward y v).1 = 0 :=
    (back y v valid (killAgree 0 fresh d hd) (patchAgree b d h₀ fill)).symm.trans aZero
  have chosen := cv.backward_ok y v valid
  change Branch y (cv.backward y v).1 (cv.backward y v).2 at chosen
  rw [ret] at chosen
  exact killed 0 fresh _ chosen

end QP4.TwoBranches
