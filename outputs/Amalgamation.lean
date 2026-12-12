import Std

namespace QP4.Amalgamation

abbrev Input := Nat → Nat → Bool
abbrev Source := Nat → Nat

/-- A bound on time coordinates covers any finite set of source queries. -/
def RawAgree (s : Nat) (x y : Input) : Prop :=
  ∀ i t, t < s → x i t = y i t

theorem rawAgreeMono {s t : Nat} {x y : Input} (le : s ≤ t)
    (h : RawAgree t x y) : RawAgree s x y :=
  fun i u lt => h i u (Nat.lt_of_lt_of_le lt le)

/-- Forward locality keeps the source witness fixed. Backward locality
    is required only for its first output. -/
structure Converters {B : Type} (agree : Nat → B → B → Prop)
    (S : Input → Source → Prop) (T : Input → B → Prop) where
  forward : Input → Source → B
  backward : Input → B → Source
  forward_ok : ∀ x w, S x w → T x (forward x w)
  backward_ok : ∀ x h, T x h → S x (backward x h)
  forward_local : ∀ x w, S x w → ∀ d, ∃ s,
    ∀ y, S y w → RawAgree s x y → agree d (forward x w) (forward y w)
  backward_local : ∀ x h, T x h → ∃ s,
    ∀ y v, T y v → RawAgree s x y → agree s h v →
      backward x h 0 = backward y v 0

/-- The merge is valid whenever either operand is valid. Finite output
    data depend only on the corresponding finite input data. -/
structure Merge {B : Type} (agree : Nat → B → B → Prop)
    (T : Input → B → Prop) where
  merge : B → B → B
  refl : ∀ s a, agree s a a
  local_merge : ∀ s a a' b b', agree s a a' → agree s b b' →
    agree s (merge a b) (merge a' b')
  valid : ∀ x a b, T x a ∨ T x b → T x (merge a b)

/-- If every first source answer can be invalidated by a late
    perturbation preserving one of two fixed base witnesses, a locally
    mergeable target cannot support both witness conversions. -/
theorem twoBranchObstruction {B : Type} {agree : Nat → B → B → Prop}
    {S : Input → Source → Prop} {T : Input → B → Prop}
    (m : Merge agree T) (x : Input) (w₀ w₁ : Source)
    (base₀ : S x w₀) (base₁ : S x w₁)
    (refute : ∀ s a, ∃ y, RawAgree s x y ∧ (S y w₀ ∨ S y w₁) ∧
      ∀ w, S y w → w 0 ≠ a) :
    ¬ Nonempty (Converters agree S T) := by
  rintro ⟨cv⟩
  let u₀ := cv.forward x w₀
  let u₁ := cv.forward x w₁
  let h := m.merge u₀ u₁
  have vh : T x h := m.valid x u₀ u₁ (Or.inl (cv.forward_ok x w₀ base₀))
  obtain ⟨d, back⟩ := cv.backward_local x h vh
  obtain ⟨s₀, keep₀⟩ := cv.forward_local x w₀ base₀ d
  obtain ⟨s₁, keep₁⟩ := cv.forward_local x w₁ base₁ d
  let a := cv.backward x h 0
  obtain ⟨y, raw, stays, impossible⟩ := refute (max d (max s₀ s₁)) a
  have rd := rawAgreeMono (Nat.le_max_left d (max s₀ s₁)) raw
  have r₀ := rawAgreeMono (Nat.le_trans (Nat.le_max_left s₀ s₁)
    (Nat.le_max_right d (max s₀ s₁))) raw
  have r₁ := rawAgreeMono (Nat.le_trans (Nat.le_max_right s₀ s₁)
    (Nat.le_max_right d (max s₀ s₁))) raw
  rcases stays with left | right
  · let v₀ := cv.forward y w₀
    let v := m.merge v₀ u₁
    have vv : T y v := m.valid y v₀ u₁ (Or.inl (cv.forward_ok y w₀ left))
    have av : agree d h v :=
      m.local_merge d u₀ v₀ u₁ u₁ (keep₀ y left r₀) (m.refl d u₁)
    exact impossible _ (cv.backward_ok y v vv) (back y v vv rd av).symm
  · let v₁ := cv.forward y w₁
    let v := m.merge u₀ v₁
    have vv : T y v := m.valid y u₀ v₁ (Or.inr (cv.forward_ok y w₁ right))
    have av : agree d h v :=
      m.local_merge d u₀ u₀ u₁ v₁ (m.refl d u₀) (keep₁ y right r₁)
    exact impossible _ (cv.backward_ok y v vv) (back y v vv rd av).symm

def WitnessEA (x : Input) (w : Source) : Prop :=
  ∀ t, x (w 0) t = false

def InfiniteRow (x : Input) (i : Nat) : Prop :=
  ∀ d, ∃ t, d ≤ t ∧ x i t = true

def WitnessII (x : Input) (w : Source) : Prop :=
  ∀ d, d ≤ w d ∧ InfiniteRow x (w d)

/-- The cofinite family of pointwise bounded arrays form of FAFA.
    The witness holds the outer cutoff and the array of upper bounds. -/
abbrev BoundsMatrix := Nat → Nat → Nat → Nat
abbrev Bounds := Nat × (Nat → Nat → Nat)

def WitnessFAFA (y : BoundsMatrix) (w : Bounds) : Prop :=
  ∀ n, w.1 ≤ n → ∀ i t, y n i t ≤ w.2 n i

def BoundsAgree (s : Nat) (u v : Bounds) : Prop :=
  u.1 = v.1 ∧ ∀ n i, n < s → i < s → u.2 n i = v.2 n i

def mergeBounds (u v : Bounds) : Bounds :=
  (max u.1 v.1, fun n i => max (u.2 n i) (v.2 n i))

def fafaMerge (η : Input → BoundsMatrix) :
    Merge BoundsAgree (fun x w => WitnessFAFA (η x) w) where
  merge := mergeBounds
  refl := fun _ _ => ⟨rfl, fun _ _ _ _ => rfl⟩
  local_merge := by
    intro s u u' v v' hu hv
    refine ⟨?_, ?_⟩
    · change max u.1 v.1 = max u'.1 v'.1
      rw [hu.1, hv.1]
    · intro n i hn hi
      change max (u.2 n i) (v.2 n i) = max (u'.2 n i) (v'.2 n i)
      rw [hu.2 n i hn hi, hv.2 n i hn hi]
  valid := by
    intro x u v valid n hn i t
    change max u.1 v.1 ≤ n at hn
    rcases valid with left | right
    · exact Nat.le_trans (left n (Nat.le_trans (Nat.le_max_left _ _) hn) i t)
        (Nat.le_max_left _ _)
    · exact Nat.le_trans (right n (Nat.le_trans (Nat.le_max_right _ _) hn) i t)
        (Nat.le_max_right _ _)

abbrev AFIMatrix := Nat → Nat → Nat → Bool

def WitnessAFI (y : AFIMatrix) (w : Source) : Prop :=
  ∀ n i, w n ≤ i → InfiniteRow (y n) i

def CutoffsAgree (s : Nat) (u v : Source) : Prop :=
  ∀ n, n < s → u n = v n

def mergeCutoffs (u v : Source) : Source := fun n => max (u n) (v n)

def afiMerge (η : Input → AFIMatrix) :
    Merge CutoffsAgree (fun x w => WitnessAFI (η x) w) where
  merge := mergeCutoffs
  refl := fun _ _ _ _ => rfl
  local_merge := by
    intro s u u' v v' hu hv n hn
    change max (u n) (v n) = max (u' n) (v' n)
    rw [hu n hn, hv n hn]
  valid := by
    intro x u v valid n i hi
    change max (u n) (v n) ≤ i at hi
    rcases valid with left | right
    · exact left n i (Nat.le_trans (Nat.le_max_left _ _) hi)
    · exact right n i (Nat.le_trans (Nat.le_max_right _ _) hi)

/-- EA does not admit local conversions through a FAFA instance map. -/
theorem ea_not_le_fafa (η : Input → BoundsMatrix) :
    ¬ Nonempty (Converters BoundsAgree WitnessEA (fun x w => WitnessFAFA (η x) w)) := by
  let x : Input := fun _ _ => false
  let w₀ : Source := fun _ => 0
  let w₁ : Source := fun _ => 1
  apply twoBranchObstruction (fafaMerge η) x w₀ w₁ (fun _ => rfl) (fun _ => rfl)
  intro s a
  let y : Input := fun i t => decide (i = a ∧ s ≤ t)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i t lt
    simp [x, y, Nat.not_le_of_lt lt]
  · by_cases eq : a = 0
    · right
      intro t
      simp [y, w₁, eq]
    · left
      intro t
      simp [y, w₀, Ne.symm eq]
  · intro w hw eq
    have bad := hw s
    simp [y, eq] at bad

/-- II does not admit local conversions through an AFI instance map. -/
theorem ii_not_le_afi (η : Input → AFIMatrix) :
    ¬ Nonempty (Converters CutoffsAgree WitnessII (fun x w => WitnessAFI (η x) w)) := by
  let x : Input := fun _ _ => true
  let w₀ : Source := fun d => 2*d
  let w₁ : Source := fun d => 2*d+1
  have base₀ : WitnessII x w₀ := by
    intro d
    exact ⟨by dsimp [w₀]; omega, fun t => ⟨t, Nat.le_refl _, rfl⟩⟩
  have base₁ : WitnessII x w₁ := by
    intro d
    exact ⟨by dsimp [w₁]; omega, fun t => ⟨t, Nat.le_refl _, rfl⟩⟩
  apply twoBranchObstruction (afiMerge η) x w₀ w₁ base₀ base₁
  intro s a
  let y : Input := fun i t => decide (i%2 ≠ a%2 ∨ t < s)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i t lt
    simp [x, y, lt]
  · by_cases even : a%2 = 0
    · right
      intro d
      refine ⟨(base₁ d).1, ?_⟩
      intro t
      have ne : w₁ d % 2 ≠ a % 2 := by dsimp [w₁]; omega
      exact ⟨t, Nat.le_refl _, by simp [y, ne]⟩
    · left
      intro d
      refine ⟨(base₀ d).1, ?_⟩
      intro t
      have ne : w₀ d % 2 ≠ a % 2 := by dsimp [w₀]; omega
      exact ⟨t, Nat.le_refl _, by simp [y, ne]⟩
  · intro w hw eq
    obtain ⟨t, ge, hit⟩ := (hw 0).2 s
    simp [y, eq, Nat.not_lt_of_ge ge] at hit

end QP4.Amalgamation
