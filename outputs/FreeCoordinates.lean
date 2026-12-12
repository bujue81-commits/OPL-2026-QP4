import Std

namespace QP4.FreeCoordinates

abbrev Baire := Nat → Nat

/-- Coordinates outside `free` are held at their prescribed values. -/
def InCylinder (free : Nat → Prop) (base g : Baire) : Prop :=
  ∀ i, ¬ free i → g i = base i

def Agree (g h : Baire) (N : Nat) : Prop :=
  ∀ i, i < N → g i = h i

def FiniteUse (free : Nat → Prop) (base : Baire) (T : Baire → Baire) : Prop :=
  ∀ g, InCylinder free base g → ∀ j, ∃ N, ∀ h,
    InCylinder free base h → Agree g h N → T g j = T h j

def UnboundedOutput (free : Nat → Prop) (base : Baire) (T : Baire → Baire) : Prop :=
  ∀ g, InCylinder free base g → ∀ B, ∃ j, B < T g j

def Large (free : Nat → Prop) (base : Baire) (T : Baire → Baire) (i k : Nat) : Prop :=
  ∀ b, ∃ g j, InCylinder free base g ∧ b < g i ∧ T g j = k

def Split (free : Nat → Prop) (base : Baire) (T : Baire → Baire) (i k : Nat) : Prop :=
  ∃ g h j l, InCylinder free base g ∧ InCylinder free base h ∧
    g i ≠ h i ∧ T g j = k ∧ T h l = k

def EventuallyUnbounded (free : Nat → Prop) (good : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ i, N ≤ i → free i → ∀ B, ∃ k, B < k ∧ good i k

private def prefixMax (a : Nat → Nat) : Nat → Nat
  | 0 => a 0
  | n + 1 => max (prefixMax a n) (a (n + 1))

private theorem le_prefixMax (a : Nat → Nat) (i n : Nat) (hi : i ≤ n) :
    a i ≤ prefixMax a n := by
  induction n with
  | zero =>
      have : i = 0 := by omega
      simp [this, prefixMax]
  | succ n ih =>
      by_cases he : i = n + 1
      · subst i
        exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private def replace (g : Baire) (i v : Nat) : Baire :=
  fun j => if j = i then v else g j

private theorem replace_inCylinder {free : Nat → Prop} {base g : Baire}
    {i v : Nat} (hg : InCylinder free base g) (hi : free i) :
    InCylinder free base (replace g i v) := by
  intro j hj
  have hne : j ≠ i := fun e => hj (e.symm ▸ hi)
  simpa [replace, hne] using hg j hj

private theorem agree_replace (g : Baire) {i v N : Nat} (hi : N ≤ i) :
    Agree g (replace g i v) N := by
  intro j hj
  have hne : j ≠ i := by omega
  simp [replace, hne]

/-- The diagonal argument is shared by the two notions of freedom. -/
private theorem coordinateDiagonal
    (free : Nat → Prop) (base : Baire) (T : Baire → Baire)
    (good : Nat → Nat → Prop)
    (hu : UnboundedOutput free base T)
    (havoid : ∀ i k, ¬ good i k → ∃ b, ∀ g j,
      InCylinder free base g → T g j = k → g i ≤ b)
    (hst : ∀ g, InCylinder free base g → ∀ j, ∃ N, ∀ i,
      N ≤ i → free i → good i (T g j)) :
    EventuallyUnbounded free good := by
  classical
  apply Classical.byContradiction
  intro hn
  have hbad : ∀ n, ∃ i, n ≤ i ∧ free i ∧ ∃ B, ∀ k, good i k → k ≤ B := by
    intro n
    apply Classical.byContradiction
    intro habs
    apply hn
    refine ⟨n, ?_⟩
    intro i hi hf B
    apply Classical.byContradiction
    intro habs'
    apply habs
    refine ⟨i, hi, hf, B, ?_⟩
    intro k hk
    apply Classical.byContradiction
    intro hle
    exact habs' ⟨k, by omega, hk⟩
  let next : Nat → Nat := fun n => Classical.choose (hbad n)
  have hnext (n) : n ≤ next n ∧ free (next n) ∧
      ∃ B, ∀ k, good (next n) k → k ≤ B := Classical.choose_spec (hbad n)
  let f : Nat → Nat := fun n => Nat.rec (next 0) (fun _ v => next (v+1)) n
  have hfs (i : Nat) : f (i+1) = next (f i+1) := rfl
  have hstep (i : Nat) : f i < f (i+1) := by
    rw [hfs]
    exact (hnext (f i+1)).1
  have hmono (a b : Nat) (hab : a ≤ b) : f a ≤ f b := by
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hstep _))
  have hfinj (a b : Nat) (hab : f a = f b) : a = b := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h₁ := hmono (a+1) b (by omega)
      have h₂ := hstep a
      omega
    · have h₁ := hmono (b+1) a (by omega)
      have h₂ := hstep b
      omega
  have hfg (i : Nat) : i ≤ f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have hs := hstep i; omega
  have hfreeB (i : Nat) : free (f i) ∧ ∃ B, ∀ k, good (f i) k → k ≤ B := by
    cases i with
    | zero => exact (hnext 0).2
    | succ i => exact (hnext (f i+1)).2
  let B : Nat → Nat := fun i => Classical.choose (hfreeB i).2
  have hB (i k : Nat) (hk : good (f i) k) : k ≤ B i :=
    Classical.choose_spec (hfreeB i).2 k hk
  have heach : ∀ i k, ∃ b, ¬ good (f i) k → ∀ g j,
      InCylinder free base g → T g j = k → g (f i) ≤ b := by
    intro i k
    by_cases h : good (f i) k
    · exact ⟨0, fun hn => (hn h).elim⟩
    · obtain ⟨b, hb⟩ := havoid (f i) k h
      exact ⟨b, fun _ => hb⟩
  let bound : Nat → Nat → Nat := fun i k => Classical.choose (heach i k)
  have hbound (i k : Nat) : ¬ good (f i) k → ∀ g j,
      InCylinder free base g → T g j = k → g (f i) ≤ bound i k :=
    Classical.choose_spec (heach i k)
  let val : Nat → Nat := fun i => prefixMax (bound i) (B (i+1)) + 1
  let g : Baire := fun n => if h : ∃ i, f i = n then val (Classical.choose h) else base n
  have hgval (i : Nat) : g (f i) = val i := by
    have hex : ∃ p, f p = f i := ⟨i, rfl⟩
    have heq : Classical.choose hex = i := hfinj _ _ (Classical.choose_spec hex)
    simp [g, hex, heq]
  have hg : InCylinder free base g := by
    intro n hnfree
    have hnex : ¬ ∃ i, f i = n := by
      rintro ⟨i, rfl⟩
      exact hnfree (hfreeB i).1
    simp [g, hnex]
  obtain ⟨j, hj⟩ := hu g hg (B 0)
  let k := T g j
  have hn0 : ¬ good (f 0) k := by
    intro h
    have := hB 0 k h
    exact Nat.not_le_of_lt hj this
  have hnall : ∀ i, ¬ good (f i) k := by
    intro i
    induction i with
    | zero => exact hn0
    | succ i ih =>
        intro hsucc
        have hk : k ≤ B (i+1) := hB (i+1) k hsucc
        have hv := hbound i k ih g j hg rfl
        rw [hgval] at hv
        have hh := le_prefixMax (bound i) k (B (i+1)) hk
        simp only [val] at hv
        omega
  obtain ⟨N, hN⟩ := hst g hg j
  exact hnall N (hN (f N) (hfg N) (hfreeB N).1)

/-- On any full cylinder the unbounded-value version holds eventually at
every free coordinate. -/
theorem eventualLarge (free : Nat → Prop) (base : Baire) (T : Baire → Baire)
    (hc : FiniteUse free base T) (hu : UnboundedOutput free base T) :
    EventuallyUnbounded free (Large free base T) := by
  classical
  apply coordinateDiagonal free base T (Large free base T) hu
  · intro i k h
    apply Classical.byContradiction
    intro hn
    apply h
    intro b
    apply Classical.byContradiction
    intro hno
    apply hn
    refine ⟨b, ?_⟩
    intro g j hg hkj
    apply Classical.byContradiction
    intro hb
    exact hno ⟨g, j, hg, by omega, hkj⟩
  · intro g hg j
    obtain ⟨N, hN⟩ := hc g hg j
    refine ⟨N, ?_⟩
    intro i hi hf b
    let h := replace g i (b+1)
    have hh : InCylinder free base h := replace_inCylinder hg hf
    refine ⟨h, j, hh, ?_, (hN h hh (agree_replace g hi)).symm⟩
    simp [h, replace]

/-- On any full cylinder the two-different-values version holds eventually
at every free coordinate. -/
theorem eventualSplit (free : Nat → Prop) (base : Baire) (T : Baire → Baire)
    (hc : FiniteUse free base T) (hu : UnboundedOutput free base T) :
    EventuallyUnbounded free (Split free base T) := by
  classical
  apply coordinateDiagonal free base T (Split free base T) hu
  · intro i k hn
    by_cases h : ∃ g j, InCylinder free base g ∧ T g j = k
    · obtain ⟨g, j, hg, hkj⟩ := h
      refine ⟨g i, ?_⟩
      intro h l hh hkl
      apply Classical.byContradiction
      intro hle
      have hne : g i ≠ h i := by omega
      exact hn ⟨g, h, j, l, hg, hh, hne, hkj, hkl⟩
    · exact ⟨0, fun g j hg hj => (h ⟨g, j, hg, hj⟩).elim⟩
  · intro g hg j
    obtain ⟨N, hN⟩ := hc g hg j
    refine ⟨N, ?_⟩
    intro i hi hf
    let h := replace g i (g i+1)
    have hh : InCylinder free base h := replace_inCylinder hg hf
    refine ⟨g, h, j, j, hg, hh, ?_, rfl, (hN h hh (agree_replace g hi)).symm⟩
    simp [h, replace]

/-! A semantic application. The target can test selected rows in any way
that is preserved by increasing their cutoffs. -/

abbrev Matrix := Nat → Nat → Nat → Bool
abbrev Selector := Nat → Nat × Nat
abbrev TailTest := Matrix → Nat → Nat → Prop

def AEAValid (x : Matrix) (g : Baire) : Prop :=
  ∀ i t, x i (g i) t = false

def SelectionValid (P : TailTest) (y : Matrix) (h : Selector) : Prop :=
  ∀ d, d ≤ (h d).1 ∧ P y (h d).1 (h d).2

def MatrixAgree (x y : Matrix) (N : Nat) : Prop :=
  ∀ i k t, i < N → k < N → t < N → x i k t = y i k t

def SelectorAgree (h q : Selector) (N : Nat) : Prop :=
  ∀ d, d < N → h d = q d

/-- A two-way witness conversion with finite-use computations on the legal
inputs and witnesses. The maps may have arbitrary values off that domain.
Truth preservation on the domain follows from the two validity fields. -/
structure WitnessReduction (P : TailTest) (Domain : Matrix → Prop) where
  instanceMap : Matrix → Matrix
  forward : Matrix → Baire → Selector
  backward : Matrix → Selector → Baire
  forwardValid : ∀ x g, Domain x → AEAValid x g →
    SelectionValid P (instanceMap x) (forward x g)
  backwardValid : ∀ x h, Domain x → SelectionValid P (instanceMap x) h →
    AEAValid x (backward x h)
  forwardUse : ∀ x g d, Domain x → AEAValid x g → ∃ N, ∀ x' g',
    Domain x' → AEAValid x' g' → MatrixAgree x x' N → Agree g g' N →
      forward x g d = forward x' g' d
  backwardUse : ∀ x h i, Domain x → SelectionValid P (instanceMap x) h →
    ∃ N, ∀ x' h', Domain x' → SelectionValid P (instanceMap x') h' →
      MatrixAgree x x' N → SelectorAgree h h' N → backward x h i = backward x' h' i

def zeroMatrix : Matrix := fun _ _ _ => false

def oneSpike (n k t : Nat) : Matrix :=
  fun i j u => decide (i = n ∧ j = k ∧ u = t)

private structure SplitGenerator where
  label : Nat
  left : Baire
  right : Baire
  leftPos : Nat
  rightPos : Nat

/-- The nonconcentration lemma separates `AEA` from every target of the
displayed unbounded-selection form with an upward-closed cutoff test.
The counterexample inputs used in the proof are the zero matrix and a
single altered bit. -/
theorem noWitnessReduction (P : TailTest) (Domain : Matrix → Prop)
    (zeroInside : Domain zeroMatrix) (spikesInside : ∀ n k t, Domain (oneSpike n k t))
    (upward : ∀ y k b c, P y k b → b ≤ c → P y k c) :
    ¬ Nonempty (WitnessReduction P Domain) := by
  classical
  rintro ⟨R⟩
  let x0 := zeroMatrix
  let free : Nat → Prop := fun _ => True
  let base : Baire := fun _ => 0
  let T : Baire → Baire := fun g d => (R.forward x0 g d).1
  have x0valid (g : Baire) : AEAValid x0 g := by
    intro i t
    rfl
  have hf : FiniteUse free base T := by
    intro g _ j
    obtain ⟨N, hN⟩ := R.forwardUse x0 g j zeroInside (x0valid g)
    refine ⟨N, ?_⟩
    intro h _ ha
    exact congrArg Prod.fst (hN x0 h zeroInside (x0valid h) (fun _ _ _ _ _ _ => rfl) ha)
  have hu : UnboundedOutput free base T := by
    intro g _ B
    exact ⟨B + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self B)
      ((R.forwardValid x0 g zeroInside (x0valid g)) (B+1)).1⟩
  obtain ⟨n, hn⟩ := eventualSplit free base T hf hu
  have hsplit : ∀ d, ∃ a : SplitGenerator,
      d ≤ a.label ∧ a.left n ≠ a.right n ∧
      (R.forward x0 a.left a.leftPos).1 = a.label ∧
      (R.forward x0 a.right a.rightPos).1 = a.label := by
    intro d
    obtain ⟨k, hk, g, h, j, l, _, _, hdiff, heqg, heqh⟩ :=
      hn n (Nat.le_refl n) trivial d
    exact ⟨⟨k, g, h, j, l⟩, Nat.le_of_lt hk, hdiff, heqg, heqh⟩
  let a : Nat → SplitGenerator := fun d => Classical.choose (hsplit d)
  have ha (d) : d ≤ (a d).label ∧ (a d).left n ≠ (a d).right n ∧
      (R.forward x0 (a d).left (a d).leftPos).1 = (a d).label ∧
      (R.forward x0 (a d).right (a d).rightPos).1 = (a d).label :=
    Classical.choose_spec (hsplit d)
  let lpair : Selector := fun d => R.forward x0 (a d).left (a d).leftPos
  let rpair : Selector := fun d => R.forward x0 (a d).right (a d).rightPos
  let h : Selector := fun d => ((a d).label, max (lpair d).2 (rpair d).2)
  have hvalid : SelectionValid P (R.instanceMap x0) h := by
    intro d
    have hl : P (R.instanceMap x0) (lpair d).1 (lpair d).2 :=
      ((R.forwardValid x0 (a d).left zeroInside (x0valid (a d).left)) (a d).leftPos).2
    have heq : (lpair d).1 = (a d).label := (ha d).2.2.1
    rw [heq] at hl
    exact ⟨(ha d).1, upward _ _ _ _ hl (Nat.le_max_left _ _)⟩
  let p : Nat := R.backward x0 h n
  obtain ⟨N, hN⟩ := R.backwardUse x0 h n zeroInside hvalid
  have leftUse (d : Nat) : ∃ b, ∀ x', Domain x' → AEAValid x' (a d).left → MatrixAgree x0 x' b →
      lpair d = R.forward x' (a d).left (a d).leftPos := by
    obtain ⟨b, hb⟩ := R.forwardUse x0 (a d).left (a d).leftPos zeroInside (x0valid (a d).left)
    exact ⟨b, fun x' hd hv hx => hb x' (a d).left hd hv hx (fun _ _ => rfl)⟩
  have rightUse (d : Nat) : ∃ b, ∀ x', Domain x' → AEAValid x' (a d).right → MatrixAgree x0 x' b →
      rpair d = R.forward x' (a d).right (a d).rightPos := by
    obtain ⟨b, hb⟩ := R.forwardUse x0 (a d).right (a d).rightPos zeroInside (x0valid (a d).right)
    exact ⟨b, fun x' hd hv hx => hb x' (a d).right hd hv hx (fun _ _ => rfl)⟩
  let bl : Nat → Nat := fun d => Classical.choose (leftUse d)
  let br : Nat → Nat := fun d => Classical.choose (rightUse d)
  let M := max N (max (prefixMax bl N) (prefixMax br N))
  let x1 := oneSpike n p M
  have x1Inside : Domain x1 := spikesInside n p M
  have hagree (b : Nat) (hb : b ≤ M) : MatrixAgree x0 x1 b := by
    intro i k t _ _ ht
    have hnM : t ≠ M := by omega
    simp [x0, zeroMatrix, x1, oneSpike, hnM]
  have survives (g : Baire) (hgp : g n ≠ p) : AEAValid x1 g := by
    intro i t
    by_cases hi : i = n
    · subst i
      simp [x1, oneSpike, hgp]
    · simp [x1, oneSpike, hi]
  let spare : Baire := fun _ => p + 1
  have hspare : AEAValid x1 spare := survives spare (by simp [spare])
  let h1 : Selector := fun d => if d < N then h d else R.forward x1 spare d
  have h1valid : SelectionValid P (R.instanceMap x1) h1 := by
    intro d
    by_cases hd : d < N
    · have hkeep : h1 d = h d := if_pos hd
      rw [hkeep]
      refine ⟨(ha d).1, ?_⟩
      by_cases hleft : (a d).left n ≠ p
      · have hb : bl d ≤ M := by
          have hh := le_prefixMax bl d N (Nat.le_of_lt hd)
          exact Nat.le_trans hh (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have hgen : lpair d = R.forward x1 (a d).left (a d).leftPos :=
          Classical.choose_spec (leftUse d) x1 x1Inside
            (survives (a d).left hleft) (hagree (bl d) hb)
        have hnew := ((R.forwardValid x1 (a d).left x1Inside
          (survives (a d).left hleft)) (a d).leftPos).2
        rw [← hgen] at hnew
        have heq : (lpair d).1 = (a d).label := (ha d).2.2.1
        rw [heq] at hnew
        exact upward _ _ _ _ hnew (Nat.le_max_left _ _)
      · have hright : (a d).right n ≠ p := by
          intro hh
          exact (ha d).2.1 ((Classical.not_not.mp hleft).trans hh.symm)
        have hb : br d ≤ M := by
          have hh := le_prefixMax br d N (Nat.le_of_lt hd)
          exact Nat.le_trans hh (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hgen : rpair d = R.forward x1 (a d).right (a d).rightPos :=
          Classical.choose_spec (rightUse d) x1 x1Inside
            (survives (a d).right hright) (hagree (br d) hb)
        have hnew := ((R.forwardValid x1 (a d).right x1Inside
          (survives (a d).right hright)) (a d).rightPos).2
        rw [← hgen] at hnew
        have heq : (rpair d).1 = (a d).label := (ha d).2.2.2
        rw [heq] at hnew
        exact upward _ _ _ _ hnew (Nat.le_max_right _ _)
    · have hkeep : h1 d = R.forward x1 spare d := if_neg hd
      rw [hkeep]
      exact (R.forwardValid x1 spare x1Inside hspare) d
  have hh : SelectorAgree h h1 N := fun d hd => (if_pos hd).symm
  have hback : R.backward x0 h n = R.backward x1 h1 n :=
    hN x1 h1 x1Inside h1valid (hagree N (Nat.le_max_left _ _)) hh
  have hbad := R.backwardValid x1 h1 x1Inside h1valid n M
  change x1 n (R.backward x1 h1 n) M = false at hbad
  rw [← hback] at hbad
  change x1 n p M = false at hbad
  simp [x1, oneSpike] at hbad

def IFITail : TailTest := fun y k b =>
  ∀ u, b ≤ u → ∀ d, ∃ t, d ≤ t ∧ y k u t = false

def IFATail : TailTest := fun y k b =>
  ∀ u, b ≤ u → ∀ t, y k u t = false

/-- `AEA` does not reduce to `IFI` under the stated witness interface. -/
theorem AEA_not_reduce_IFI (Domain : Matrix → Prop) (zeroInside : Domain zeroMatrix)
    (spikesInside : ∀ n k t, Domain (oneSpike n k t)) :
    ¬ Nonempty (WitnessReduction IFITail Domain) := by
  apply noWitnessReduction IFITail Domain zeroInside spikesInside
  intro y k b c h hbc u hcu d
  exact h u (Nat.le_trans hbc hcu) d

/-- The same argument also separates `AEA` from `IFA`. -/
theorem AEA_not_reduce_IFA (Domain : Matrix → Prop) (zeroInside : Domain zeroMatrix)
    (spikesInside : ∀ n k t, Domain (oneSpike n k t)) :
    ¬ Nonempty (WitnessReduction IFATail Domain) := by
  apply noWitnessReduction IFATail Domain zeroInside spikesInside
  intro y k b c h hbc u hcu t
  exact h u (Nat.le_trans hbc hcu) t

end QP4.FreeCoordinates
