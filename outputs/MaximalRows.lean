import SparseSeparation

namespace QP4.Sparse.Maximal

/-- An independent collection of rows contains no nonempty live support. -/
def Independent (L : Nat → Prop) (W : Nat → Nat → Prop) (H : Nat → Prop) : Prop :=
  ∀ k, L k → (∃ a, W k a) → ¬ (∀ a, W k a → H a)

noncomputable def extend (L : Nat → Prop) (W : Nat → Nat → Prop)
    (H : Nat → Prop) (t : Nat) : Nat → Prop := by
  classical
  exact if Independent L W (fun a => H a ∨ a = t) then
    (fun a => H a ∨ a = t) else H

noncomputable def stage (L : Nat → Prop) (W : Nat → Nat → Prop) :
    Nat → Nat → Prop :=
  Nat.rec (fun _ => False) (fun t H => extend L W H t)

private theorem stageStep (L : Nat → Prop) (W : Nat → Nat → Prop)
    (t a : Nat) (ha : stage L W t a) : stage L W (t+1) a := by
  change extend L W (stage L W t) t a
  unfold extend
  split
  · exact Or.inl ha
  · exact ha

private theorem stageMono (L : Nat → Prop) (W : Nat → Nat → Prop)
    {s t : Nat} (le : s ≤ t) {a : Nat} (ha : stage L W s a) : stage L W t a := by
  induction le with
  | refl => exact ha
  | step _ ih => exact stageStep L W _ _ ih

private theorem stageIndependent (L : Nat → Prop) (W : Nat → Nat → Prop)
    (t : Nat) : Independent L W (stage L W t) := by
  induction t with
  | zero =>
    intro k _ nonempty all
    obtain ⟨a, ha⟩ := nonempty
    exact all a ha
  | succ t ih =>
    change Independent L W (extend L W (stage L W t) t)
    unfold extend
    split
    · assumption
    · exact ih

/-- The union of the greedy stages is independent because each live
    support is bounded. -/
private theorem unionIndependent (L : Nat → Prop) (W : Nat → Nat → Prop)
    (finite : ∀ k, L k → ∃ b, ∀ a, W k a → a ≤ b) :
    Independent L W (fun a => ∃ s, stage L W s a) := by
  classical
  intro k live nonempty all
  obtain ⟨bound, hb⟩ := finite k live
  have collect (b : Nat) : ∃ s, ∀ a, a ≤ b → W k a → stage L W s a := by
    induction b with
    | zero =>
      by_cases h : W k 0
      · obtain ⟨s, hs⟩ := all 0 h
        exact ⟨s, fun a le _ => (Nat.eq_zero_of_le_zero le).symm ▸ hs⟩
      · exact ⟨0, fun a le ha => False.elim (h (Nat.eq_zero_of_le_zero le ▸ ha))⟩
    | succ b ih =>
      obtain ⟨s, hs⟩ := ih
      by_cases h : W k (b+1)
      · obtain ⟨t, ht⟩ := all (b+1) h
        refine ⟨max s t, fun a le ha => ?_⟩
        by_cases eq : a = b+1
        · subst a
          exact stageMono L W (Nat.le_max_right _ _) ht
        · exact stageMono L W (Nat.le_max_left _ _) (hs a (by omega) ha)
      · refine ⟨s, fun a le ha => hs a (by
          have ne : a ≠ b+1 := fun eq => h (eq ▸ ha)
          omega) ha⟩
  obtain ⟨s, hs⟩ := collect bound
  exact stageIndependent L W s k live nonempty (fun a ha => hs a (hb a ha) ha)

/-- Every unbounded collection of source rows contains a nonempty live support. -/
theorem hitsUnbounded (L : Nat → Prop) (W C : Nat → Nat → Prop)
    (fwd : Forward L W) (rev : Reverse L W C) (H : Nat → Prop)
    (unbounded : ∀ d, ∃ a, d ≤ a ∧ H a) :
    ∃ k, L k ∧ (∃ a, W k a) ∧ (∀ a, W k a → H a) := by
  classical
  let pick (d : Nat) := Classical.choose (unbounded d)
  have good (d : Nat) : d ≤ pick d ∧ H (pick d) := Classical.choose_spec (unbounded d)
  let r : Nat → Nat := Nat.rec (pick 0) (fun _ a => pick (a+1))
  have each (i : Nat) : H (r i) := by
    cases i with
    | zero => exact (good 0).2
    | succ i => exact (good (r i+1)).2
  have step (i : Nat) : r i < r (i+1) := (good (r i+1)).1
  let label (i : Nat) := Classical.choose (fwd r step i)
  have spec (i : Nat) := Classical.choose_spec (fwd r step i)
  obtain ⟨i, a, _, ha, _⟩ :=
    rev 0 label (fun i => ⟨(spec i).1, (spec i).2.1⟩)
  refine ⟨label i, (spec i).2.1, ⟨a, ha⟩, ?_⟩
  intro t wt
  obtain ⟨j, eq⟩ := (spec i).2.2 t wt
  exact eq ▸ each j

/-- The greedy construction gives a bounded independent set, with a live
    support witnessing why each omitted number could not be adjoined. -/
theorem finiteMaximalIndependent (L : Nat → Prop) (W C : Nat → Nat → Prop)
    (finite : ∀ k, L k → ∃ b, ∀ a, W k a → a ≤ b)
    (fwd : Forward L W) (rev : Reverse L W C) :
    ∃ (H : Nat → Prop) (b : Nat),
      Independent L W H ∧ (∀ a, H a → a ≤ b) ∧
        (∀ t, ¬ H t → ∃ k, L k ∧ W k t ∧ ∀ a, W k a → H a ∨ a = t) := by
  classical
  let H (a : Nat) := ∃ s, stage L W s a
  have independent : Independent L W H := unionIndependent L W finite
  have bounded : ∃ b, ∀ a, H a → a ≤ b := by
    apply Classical.byContradiction
    intro none
    have unbounded (d : Nat) : ∃ a, d ≤ a ∧ H a := by
      apply Classical.byContradiction
      intro miss
      exact none ⟨d, fun a ha => Nat.le_of_not_gt (fun gt => miss ⟨a, by omega, ha⟩)⟩
    obtain ⟨k, live, nonempty, all⟩ := hitsUnbounded L W C fwd rev H unbounded
    exact independent k live nonempty all
  obtain ⟨b, hb⟩ := bounded
  refine ⟨H, b, independent, hb, ?_⟩
  intro t ht
  have blocked : ¬ Independent L W (fun a => stage L W t a ∨ a = t) := by
    intro permissible
    apply ht
    refine ⟨t+1, ?_⟩
    change extend L W (stage L W t) t t
    simp [extend, permissible]
  have witness : ∃ k, L k ∧ (∃ a, W k a) ∧ (∀ a, W k a → stage L W t a ∨ a = t) := by
    apply Classical.byContradiction
    intro none
    apply blocked
    intro k live nonempty all
    exact none ⟨k, live, nonempty, all⟩
  obtain ⟨k, live, nonempty, all⟩ := witness
  have must : W k t := by
    apply Classical.byContradiction
    intro no
    apply stageIndependent L W t k live nonempty
    intro a ha
    rcases all a ha with ok | rfl
    · exact ok
    · exact False.elim (no ha)
  exact ⟨k, live, must, fun a ha => (all a ha).imp (fun h => ⟨t, h⟩) id⟩

/-- The maximal-set argument gives a certificate at a greatest mandatory row,
    above any specified demand. -/
theorem certificatesAtMaximalRows (L : Nat → Prop) (W C : Nat → Nat → Prop)
    (finite : ∀ k, L k → ∃ b, ∀ a, W k a → a ≤ b)
    (fwd : Forward L W) (rev : Reverse L W C) (d : Nat) :
    ∃ k n, d ≤ n ∧ L k ∧ W k n ∧ C k n ∧ (∀ a, W k a → a ≤ n) := by
  classical
  obtain ⟨H, b, _, bound, blocked⟩ := finiteMaximalIndependent L W C finite fwd rev
  let demand := max d (b+1)
  have above (u : Nat) (hu : demand ≤ u) : b < u := by
    dsimp [demand] at hu
    omega
  -- Choose one representative label for each possible omitted row,
  -- so two queried labels that require the high output row must agree.
  let selected (u : Nat) := if hu : ¬ H u then Classical.choose (blocked u hu) else 0
  have selectedSpec (u : Nat) (hu : ¬ H u) :
      L (selected u) ∧ W (selected u) u ∧ (∀ a, W (selected u) a → H a ∨ a = u) := by
    simpa [selected, hu] using Classical.choose_spec (blocked u hu)
  -- Bounded live label prefixes ensure that every response can satisfy
  -- its prescribed label lower bound.
  have supply (j : Nat) : ∃ u, demand ≤ u ∧ ¬ H u ∧ j ≤ selected u := by
    obtain ⟨cap, hc⟩ := prefixBound L W finite j
    let u := max demand (cap+1)
    have hdu : demand ≤ u := Nat.le_max_left _ _
    have hu : ¬ H u := fun hu => Nat.not_lt_of_ge (bound u hu) (above u hdu)
    refine ⟨u, hdu, hu, Nat.le_of_not_gt (fun lt => ?_)⟩
    have sp := selectedSpec u hu
    have := hc _ lt sp.1 u sp.2.1
    have := Nat.le_max_right demand (cap+1)
    omega
  let row (j : Nat) := Classical.choose (supply j)
  have rowSpec (j : Nat) := Classical.choose_spec (supply j)
  let out (j : Nat) := selected (row j)
  have outHigh (j : Nat) : j ≤ out j := (rowSpec j).2.2
  have outSpec (j : Nat) := selectedSpec (row j) (rowSpec j).2.1
  obtain ⟨j, a, ha, wa, cert⟩ := rev demand out (fun j => ⟨outHigh j, (outSpec j).1⟩)
  have high : b < a := above a ha
  have must (l : Nat) (wl : W (out l) a) : row l = a :=
    (((outSpec l).2.2 a wl).resolve_left
      (fun h => Nat.not_lt_of_ge (bound a h) high)).symm
  have eqRow := must j wa
  refine ⟨out j, a, Nat.le_trans (Nat.le_max_left _ _) ha, (outSpec j).1, wa, cert ?_, ?_⟩
  · intro l wl
    have same : row l = row j := (must l wl).trans eqRow.symm
    exact congrArg selected same
  · intro u wu
    rcases (outSpec j).2.2 u wu with h | eq
    · exact Nat.le_trans (bound u h) (Nat.le_of_lt high)
    · exact Nat.le_of_eq (eq.trans eqRow)

end QP4.Sparse.Maximal

namespace QP4.Sparse.Marker

/-- Combine the checked marker construction with the paper's maximal-set
    selection argument. -/
theorem noScannedReductionMaximal {test : Test} {g : Gen} {c : Cert}
    (scan : Scanner test g c)
    (sound : ∀ k n b, Live test g k → c k n b → Tail (x test) n b)
    (fwd : Forward (Live test g) (Mandatory g))
    (rev : Reverse (Live test g) (Mandatory g) (HasCert c)) : False := by
  have quiet := finiteInjury _ _ _ rev (act test) (once test) (persists scan)
  obtain ⟨k, n, _, live, _, cert, cap⟩ :=
    Maximal.certificatesAtMaximalRows _ _ _ recordsBounded fwd rev 0
  obtain ⟨s, action⟩ := detected scan quiet k n live cert cap
  exact excludes scan sound quiet n k s action live

/-- No semantic open trace system can have both witness conversion properties,
    using the maximal-set proof of the certificate lemma. -/
theorem noOpenTracesMaximal (tr : Traces) : False :=
  noScannedReductionMaximal (semanticScanner tr)
    (soundOf tr _ (matrixFull _)) (forwardOf tr _ (matrixFull _))
    (reverseOf tr _ (matrixFull _))

/-- The full-space witness separation via the paper's maximal-set argument. -/
theorem ife_not_le_ii_maximal (Y : Success) : ¬ Nonempty (Converters Y) := by
  rintro ⟨cv⟩
  exact noOpenTracesMaximal (toTraces cv)

end QP4.Sparse.Marker
