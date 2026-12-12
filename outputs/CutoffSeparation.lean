import FreeCoordinates

/-!
Proposition 4.5. A finite change of a target cutoff creates only finitely
many open requirements. We preserve these by continuity of the instance map.
Only the all-positive input and one truncated stream at a time are used.
-/
namespace QP4.Cutoff
open FreeCoordinates

def AFI (x : Matrix) (g : Baire) : Prop :=
  ∀ n i, g n ≤ i → ∀ b, ∃ t, b ≤ t ∧ x n i t = true

def Hit (y : Matrix) (k i : Nat) := ∃ t, y k i t = true

def Tail : TailTest := fun y k b => ∀ i, b ≤ i → Hit y k i

def full : Matrix := fun _ _ _ => true

def truncate (n s t : Nat) : Matrix :=
  fun a i u => decide (a ≠ n ∨ i ≠ s ∨ u < t)

def Domain (x : Matrix) : Prop :=
  x = full ∨ ∃ n s t, x = truncate n s t

structure Conversion where
  eta : Matrix → Matrix
  U : Matrix → Baire → Selector
  V : Matrix → Selector → Baire
  openHit : ∀ k i, Hit (eta full) k i → ∃ N, ∀ x, Domain x →
    MatrixAgree full x N → Hit (eta x) k i
  forward : ∀ x g, Domain x → AFI x g → SelectionValid Tail (eta x) (U x g)
  backward : ∀ x h, Domain x → SelectionValid Tail (eta x) h → AFI x (V x h)
  useU : ∀ g d, ∃ N, ∀ x g', Domain x → AFI x g' →
    MatrixAgree full x N → Agree g g' N → U full g d = U x g' d
  useV : ∀ h n, SelectionValid Tail (eta full) h → ∃ N, ∀ x h', Domain x →
    SelectionValid Tail (eta x) h' → MatrixAgree full x N → SelectorAgree h h' N →
    V full h n = V x h' n

theorem finiteBound (P : Nat → Nat → Prop) (l : Nat)
    (h : ∀ i, i < l → ∃ M, ∀ t, M ≤ t → P i t) :
    ∃ M, ∀ t, M ≤ t → ∀ i, i < l → P i t := by
  induction l with
  | zero => exact ⟨0,fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ l ih =>
    obtain ⟨m,hm⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨n,hn⟩ := h l (by omega)
    refine ⟨max m n, ?_⟩
    intro t ht i hi
    by_cases e : i = l
    · subst i; exact hn t (by omega)
    · exact hm t (by omega) i (by omega)

theorem truncDomain (n s t : Nat) : Domain (truncate n s t) := .inr ⟨n,s,t,rfl⟩

theorem truncAgree (n s N t : Nat) (ht : N ≤ t) :
    MatrixAgree full (truncate n s t) N := by
  intro a i u _ _ hu
  simp [full, truncate, show u < t by omega]

theorem survives {g : Baire} {n s : Nat} (h : s < g n) (t : Nat) :
    AFI (truncate n s t) g := by
  intro a i hi b
  refine ⟨b, Nat.le_refl _, ?_⟩
  by_cases e : a = n
  · subst a; simp [truncate, show i ≠ s by omega]
  · simp [truncate,e]

theorem allValid (g : Baire) : AFI full g :=
  fun _ _ _ b => ⟨b,Nat.le_refl _,rfl⟩

abbrev Rich (R : Conversion) (n k : Nat) :=
  Large (fun _ => True) (fun _ => 0) (fun g d => (R.U full g d).1) n k

/-- A rich label keeps every old valid cutoff under a sufficiently late
truncation. There is no need to compute or even select the least cutoff. -/
theorem keeps (R : Conversion) (n s k b : Nat)
    (hk : Rich R n k) (hb : Tail (R.eta full) k b) :
    ∃ N, ∀ t, N ≤ t → Tail (R.eta (truncate n s t)) k b := by
  obtain ⟨g,d,_,hg,he⟩ := hk s
  obtain ⟨M,hM⟩ := R.useU g d
  let c := (R.U full g d).2
  have patch : ∃ N, ∀ t, N ≤ t → ∀ i, i < c →
      (b ≤ i → Hit (R.eta (truncate n s t)) k i) := by
    apply finiteBound (fun i t => b ≤ i → Hit (R.eta (truncate n s t)) k i)
    intro i _
    by_cases h : b ≤ i
    · obtain ⟨N,hN⟩ := R.openHit k i (hb i h)
      exact ⟨N,fun t ht _ => hN _ (truncDomain n s t) (truncAgree n s N t ht)⟩
    · exact ⟨0,fun _ _ h' => (h h').elim⟩
  obtain ⟨N,hN⟩ := patch
  refine ⟨max M N, ?_⟩
  intro t ht i hi
  by_cases hl : i < c
  · exact hN t (by omega) i hl hi
  have hp := hM _ g (truncDomain n s t) (survives hg t)
    (truncAgree n s M t (by omega)) (fun _ _ => rfl)
  have hv := (R.forward _ _ (truncDomain n s t) (survives hg t) d).2
  change (R.U full g d).1 = k at he
  rw [← hp, he] at hv
  exact hv i (Nat.le_of_not_lt hl)

theorem AFI_not_IFE : ¬ Nonempty Conversion := by
  classical
  rintro ⟨R⟩
  let T := fun (g : Baire) (d : Nat) => (R.U full g d).1
  let free : Nat → Prop := fun _ => True
  let z : Baire := fun _ => 0
  have hc : FiniteUse free z T := by
    intro g _ d
    obtain ⟨N,hN⟩ := R.useU g d
    exact ⟨N, fun g' _ hg => congrArg Prod.fst
      (hN _ g' (.inl rfl) (allValid g') (fun _ _ _ _ _ _ => rfl) hg)⟩
  have hu : UnboundedOutput free z T := by
    intro g _ b
    exact ⟨b+1, (R.forward _ g (.inl rfl) (allValid g) (b+1)).1⟩
  obtain ⟨n,hn⟩ := eventualLarge free z T hc hu
  have avail : ∀ d, ∃ p : Nat × Nat, d ≤ p.1 ∧ Rich R n p.1 ∧ Tail (R.eta full) p.1 p.2 := by
    intro d
    obtain ⟨k,hk,hr⟩ := hn n (Nat.le_refl n) trivial d
    obtain ⟨g,j,_,_,he⟩ := hr 0
    change (R.U full g j).1 = k at he
    subst k
    exact ⟨R.U full g j, Nat.le_of_lt hk, hr, (R.forward _ g (.inl rfl) (allValid g) j).2⟩
  let h : Selector := fun d => Classical.choose (avail d)
  have hh (d) : d ≤ (h d).1 ∧ Rich R n (h d).1 ∧ Tail (R.eta full) (h d).1 (h d).2 :=
    Classical.choose_spec (avail d)
  have ok : SelectionValid Tail (R.eta full) h := fun d => ⟨(hh d).1,(hh d).2.2⟩
  let s := R.V full h n
  obtain ⟨N,hN⟩ := R.useV h n ok
  obtain ⟨M,hM⟩ := finiteBound
    (fun i t => Tail (R.eta (truncate n s t)) (h i).1 (h i).2) N
    (fun i _ => keeps R n s _ _ (hh i).2.1 (hh i).2.2)
  let t := max M N
  let x := truncate n s t
  let spare : Baire := fun _ => s+1
  let h' : Selector := fun i => if i < N then h i else R.U x spare i
  have hv : SelectionValid Tail (R.eta x) h' := by
    intro i
    by_cases hi : i < N
    · simp only [h', if_pos hi]
      exact ⟨(hh i).1, hM t (Nat.le_max_left _ _) i hi⟩
    · simp only [h', if_neg hi]
      exact R.forward _ spare (truncDomain n s t) (survives (g := spare) (n := n) (Nat.lt_succ_self s) t) i
  have hs : s = R.V x h' n := hN _ _ (truncDomain n s t) hv
    (truncAgree n s N t (Nat.le_max_right _ _)) (fun _ hi => (if_pos hi).symm)
  obtain ⟨u,hu',bad⟩ := R.backward x h' (truncDomain n s t) hv n s (Nat.le_of_eq hs.symm) t
  simp [x,truncate,Nat.not_lt_of_le hu'] at bad

end QP4.Cutoff
