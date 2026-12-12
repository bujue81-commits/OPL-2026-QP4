import CutoffSeparation

/-!
Paper Proposition 3.5. The source is restricted to the zero matrix and
matrices with one spike (block, coordinate, excluded answer, late time).
In the bound case its height is the excluded answer plus one. In the
choice case the spike destroys that exact choice. The target label has a
dummy second component for FIA, and a monotone inner cutoff for FIFA.
-/
namespace QP4.LastGaps
open FreeCoordinates

inductive Kind where | bound | choice

def Survive : Kind → Nat → Nat → Prop
  | .bound, b, v => b < v
  | .choice, b, v => v ≠ b

abbrev X := Option (Nat × Nat × Nat × Nat)
abbrev W := Nat × (Nat → Baire)
abbrev Label := Nat × Nat
abbrev A := Nat × (Nat → Nat → Label)
abbrev Test := X → Nat → Label → Prop

def Valid (c : Kind) : X → W → Prop
  | none, _ => True
  | some (n,m,b,_), w => n < w.1 ∨ Survive c b (w.2 n m)

def Good (P : Test) (x : X) (a : A) :=
  ∀ j, a.1 ≤ j → ∀ d, d ≤ (a.2 j d).1 ∧ P x j (a.2 j d)

def Covers (c : Kind) (l h : Label) := l.1 = h.1 ∧ (c = .choice → l.2 ≤ h.2)

def Approx {B : Type} (u v : Nat × (Nat → Nat → B)) (N : Nat) :=
  u.1 = v.1 ∧ ∀ j d, j < N → d < N → u.2 j d = v.2 j d

/-- Only finite use at the origin is needed. Conditions for fixed witnesses
and late spikes are stated separately from continuity in the witness. -/
structure Local (c : Kind) (P : Test) where
  U : X → W → A
  V : X → A → W
  up : ∀ x j l h, Covers c l h → P x j l → P x j h
  goodU : ∀ x w, Valid c x w → Good P x (U x w)
  goodV : ∀ x a, Good P x a → Valid c x (V x a)
  useU : ∀ w L, ∃ N, ∀ v, Approx w v N → Approx (U none w) (U none v) L
  useV : ∀ a, Good P none a → ∀ L, ∃ N, ∀ v, Good P none v →
    Approx a v N → Approx (V none a) (V none v) L
  saveU : ∀ w L n m b, ∃ N, ∀ t, N ≤ t → Valid c (some (n,m,b,t)) w →
    Approx (U none w) (U (some (n,m,b,t)) w) L
  saveV : ∀ a, Good P none a → ∀ L n m b, ∃ N, ∀ t, N ≤ t →
    ∀ v, Good P (some (n,m,b,t)) v → Approx a v N →
    Approx (V none a) (V (some (n,m,b,t)) v) L

def base (s : Nat) : W := (s,fun _ _ => 0)
def vary (n : Nat) (g : Baire) : W := (0,fun i => if i = n then g else fun _ => 0)
def free (B i : Nat) := B ≤ i
def zero : Baire := fun _ => 0

theorem matchBase (n B : Nat) {g : Baire} (hg : InCylinder (free B) zero g) :
    Approx (base 0) (vary n g) B := by
  refine ⟨rfl,?_⟩
  intro j i _ hi
  by_cases e : j = n
  · have h := hg i (Nat.not_le_of_lt hi)
    simp [base,vary,e,h,zero]
  · simp [base,vary,e]

theorem matchVar (n B : Nat) {g h : Baire} (ha : Agree g h B) :
    Approx (vary n g) (vary n h) B := by
  refine ⟨rfl,?_⟩
  intro j i _ hi
  by_cases e : j = n <;> simp [vary,e,ha i hi]

theorem survivor (c : Kind) (n m b : Nat) (g : Baire) (h : Survive c b (g m)) :
    ∀ t, Valid c (some (n,m,b,t)) (vary n g) := by
  intro _
  right
  simpa [vary] using h

variable {c : Kind} {P : Test} (r : Local c P)

/-- For each prospective answer b, a generator survives and supplies the label. -/
def Robust (n m j : Nat) (l : Label) : Prop :=
  ∀ b, ∃ w d, (∀ t, Valid c (some (n,m,b,t)) w) ∧
    (r.U none w).1 ≤ j ∧ Covers c ((r.U none w).2 j d) l

theorem robust_valid (n m j : Nat) (l : Label) (h : Robust r n m j l) :
    P none j l := by
  obtain ⟨w,d,_,hj,hc⟩ := h 0
  exact r.up _ _ _ _ hc (r.goodU none w trivial j hj d).2

theorem robust_late (n m j b : Nat) (l : Label) (h : Robust r n m j l) :
    ∃ N, ∀ t, N ≤ t → P (some (n,m,b,t)) j l := by
  obtain ⟨w,d,hw,hj,hc⟩ := h b
  obtain ⟨N,hN⟩ := r.saveU w (j+d+1) n m b
  refine ⟨N,?_⟩
  intro t ht
  have eq := hN t ht (hw t)
  have hv := r.goodU _ w (hw t) j (eq.1 ▸ hj) d
  rw [← eq.2 j d (by omega) (by omega)] at hv
  exact r.up _ _ _ _ hc hv.2

theorem rich (n j B : Nat)
    (hc : ∀ g, InCylinder (free B) zero g → (r.U none (vary n g)).1 ≤ j) :
    ∃ N, ∀ m, N ≤ m → ∀ d, ∃ l : Label, d ≤ l.1 ∧ Robust r n m j l := by
  let T := fun (g : Baire) (u : Nat) => ((r.U none (vary n g)).2 j u).1
  have huse : FiniteUse (free B) zero T := by
    intro g _ u
    obtain ⟨N,hN⟩ := r.useU (vary n g) (j+u+1)
    exact ⟨N, fun h _ hh => congrArg Prod.fst
      ((hN _ (matchVar n N hh)).2 j u (by omega) (by omega))⟩
  have hu : UnboundedOutput (free B) zero T := by
    intro g hg d
    exact ⟨d+1,(r.goodU none _ trivial j (hc g hg) (d+1)).1⟩
  cases c with
  | bound =>
    obtain ⟨N,hN⟩ := eventualLarge _ _ _ huse hu
    refine ⟨max B N,?_⟩
    intro m hm d
    obtain ⟨k,hk,h⟩ := hN m (by omega) (show B ≤ m by omega) d
    refine ⟨(k,0),Nat.le_of_lt hk,?_⟩
    intro b
    obtain ⟨g,u,hg,hs,he⟩ := h b
    exact ⟨vary n g,u,survivor .bound n m b g hs,hc _ hg,he,by simp⟩
  | choice =>
    obtain ⟨N,hN⟩ := eventualSplit _ _ _ huse hu
    refine ⟨max B N,?_⟩
    intro m hm d
    obtain ⟨k,hk,g,h,u,v,hg,hh,ne,eg,eh⟩ := hN m (by omega) (show B ≤ m by omega) d
    let z := max ((r.U none (vary n g)).2 j u).2 ((r.U none (vary n h)).2 j v).2
    refine ⟨(k,z),Nat.le_of_lt hk,?_⟩
    intro b
    by_cases e : g m = b
    · have good : h m ≠ b := fun bad => ne (e.trans bad.symm)
      exact ⟨vary n h,v,survivor .choice n m b h good,hc _ hh,eh,fun _ => Nat.le_max_right _ _⟩
    · exact ⟨vary n g,u,survivor .choice n m b g e,hc _ hg,eg,fun _ => Nat.le_max_left _ _⟩

theorem noLocal (f : Local c P) : False := by
  classical
  let a := f.U none (base 0)
  have ha : Good P none a := f.goodU none _ trivial
  let n := (f.V none a).1
  obtain ⟨K,hK⟩ := f.useV a ha 0
  obtain ⟨B,hB⟩ := f.useU (base 0) K
  let spare := base (n+1)
  let z := f.U none spare
  have hz : Good P none z := f.goodU none _ trivial
  have early : ∃ N, ∀ m, N ≤ m → ∀ j, j < z.1 → a.1 ≤ j →
      ∀ d, ∃ l : Label, d ≤ l.1 ∧ Robust f n m j l := by
    apply Cutoff.finiteBound (fun j m => a.1 ≤ j →
      ∀ d, ∃ l : Label, d ≤ l.1 ∧ Robust f n m j l)
    intro j _
    by_cases hj : a.1 ≤ j
    · obtain ⟨N,hN⟩ := rich f n j B (by
        intro g hg
        exact Nat.le_trans (Nat.le_of_eq (hB _ (matchBase n B hg)).1.symm) hj)
      exact ⟨N,fun m hm _ => hN m hm⟩
    · exact ⟨0,fun _ _ h => (hj h).elim⟩
  obtain ⟨N,hN⟩ := early
  let m := max N B
  have fill : ∀ j d, ∃ l : Label, (j < K → d < K → l = a.2 j d) ∧
      (a.1 ≤ j → d ≤ l.1 ∧ Robust f n m j l) := by
    intro j d
    by_cases e : j < K ∧ d < K
    · refine ⟨a.2 j d,fun _ _ => rfl,?_⟩
      intro hj
      refine ⟨(ha j hj d).1,?_⟩
      intro b
      let g := fun i => if i = m then b+1 else 0
      have hg : InCylinder (free B) zero g := by
        intro i hi
        have ne : i ≠ m := fun he => hi (he.symm ▸ Nat.le_max_right N B)
        simp [g,ne,zero]
      have hs : Survive c b (g m) := by cases c <;> simp [Survive,g]
      have eq : Approx a (f.U none (vary n g)) K := hB _ (matchBase n B hg)
      refine ⟨vary n g,d,survivor c n m b g hs,eq.1 ▸ hj,?_⟩
      rw [eq.2 j d e.1 e.2]
      exact ⟨rfl,fun _ => Nat.le_refl _⟩
    have vac (l : Label) : j < K → d < K → l = a.2 j d :=
      fun u v => (e ⟨u,v⟩).elim
    by_cases hj : a.1 ≤ j
    · by_cases late : z.1 ≤ j
      · refine ⟨z.2 j d,vac _,fun _ => ⟨(hz j late d).1,?_⟩⟩
        intro b
        exact ⟨spare,d,fun _ => Or.inl (Nat.lt_succ_self n),late,rfl,
          fun _ => Nat.le_refl _⟩
      · obtain ⟨l,hl⟩ := hN m (Nat.le_max_left _ _) j (by omega) hj d
        exact ⟨l,vac _,fun _ => hl⟩
    · exact ⟨(0,0),vac _,fun h => (hj h).elim⟩
  let h : A := (a.1,fun j d => Classical.choose (fill j d))
  have hfill (j d) : (j < K → d < K → h.2 j d = a.2 j d) ∧
      (a.1 ≤ j → d ≤ (h.2 j d).1 ∧ Robust f n m j (h.2 j d)) :=
    Classical.choose_spec (fill j d)
  have hv : Good P none h := by
    intro j hj d
    have hh := (hfill j d).2 hj
    exact ⟨hh.1,robust_valid f _ _ _ _ hh.2⟩
  have hn : n = (f.V none h).1 := (hK h hv
    ⟨rfl, fun j d hj hd => ((hfill j d).1 hj hd).symm⟩).1
  let b := (f.V none h).2 n m
  obtain ⟨L,hL⟩ := f.saveV h hv (n+m+1) n m b
  let x : Nat → X := fun t => some (n,m,b,t)
  have later : ∃ M, ∀ t, M ≤ t → ∀ j, j < L → ∀ d, d < L →
      a.1 ≤ j → P (x t) j (h.2 j d) := by
    apply Cutoff.finiteBound (fun j t => ∀ d, d < L → a.1 ≤ j → P (x t) j (h.2 j d))
    intro j _
    apply Cutoff.finiteBound (fun d t => a.1 ≤ j → P (x t) j (h.2 j d))
    intro d _
    by_cases hj : a.1 ≤ j
    · obtain ⟨T,hT⟩ := robust_late f n m j b _ ((hfill j d).2 hj).2
      exact ⟨T,fun t ht _ => hT t ht⟩
    · exact ⟨0,fun _ _ h' => (hj h').elim⟩
  obtain ⟨M,hM⟩ := later
  let u := vary n (fun i => if i = m then b+1 else 0)
  have valid : ∀ t, Valid c (x t) u := by
    apply survivor
    cases c <;> simp [Survive]
  obtain ⟨J,hJ⟩ := f.saveU u 0 n m b
  let t := max J (max L M)
  have eq : a.1 = (f.U (x t) u).1 := by
    have hu : InCylinder (free B) zero (fun i => if i = m then b+1 else 0) := by
      intro i hi
      have ne : i ≠ m := fun he => hi (he.symm ▸ Nat.le_max_right N B)
      simp [ne, zero]
    exact (hB _ (matchBase n B hu)).1.trans
      (hJ t (Nat.le_max_left _ _) (valid t)).1
  let v : A := (a.1,fun j d => if j < L ∧ d < L then h.2 j d else (f.U (x t) u).2 j d)
  have gv : Good P (x t) v := by
    intro j hj d
    change a.1 ≤ j at hj
    by_cases e : j < L ∧ d < L
    · simp only [v,if_pos e]
      exact ⟨((hfill j d).2 hj).1,hM t (by unfold t; omega) j e.1 d e.2 hj⟩
    · simp only [v,if_neg e]
      exact f.goodU _ _ (valid t) j (eq ▸ hj) d
  have ev := hL t (by unfold t; omega) v gv
    ⟨rfl,fun _ _ hj hd => (if_pos (And.intro hj hd)).symm⟩
  have one : n = (f.V (x t) v).1 := hn.trans ev.1
  have two : b = (f.V (x t) v).2 n m := ev.2 n m (by omega) (by omega)
  have bad := f.goodV _ _ gv
  change n < (f.V (x t) v).1 ∨ Survive c b ((f.V (x t) v).2 n m) at bad
  rw [← two, ← one] at bad
  cases c <;> simp [Survive] at bad

theorem fafa_not_fia (P : Test) : ¬ Nonempty (Local .bound P) :=
  fun h => h.elim noLocal

theorem faea_not_fifa (P : Test) : ¬ Nonempty (Local .choice P) :=
  fun h => h.elim noLocal

end QP4.LastGaps
