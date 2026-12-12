import Std

/- T104. The infinite combinatorial part of the IFE / II separation.
   L k: genuine generation; W k n: syntactically mandatory row;
   C k n: existence of a syntactic certificate with output row n.
   The final section derives the abstract hypotheses from Converters. See
   formalization.md. No decidability of L, W, C or of a bound is used. -/
namespace QP4.Sparse

def UniqueHigh (W : Nat → Nat → Prop) (d k n : Nat) : Prop :=
  d ≤ n ∧ W k n ∧ ∀ m, d ≤ m → W k m → m = n

def Reverse (L : Nat → Prop) (W C : Nat → Nat → Prop) : Prop :=
  ∀ (d : Nat) (h : Nat → Nat), (∀ i, i ≤ h i ∧ L (h i)) →
    ∃ i n, d ≤ n ∧ W (h i) n ∧
      ((∀ j, W (h j) n → h j = h i) → C (h i) n)

def Forward (L : Nat → Prop) (W : Nat → Nat → Prop) : Prop :=
  ∀ r : Nat → Nat, (∀ i, r i < r (i+1)) →
    ∀ j, ∃ k, j ≤ k ∧ L k ∧ ∀ n, W k n → ∃ i, r i = n

theorem prefixBound (L : Nat → Prop) (W : Nat → Nat → Prop)
    (finite : ∀ k, L k → ∃ b, ∀ n, W k n → n ≤ b) (j : Nat) :
    ∃ b, ∀ k, k < j → L k → ∀ n, W k n → n ≤ b := by
  induction j with
  | zero => exact ⟨0, fun k lt => False.elim (Nat.not_lt_zero k lt)⟩
  | succ j ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases hj : L j
    · obtain ⟨c, hc⟩ := finite j hj
      refine ⟨max b c, ?_⟩
      intro k lt live n hn
      by_cases eq : k = j
      · subst k
        exact Nat.le_trans (hc n hn) (Nat.le_max_right _ _)
      · exact Nat.le_trans (hb k (by omega) live n hn) (Nat.le_max_left _ _)
    · refine ⟨b, ?_⟩
      intro k lt live
      have ne : k ≠ j := fun eq => hj (eq ▸ live)
      exact hb k (by omega) live

theorem increasing {r : Nat → Nat} (step : ∀ i, r i < r (i+1))
    {i j : Nat} (lt : i < j) : r i < r j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst j
      exact step i
    · exact Nat.lt_trans (ih (by omega)) (step j)

theorem highBound (L : Nat → Prop) (W C : Nat → Nat → Prop)
    (finite : ∀ k, L k → ∃ b, ∀ n, W k n → n ≤ b)
    (rev : Reverse L W C)
    (escape : ∀ k n, L k → C k n → ∃ m, n < m ∧ W k m) (d : Nat) :
    ∃ b, ∀ k n, L k → UniqueHigh W d k n → n ≤ b := by
  classical
  apply Classical.byContradiction
  intro noBound
  have large : ∀ t : Nat, ∃ k n, t ≤ k ∧ t ≤ n ∧ L k ∧ UniqueHigh W d k n := by
    intro t
    obtain ⟨b, hb⟩ := prefixBound L W finite t
    apply Classical.byContradiction
    intro miss
    apply noBound
    refine ⟨max t b, ?_⟩
    intro k n live one
    by_cases low : k < t
    · exact Nat.le_trans (hb k low live n one.2.1) (Nat.le_max_right _ _)
    · have below : n < t := Nat.lt_of_not_ge (fun ge =>
        miss ⟨k, n, Nat.le_of_not_lt low, ge, live, one⟩)
      omega
  let k := fun t => Classical.choose (large t)
  let n := fun t => Classical.choose (Classical.choose_spec (large t))
  have spec (t : Nat) : t ≤ k t ∧ t ≤ n t ∧ L (k t) ∧ UniqueHigh W d (k t) (n t) :=
    Classical.choose_spec (Classical.choose_spec (large t))
  let v : Nat → Nat := Nat.rec 0 (fun _ a => n a + 1)
  have next (i : Nat) : v (i+1) = n (v i) + 1 := rfl
  have above (i : Nat) : i ≤ v i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [next]
      exact Nat.succ_le_succ (Nat.le_trans ih (spec (v i)).2.1)
  have step (i : Nat) : n (v i) < n (v (i+1)) := by
    have h := (spec (v (i+1))).2.1
    rw [next] at h
    exact h
  obtain ⟨i, a, da, wa, certify⟩ := rev d (fun j => k (v j))
    (fun j => ⟨Nat.le_trans (above j) (spec (v j)).1, (spec (v j)).2.2.1⟩)
  have only (j : Nat) (wj : W (k (v j)) a) : a = n (v j) :=
    (spec (v j)).2.2.2.2.2 a da wj
  have ai := only i wa
  have cert : C (k (v i)) a := by
    apply certify
    intro j wj
    have aj := only j wj
    have same : j = i := by
      by_cases left : j < i
      · have h := increasing (r := fun p => n (v p)) step left
        change n (v j) < n (v i) at h
        omega
      by_cases right : i < j
      · have h := increasing (r := fun p => n (v p)) step right
        change n (v i) < n (v j) at h
        omega
      omega
    rw [same]
  obtain ⟨m, gt, wm⟩ := escape _ _ (spec (v i)).2.2.1 cert
  have ma := (spec (v i)).2.2.2.2.2 m (by omega) wm
  omega

theorem sparseContradiction (L : Nat → Prop) (W C : Nat → Nat → Prop)
    (finite : ∀ k, L k → ∃ b, ∀ n, W k n → n ≤ b)
    (fwd : Forward L W) (rev : Reverse L W C)
    (escape : ∀ k n, L k → C k n → ∃ m, n < m ∧ W k m) : False := by
  classical
  have bounds := highBound L W C finite rev escape
  let b := fun d => Classical.choose (bounds d)
  let r : Nat → Nat := Nat.rec (b 0 + 1) (fun _ a => max a (b (a+1)) + 1)
  have next (i : Nat) : r (i+1) = max (r i) (b (r i+1)) + 1 := rfl
  have step (i : Nat) : r i < r (i+1) := by rw [next]; omega
  have above (i : Nat) : i ≤ r i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (step i)
  have supply := fwd r step
  let h := fun i => Classical.choose (supply i)
  have spec (i : Nat) :
      i ≤ h i ∧ L (h i) ∧ ∀ n, W (h i) n → ∃ j, r j = n :=
    Classical.choose_spec (supply i)
  obtain ⟨i, a, _, wa, _⟩ := rev 0 h (fun i => ⟨(spec i).1, (spec i).2.1⟩)
  have live := (spec i).2.1
  obtain ⟨cap, bounded⟩ := finite (h i) live
  have largest : ∀ t : Nat, a ≤ t → (∀ n, W (h i) n → n ≤ t) →
      ∃ m, W (h i) m ∧ ∀ n, W (h i) n → n ≤ m := by
    intro t
    induction t with
    | zero => exact fun _ top => ⟨0, by have := top a wa; rwa [show 0 = a by omega], top⟩
    | succ t ih =>
      intro _ top
      by_cases last : W (h i) (t+1)
      · exact ⟨t+1, last, top⟩
      · have cut (n : Nat) (wn : W (h i) n) : n ≤ t := by
          have := top n wn
          have ne : n ≠ t+1 := fun eq => last (eq ▸ wn)
          omega
        exact ih (cut a wa) cut
  obtain ⟨m, wm, greatest⟩ := largest cap (bounded a wa) bounded
  obtain ⟨j, rj⟩ := (spec i).2.2 m wm
  have split : ∃ d, d ≤ m ∧ b d < m ∧ ∀ p, p < j → r p < d := by
    cases j with
    | zero =>
      have start : r 0 = b 0 + 1 := rfl
      exact ⟨0, Nat.zero_le _, by omega, fun p lt => False.elim (Nat.not_lt_zero p lt)⟩
    | succ j =>
      have recEq := next j
      refine ⟨r j + 1, by omega, by omega, ?_⟩
      intro p lt
      by_cases same : p = j
      · subst p; omega
      · have := increasing step (i := p) (j := j) (by omega)
        omega
  obtain ⟨d, dm, gap, earlier⟩ := split
  have one : UniqueHigh W d (h i) m := by
    refine ⟨dm, wm, ?_⟩
    intro n dn wn
    obtain ⟨p, rp⟩ := (spec i).2.2 n wn
    have nm := greatest n wn
    by_cases before : p < j
    · have := earlier p before
      omega
    by_cases after : j < p
    · have := increasing step after
      omega
    have same : p = j := by omega
    rw [same] at rp
    omega
  exact Nat.not_le_of_gt gap (Classical.choose_spec (bounds d) _ _ live one)

end QP4.Sparse

namespace QP4.Sparse

/-- A reverse selector cannot use an unbounded bank whose mandatory rows
    all lie below a fixed ceiling.  This is (1) in the paper. -/
theorem boundedBank (L : Nat → Prop) (W C : Nat → Nat → Prop)
    (rev : Reverse L W C) (n : Nat) :
    ∃ b, ∀ k, L k → (∀ a, W k a → a ≤ n) → k ≤ b := by
  classical
  apply Classical.byContradiction
  intro noBound
  have many (i : Nat) : ∃ k, i ≤ k ∧ L k ∧ ∀ a, W k a → a ≤ n := by
    apply Classical.byContradiction
    intro miss
    exact noBound ⟨i, fun k lk low => Nat.le_of_not_gt (fun lt =>
      miss ⟨k, Nat.le_of_lt lt, lk, low⟩)⟩
  let h := fun i => Classical.choose (many i)
  have spec (i : Nat) : i ≤ h i ∧ L (h i) ∧ ∀ a, W (h i) a → a ≤ n :=
    Classical.choose_spec (many i)
  obtain ⟨i, a, high, wa, _⟩ :=
    rev (n+1) h (fun i => ⟨(spec i).1, (spec i).2.1⟩)
  exact Nat.not_lt_of_ge ((spec i).2.2 a wa) high

/-- act n k s records an action for row n and label k at stage s. -/
def Quiet (act : Nat → Nat → Nat → Prop) (n s : Nat) : Prop :=
  ∀ k t, s ≤ t → ¬ act n k t

theorem quietPrefix (act : Nat → Nat → Nat → Prop) (n : Nat)
    (each : ∀ i, i < n → ∃ s, Quiet act i s) :
    ∃ s, ∀ i, i < n → Quiet act i s := by
  induction n with
  | zero => exact ⟨0, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih (fun i hi => each i (by omega))
    obtain ⟨t, ht⟩ := each n (by omega)
    refine ⟨max s t, ?_⟩
    intro i lt k u bound
    by_cases eq : i = n
    · subst i
      exact ht k u (by omega)
    · exact hs i (by omega) k u (by omega)

/-- A finite pool of labels runs out if no pair can act twice. -/
theorem exhaustPool (act : Nat → Nat → Nat → Prop) (n : Nat)
    (once : ∀ k s t, act n k s → act n k t → s = t) (m : Nat) :
    ∃ t, ∀ k, k < m → ∀ s, t ≤ s → ¬ act n k s := by
  induction m with
  | zero => exact ⟨0, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    by_cases used : ∃ u, act n m u
    · obtain ⟨u, hu⟩ := used
      refine ⟨max t (u+1), ?_⟩
      intro k lt s ge hs
      by_cases eq : k = m
      · subst k
        have := once m u s hu hs
        omega
      · exact ht k (by omega) s (by omega) hs
    · refine ⟨t, ?_⟩
      intro k lt s ge hs
      by_cases eq : k = m
      · subst k
        exact used ⟨s, hs⟩
      · exact ht k (by omega) s ge hs

/-- Abstract finite injury.  The hypothesis "persist" is supplied by the
    raw matrix construction: if n acts cofinally after all smaller rows
    settle, every row at or above n is full in the limit. -/
theorem finiteInjury (L : Nat → Prop) (W C : Nat → Nat → Prop)
    (rev : Reverse L W C) (act : Nat → Nat → Nat → Prop)
    (once : ∀ n k s t, act n k s → act n k t → s = t)
    (persist : ∀ n s, (∀ i, i < n → Quiet act i s) →
      (¬ ∃ t, Quiet act n t) →
      ∀ k u, s ≤ u → act n k u → L k ∧ ∀ a, W k a → a ≤ n) :
    ∀ n, ∃ t, Quiet act n t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨s, settled⟩ := quietPrefix act n ih
    apply Classical.byContradiction
    intro often
    obtain ⟨b, bounded⟩ := boundedBank L W C rev n
    obtain ⟨v, exhausted⟩ := exhaustPool act n (once n) (b+1)
    apply often
    refine ⟨max s v, ?_⟩
    intro k u hu action
    obtain ⟨live, small⟩ := persist n s settled often k u (by omega) action
    have := bounded k live small
    exact exhausted k (by omega) u (by omega) action

/-- Combine finite injury and thinning.  "eventual" expresses detection of
    a finite bad packet once lower markers settle.  "killed" expresses the
    preservation of its syntactic certificate and the invalidated cutoff. -/
theorem noTraceSystem (L : Nat → Prop) (W C : Nat → Nat → Prop)
    (finite : ∀ k, L k → ∃ b, ∀ n, W k n → n ≤ b)
    (fwd : Forward L W) (rev : Reverse L W C)
    (act : Nat → Nat → Nat → Prop)
    (once : ∀ n k s t, act n k s → act n k t → s = t)
    (persist : ∀ n s, (∀ i, i < n → Quiet act i s) →
      (¬ ∃ t, Quiet act n t) →
      ∀ k u, s ≤ u → act n k u → L k ∧ ∀ a, W k a → a ≤ n)
    (eventual : (∀ n, ∃ t, Quiet act n t) → ∀ k n, L k → C k n →
      (∀ a, W k a → a ≤ n) → ∃ s, act n k s)
    (killed : (∀ n, ∃ t, Quiet act n t) → ∀ n k s, act n k s → ¬ L k) :
    False := by
  have quiet := finiteInjury L W C rev act once persist
  apply sparseContradiction L W C finite fwd rev
  intro k n live cert
  apply Classical.byContradiction
  intro noHigh
  obtain ⟨s, action⟩ := eventual quiet k n live cert
    (fun a wa => Nat.le_of_not_gt (fun gt => noHigh ⟨a, gt, wa⟩))
  exact killed quiet n k s action live

end QP4.Sparse
namespace QP4.Sparse.Marker

abbrev Matrix := Nat → Nat → Nat → Bool
abbrev Marks := Nat → Nat
def Tail (x : Matrix) (a b : Nat) := ∀ i, b ≤ i → ∃ t, x a i t = true
def Trials (p : Marks) (n a b : Nat) := a < n → p a < b
def lower (p : Marks) (n : Nat) : Marks := fun a => if a < n then p a else 0

/-- test s x p n k scans bounded packets. p is masked above the priority n.
    Only times strictly before s may be read. -/
abbrev Test := Nat → Matrix → Marks → Nat → Nat → Bool

structure State where
  p : Marks
  raw : Matrix
  done : Nat → Nat → Bool

def fire (test : Test) (s : Nat) (z : State) (n k : Nat) : Bool :=
  decide (n ≤ s ∧ k ≤ s) && !z.done n k && test s z.raw (lower z.p n) n k

def move (test : Test) (s : Nat) (z : State) (a : Nat) : Bool :=
  (List.range (a+1)).any fun n =>
    (List.range (s+1)).any fun k => fire test s z n k

def step (test : Test) (s : Nat) (z : State) : State where
  p := fun a => if move test s z a then max s (z.p a) + 1 else z.p a
  raw := fun a i t => if t = s then decide (i ≤ s ∧ i ≠ z.p a) else z.raw a i t
  done := fun n k => z.done n k || fire test s z n k

def run (test : Test) : Nat → State :=
  Nat.rec ⟨fun _ => 0, fun _ _ _ => false, fun _ _ => false⟩ (step test)

variable (test : Test)
def p (s : Nat) := (run test s).p
def x : Matrix := fun a i t => (run test (t+1)).raw a i t
def act (n k s : Nat) := fire test s (run test s) n k = true

theorem readPast (s a i t : Nat) (lt : t < s) :
    (run test s).raw a i t = x test a i t := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases eq : t = s
    · subst t; rfl
    · change (if t = s then _ else (run test s).raw a i t) = _
      rw [if_neg eq]
      exact ih (by omega)

theorem bit (a i t : Nat) :
    x test a i t = true ↔ i ≤ t ∧ i ≠ p test t a := by
  change (if t = t then decide (i ≤ t ∧ i ≠ p test t a) else _) = true ↔ _
  simp

theorem done_iff (n k s : Nat) :
    (run test s).done n k = true ↔ ∃ u, u < s ∧ act test n k u := by
  induction s with
  | zero => simp [run]
  | succ s ih =>
    change ((run test s).done n k || fire test s (run test s) n k) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨u,h,a⟩|a)
      · exact ⟨u, by omega, a⟩
      · exact ⟨s, by omega, a⟩
    · rintro ⟨u,h,a⟩
      by_cases eq : u = s
      · exact Or.inr (eq ▸ a)
      · exact Or.inl ⟨u, by omega, a⟩

theorem fired {n k s : Nat} (a : act test n k s) :
    (n ≤ s ∧ k ≤ s) ∧ (run test s).done n k = false ∧
    test s (run test s).raw (lower (p test s) n) n k = true := by
  simpa [act, fire, p, and_assoc] using a

theorem once (n k s t : Nat) (hs : act test n k s) (ht : act test n k t) : s = t := by
  have noEarlier (u v : Nat) (a : act test n k u) (b : act test n k v) : ¬ u < v := by
    intro lt
    have done := (done_iff test n k v).mpr ⟨u,lt,a⟩
    rw [(fired test b).2.1] at done
    contradiction
  have := noEarlier s t hs ht
  have := noEarlier t s ht hs
  omega

theorem moved (a s : Nat) :
    move test s (run test s) a = true ↔ ∃ n k, n ≤ a ∧ act test n k s := by
  simp only [move, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨n, hn, k, _, hk⟩
    exact ⟨n,k,by omega,hk⟩
  · rintro ⟨n,k,hn,hk⟩
    exact ⟨n, by omega,k,Nat.lt_succ_of_le (fired test hk).1.2,hk⟩

theorem update (s a : Nat) : p test (s+1) a =
    if move test s (run test s) a then max s (p test s a) + 1 else p test s a := rfl

theorem growth (a t u : Nat) (le : t ≤ u) :
    p test t a ≤ p test u a ∧ (p test u a = p test t a ∨ t < p test u a) := by
  induction le with
  | refl => exact ⟨Nat.le_refl _, Or.inl rfl⟩
  | @step u hu ih =>
    rw [update]
    change t ≤ u at hu
    split <;> omega

def Fixed (a s : Nat) := ∀ u, s ≤ u → p test u a = p test s a

theorem stable {s n : Nat} (quiet : ∀ i, i < n → Quiet (act test) i s)
    {a : Nat} (lt : a < n) : Fixed test a s := by
  intro u le
  induction le with
  | refl => rfl
  | @step u hu ih =>
    have no : move test u (run test u) a ≠ true := by
      intro yes
      obtain ⟨i,k,hi,action⟩ := (moved test a u).mp yes
      exact quiet i (by omega) k u hu action
    rw [update, if_neg no, ih]

theorem stableTail (a s b : Nat) (fixed : Fixed test a s) :
    Tail (x test) a b ↔ p test s a < b := by
  constructor
  · intro valid
    apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨t, ht⟩ := valid _ bad
    obtain ⟨bound, ne⟩ := (bit test _ _ _).mp ht
    by_cases early : t ≤ s
    · have := growth test a t s early
      omega
    · exact ne (fixed t (by omega)).symm
  · intro before i hi
    refine ⟨max s i, (bit test _ _ _).mpr ⟨by omega, ?_⟩⟩
    rw [fixed _ (by omega)]
    omega

theorem restlessTail (n : Nat) (often : ¬ ∃ s, Quiet (act test) n s)
    (a b : Nat) (ge : n ≤ a) : Tail (x test) a b := by
  intro i _
  apply Classical.byContradiction
  intro miss
  apply often
  refine ⟨i, ?_⟩
  intro k s hi action
  have h := (moved test a s).mpr ⟨n,k,ge,action⟩
  apply miss
  refine ⟨s+1, (bit test _ _ _).mpr ⟨by omega, ?_⟩⟩
  rw [update, if_pos h]
  omega


/-- A finite record requests the cutoff pairs in a list. -/
abbrev Requests := List (Nat × Nat)
abbrev Gen := Nat → Requests → Prop
def Live (g : Gen) (k : Nat) :=
  ∃ r, g k r ∧ ∀ q ∈ r, Tail (x test) q.1 q.2

def Mandatory (g : Gen) (k a : Nat) :=
  ∀ r, g k r → a ∈ r.map Prod.fst

abbrev Cert := Nat → Nat → Nat → Prop
def HasCert (c : Cert) (k n : Nat) := ∃ b, c k n b

/-- A packet at the final raw oracle, tested against provisional marks. -/
def Packet (g : Gen) (c : Cert) (n k : Nat) (v : Marks) (b : Nat) :=
  (∃ r, g k r ∧ ∀ q ∈ r, Trials v n q.1 q.2) ∧
  c k n b ∧ ∀ a, Mandatory g k a → a ≤ n

/-- Contract of a bounded search over finite oracle traces.  In particular
    accepting a packet does not require deciding genuine generation. -/
structure Scanner (g : Gen) (c : Cert) : Prop where
  accept : ∀ s y v n k, (∀ a i t, t < s → y a i t = x test a i t) →
    test s y (lower v n) n k = true → ∃ b, b ≤ s ∧ Packet g c n k v b
  detect : ∀ v n k b, Packet g c n k v b →
    ∃ t, ∀ s, t ≤ s → ∀ y, (∀ a i u, u < s → y a i u = x test a i u) →
      test s y (lower v n) n k = true

variable {test} {g : Gen} {c : Cert}

theorem actionPacket (scan : Scanner test g c) {n k s : Nat}
    (action : act test n k s) : ∃ b, b ≤ s ∧ Packet g c n k (p test s) b :=
  scan.accept _ _ _ _ _ (readPast test s) (fired test action).2.2

theorem persists (scan : Scanner test g c) (n s : Nat)
    (quiet : ∀ i, i < n → Quiet (act test) i s)
    (often : ¬ ∃ t, Quiet (act test) n t)
    (k u : Nat) (su : s ≤ u) (action : act test n k u) :
    Live test g k ∧ ∀ a, Mandatory g k a → a ≤ n := by
  obtain ⟨_, _, ⟨r, gen, valid⟩, _, cap⟩ := actionPacket scan action
  refine ⟨⟨r, gen, ?_⟩, cap⟩
  intro q hq
  by_cases lt : q.1 < n
  · have fix := stable test quiet lt
    apply (stableTail test _ _ _ fix).mpr
    rw [← fix u su]
    exact valid q hq lt
  · exact restlessTail test n often _ _ (Nat.le_of_not_lt lt)

theorem detected (scan : Scanner test g c)
    (quiet : ∀ n, ∃ t, Quiet (act test) n t)
    (k n : Nat) (live : Live test g k) (cert : HasCert c k n)
    (cap : ∀ a, Mandatory g k a → a ≤ n) : ∃ s, act test n k s := by
  obtain ⟨t, settled⟩ := quietPrefix (act test) n (fun i _ => quiet i)
  obtain ⟨r, gen, valid⟩ := live
  obtain ⟨b, cb⟩ := cert
  have packet : Packet g c n k (p test t) b := by
    refine ⟨⟨r,gen,?_⟩,cb,cap⟩
    intro q hq lt
    exact (stableTail test _ _ _ (stable test settled lt)).mp (valid q hq)
  obtain ⟨v, ready⟩ := scan.detect _ _ _ _ packet
  let s := max (max t v) (max n k)
  have st : t ≤ s := by unfold s; omega
  have eq : lower (p test s) n = lower (p test t) n := by
    funext a
    unfold lower
    split
    · exact stable test settled (by assumption) s st
    · rfl
  by_cases done : (run test s).done n k = true
  · obtain ⟨u,_,action⟩ := (done_iff test n k s).mp done
    exact ⟨u, action⟩
  · refine ⟨s, ?_⟩
    have yes := ready s (by unfold s; omega) _ (readPast test s)
    rw [← eq] at yes
    have ns : n ≤ s := by unfold s; omega
    have ks : k ≤ s := by unfold s; omega
    simp [act, fire, done, ns, ks, show (run test s).p = p test s from rfl, yes]

theorem excludes (scan : Scanner test g c)
    (sound : ∀ k n b, Live test g k → c k n b → Tail (x test) n b)
    (quiet : ∀ n, ∃ t, Quiet (act test) n t)
    (n k s : Nat) (action : act test n k s) : ¬ Live test g k := by
  intro live
  obtain ⟨b, bs, _, cb, _⟩ := actionPacket scan action
  obtain ⟨t, settled⟩ := quietPrefix (act test) (n+1) (fun i _ => quiet i)
  have fix := stable test settled (Nat.lt_succ_self n)
  have valid := (stableTail test n t b fix).mp (sound _ _ _ live cb)
  have ge : s < t := Nat.lt_of_not_ge (fun h =>
    settled n (Nat.lt_succ_self n) k s h action)
  have bound := (growth test n (s+1) t ge).1
  rw [update, if_pos ((moved test n s).mpr ⟨n,k,Nat.le_refl _,action⟩)] at bound
  omega

theorem recordsBounded (k : Nat) (live : Live test g k) :
    ∃ b, ∀ a, Mandatory g k a → a ≤ b := by
  obtain ⟨r, gen, _⟩ := live
  refine ⟨(r.map Prod.fst).sum, ?_⟩
  intro a must
  have mem := must r gen
  generalize r.map Prod.fst = l at mem ⊢
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with eq | tail
    · omega
    · have := ih tail
      omega

/-- The priority schedule, initialized matrix, boundedness, persistence,
    detection and exclusion are derived here, rather than supplied by the caller. -/
theorem noScannedReduction (scan : Scanner test g c)
    (sound : ∀ k n b, Live test g k → c k n b → Tail (x test) n b)
    (fwd : Forward (Live test g) (Mandatory g))
    (rev : Reverse (Live test g) (Mandatory g) (HasCert c)) : False :=
  noTraceSystem _ _ _ recordsBounded fwd rev (act test) (once test)
    (persists scan) (detected scan) (excludes scan sound)

end QP4.Sparse.Marker

namespace QP4.Sparse.Marker
open Classical

def Agree (s : Nat) (x y : Matrix) := ∀ a i t, i < s → t < s → y a i t = x a i t
def Near (x : Matrix) (P : Matrix → Prop) := ∃ s, ∀ y, Agree s x y → P y

theorem both {x : Matrix} {P Q : Matrix → Prop} (hp : Near x P) (hq : Near x Q) :
    Near x (fun y => P y ∧ Q y) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  exact ⟨max s t, fun y h =>
    ⟨hs y (fun a i u hi lt => h a i u (by omega) (by omega)),
     ht y (fun a i u hi lt => h a i u (by omega) (by omega))⟩⟩

theorem listNear {x : Matrix} (l : List Nat) (P : Nat → Matrix → Prop)
    (hyp : ∀ k ∈ l, Near x (P k)) : Near x (fun y => ∀ k ∈ l, P k y) := by
  induction l with
  | nil => exact ⟨0, fun _ _ => by simp⟩
  | cons j l ih =>
    obtain ⟨s,hs⟩ := both (hyp j List.mem_cons_self)
      (ih (fun k hk => hyp k (List.mem_cons_of_mem _ hk)))
    refine ⟨s, ?_⟩
    intro y h k mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst k; exact (hs y h).1
    · exact (hs y h).2 k tail

def Full (y : Matrix) := ∀ a, ∃ b, Tail y a b
def Generated (y : Matrix) (g : Gen) (k : Nat) :=
  ∃ r, g k r ∧ ∀ q ∈ r, Tail y q.1 q.2

/-- Relations obtained by projecting halting oracle traces onto the replies
    they used.  rv records a list of target labels and a source output. -/
structure Traces where
  gen : Matrix → Gen
  rv : Matrix → List Nat → Nat → Nat → Prop
  genOpen : ∀ y k r, gen y k r → Near y (fun z => gen z k r)
  rvOpen : ∀ y l n b, rv y l n b → Near y (fun z => rv z l n b)
  forward : ∀ y, Full y → ∀ w : Nat → Nat × Nat,
    (∀ j, j ≤ (w j).1 ∧ Tail y (w j).1 (w j).2) →
    ∀ j, ∃ k r, j ≤ k ∧ gen y k r ∧ ∀ q ∈ r, ∃ i, w i = q
  backward : ∀ y, Full y → ∀ d (h : Nat → Nat),
    (∀ i, i ≤ h i ∧ Generated y (gen y) (h i)) →
    ∃ l n b, d ≤ n ∧ rv y l n b ∧ ∀ k ∈ l, ∃ i, h i = k
  replay : ∀ y, Full y → ∀ l n b, rv y l n b →
    (∀ k ∈ l, Generated y (gen y) k) → Tail y n b

variable (T : Traces)
def Avoid (y : Matrix) (k n : Nat) :=
  ∃ r, T.gen y k r ∧ n ∉ r.map Prod.fst

def certificate (y : Matrix) : Cert := fun k n b =>
  ∃ l, T.rv y l n b ∧ k ∈ l ∧ ∀ j ∈ l, j ≠ k → Avoid T y j n

theorem avoidNear {y : Matrix} {k n : Nat} (h : Avoid T y k n) :
    Near y (fun z => Avoid T z k n) := by
  obtain ⟨r,gen,skip⟩ := h
  obtain ⟨s,hs⟩ := T.genOpen y k r gen
  exact ⟨s, fun z hz => ⟨r,hs z hz,skip⟩⟩

theorem certNear {y : Matrix} {k n b : Nat} (h : certificate T y k n b) :
    Near y (fun z => certificate T z k n b) := by
  obtain ⟨l,rv,mem,avoid⟩ := h
  have aux := listNear (x := y) l (fun j z => j ≠ k → Avoid T z j n) (by
    intro j hj
    by_cases eq : j = k
    · exact ⟨0,fun _ _ ne => False.elim (ne eq)⟩
    · obtain ⟨s,hs⟩ := avoidNear T (avoid j hj eq)
      exact ⟨s,fun z hz _ => hs z hz⟩)
  obtain ⟨s,hs⟩ := both (T.rvOpen y l n b rv) aux
  exact ⟨s,fun z hz => ⟨l,(hs z hz).1,mem,(hs z hz).2⟩⟩

theorem packetNear {y : Matrix} {n k b : Nat} {v : Marks}
    (pkt : Packet (T.gen y) (certificate T y) n k v b) :
    Near y (fun z => Packet (T.gen z) (certificate T z) n k v b) := by
  obtain ⟨⟨r,gen,valid⟩,cert,cap⟩ := pkt
  have aux := listNear (x := y) (r.map Prod.fst)
    (fun a z => n < a → Avoid T z k a) (by
      intro a _
      by_cases high : n < a
      · have avoid : Avoid T y k a := by
          apply Classical.byContradiction
          intro miss
          exact Nat.not_le_of_gt high (cap a (fun u hu =>
            Classical.byContradiction (fun skip => miss ⟨u,hu,skip⟩)))
        obtain ⟨s,hs⟩ := avoidNear T avoid
        exact ⟨s,fun z hz _ => hs z hz⟩
      · exact ⟨0,fun _ _ gt => False.elim (high gt)⟩)
  obtain ⟨s,hs⟩ := both (T.genOpen y k r gen) (both (certNear T cert) aux)
  refine ⟨s, ?_⟩
  intro z hz
  obtain ⟨gz,cz,az⟩ := hs z hz
  refine ⟨⟨r,gz,valid⟩,cz,?_⟩
  intro a must
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨u,gu,skip⟩ := az a (must r gz) gt
  exact skip (must u gu)

/-- Semantic bounded-prefix test for the full Baire-space theorem.
    The effective packet enumerator is separate. -/
noncomputable def semantic : Test := fun s y v n k =>
  decide (∃ b, b ≤ s ∧ ∀ z, Agree s y z → Packet (T.gen z) (certificate T z) n k v b)

theorem mask (v : Marks) (n k b : Nat) (g : Gen) (c : Cert) :
    Packet g c n k (lower v n) b ↔ Packet g c n k v b := by
  have e : Trials (lower v n) n = Trials v n := by
    funext a d
    by_cases lt : a < n <;> simp [Trials, lower, lt]
  simp [Packet,e]

theorem semanticScanner :
    Scanner (semantic T) (T.gen (x (semantic T))) (certificate T (x (semantic T))) := by
  constructor
  · intro s y v n k h accepted
    obtain ⟨b,bs,all⟩ := of_decide_eq_true accepted
    exact ⟨b,bs,(mask v n k b _ _).mp (all _ (fun a i t _ lt => (h a i t lt).symm))⟩
  · intro v n k b pkt
    obtain ⟨t,ht⟩ := packetNear T pkt
    refine ⟨max t b, ?_⟩
    intro s ge y h
    apply decide_eq_true
    refine ⟨b,by omega,?_⟩
    intro z hz
    apply (mask v n k b _ _).mpr
    exact ht z (fun a i u hi lt => (hz a i u (by omega) (by omega)).trans (h a i u (by omega)))

theorem matrixFull (test : Test) : Full (x test) := by
  intro a
  by_cases fixed : ∃ s, Fixed test a s
  · obtain ⟨s,hs⟩ := fixed
    exact ⟨p test s a + 1, (stableTail test a s _ hs).mpr (by omega)⟩
  · refine ⟨0, ?_⟩
    intro i _
    apply Classical.byContradiction
    intro missing
    have eq (u : Nat) (ge : i ≤ u) : i = p test u a := by
      apply Classical.byContradiction
      intro ne
      exact missing ⟨u,(bit test _ _ _).mpr ⟨ge,ne⟩⟩
    exact fixed ⟨i,fun u ge => (eq u ge).symm.trans (eq i (by omega))⟩

theorem forwardOf (y : Matrix) (full : Full y) :
    Forward (Generated y (T.gen y)) (Mandatory (T.gen y)) := by
  intro r stepR j
  have ge (i : Nat) : i ≤ r i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (stepR i)
  let w := fun i => (r i, Classical.choose (full (r i)))
  obtain ⟨k,u,high,gen,fromW⟩ := T.forward y full w
    (fun i => ⟨ge i, Classical.choose_spec (full (r i))⟩) j
  refine ⟨k,high,⟨u,gen,?_⟩,?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := fromW q hq
    exact Classical.choose_spec (full (r i))
  · intro n must
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (must u gen)
    obtain ⟨i,rfl⟩ := fromW q hq
    exact ⟨i,eq⟩

theorem soundOf (y : Matrix) (full : Full y) (k n b : Nat)
    (live : Generated y (T.gen y) k) (cert : certificate T y k n b) : Tail y n b := by
  obtain ⟨r,gen,valid⟩ := live
  obtain ⟨l,rv,_,avoid⟩ := cert
  have aux := listNear (x := y) l (fun j w => j = k ∨ Avoid T w j n) (by
    intro j hj
    by_cases eq : j = k
    · exact ⟨0,fun _ _ => Or.inl eq⟩
    · obtain ⟨s,hs⟩ := avoidNear T (avoid j hj eq)
      exact ⟨s,fun z hz => Or.inr (hs z hz)⟩)
  obtain ⟨s,hs⟩ := both (T.rvOpen y l n b rv) (both (T.genOpen y k r gen) aux)
  let z : Matrix := fun a i t => if a = n ∨ t < s then y a i t else true
  have same : Agree s y z := fun a i t _ lt => by simp [z,lt]
  have off (a : Nat) (ne : a ≠ n) (c : Nat) : Tail z a c :=
    fun i _ => ⟨s,by simp [z,ne]⟩
  have keep (c : Nat) : Tail z n c ↔ Tail y n c := by simp [Tail,z]
  have fullZ : Full z := by
    intro a
    by_cases eq : a = n
    · subst a
      obtain ⟨c,hc⟩ := full n
      exact ⟨c,(keep c).mpr hc⟩
    · exact ⟨0,off a eq 0⟩
  obtain ⟨rz,gz,az⟩ := hs z same
  apply (keep b).mp
  apply T.replay z fullZ l n b rz
  intro j hj
  rcases az j hj with eq | ⟨u,gu,skip⟩
  · subst j
    refine ⟨r,gz,?_⟩
    intro q hq
    have ok := valid q hq
    by_cases e : q.1 = n
    · rw [e] at ok ⊢; exact (keep _).mpr ok
    · exact off _ e _
  · exact ⟨u,gu,fun q hq => off _ (fun e => skip (List.mem_map.mpr ⟨q,hq,e⟩)) _⟩

theorem reverseOf (y : Matrix) (full : Full y) :
    Reverse (Generated y (T.gen y)) (Mandatory (T.gen y)) (HasCert (certificate T y)) := by
  intro d h legal
  obtain ⟨l,n,b,high,rv,used⟩ := T.backward y full d h legal
  have need : ∃ k ∈ l, Mandatory (T.gen y) k n := by
    apply Classical.byContradiction
    intro miss
    have aux := listNear (x := y) l (fun j w => Avoid T w j n) (by
      intro j hj
      apply avoidNear
      apply Classical.byContradiction
      intro no
      exact miss ⟨j,hj,fun u gu => Classical.byContradiction (fun skip => no ⟨u,gu,skip⟩)⟩)
    obtain ⟨s,hs⟩ := both (T.rvOpen y l n b rv) aux
    let hole := max s b
    let z : Matrix := fun a i t =>
      if a = n ∧ i = hole then false else if t < s then y a i t else true
    have same : Agree s y z := by
      intro a i t hi ht
      have diff : i ≠ hole := by unfold hole; omega
      simp [z,diff,ht]
    have off (a : Nat) (ne : a ≠ n) (c : Nat) : Tail z a c :=
      fun i _ => ⟨s,by simp [z,ne]⟩
    have fullZ : Full z := by
      intro a
      refine ⟨hole+1, ?_⟩
      intro i hi
      have diff : i ≠ hole := by omega
      exact ⟨s,by simp [z,diff]⟩
    obtain ⟨rz,az⟩ := hs z same
    have valid : Tail z n b := by
      apply T.replay z fullZ l n b rz
      intro j hj
      obtain ⟨u,gu,skip⟩ := az j hj
      exact ⟨u,gu,fun q hq => off _ (fun e => skip (List.mem_map.mpr ⟨q,hq,e⟩)) _⟩
    obtain ⟨t,hit⟩ := valid hole (Nat.le_max_right _ _)
    simp [z] at hit
  obtain ⟨k,hk,must⟩ := need
  obtain ⟨i,eq⟩ := used k hk
  refine ⟨i,n,high,eq.symm ▸ must,?_⟩
  intro unique
  refine ⟨b,l,rv,eq.symm ▸ hk,?_⟩
  intro j hj diff
  obtain ⟨u,eu⟩ := used j hj
  apply Classical.byContradiction
  intro no
  have m : Mandatory (T.gen y) j n :=
    fun v gv => Classical.byContradiction (fun skip => no ⟨v,gv,skip⟩)
  exact diff (eu.symm.trans (unique u (eu.symm ▸ m)))

/-- No system of open forward and backward finite traces with the indicated
    coverage and replay properties exists on all full Boolean matrices. -/
theorem noOpenTraces (tr : Traces) : False :=
  noScannedReduction (semanticScanner tr)
    (soundOf tr _ (matrixFull _)) (forwardOf tr _ (matrixFull _))
    (reverseOf tr _ (matrixFull _))

end QP4.Sparse.Marker

namespace QP4.Sparse.Marker
open Classical

abbrev Source := Nat → Nat × Nat
abbrev Target := Nat → Nat
abbrev Success := Matrix → Nat → Prop
def WitnessIFE (y : Matrix) (w : Source) :=
  ∀ j, j ≤ (w j).1 ∧ Tail y (w j).1 (w j).2
def WitnessII (Y : Success) (y : Matrix) (h : Target) :=
  ∀ j, j ≤ h j ∧ Y y (h j)

/-- A necessary locality condition for Type-2 realizers on their legal
    domain. Agreement on the entire row dimension is allowed, so each
    ordinary finite oracle computation supplies such a bound. -/
def LocalOn {A B : Type} (legal : Matrix → (Nat → A) → Prop)
    (f : Matrix → (Nat → A) → Nat → B) :=
  ∀ y, Full y → ∀ w, legal y w → ∀ j, ∃ s,
    ∀ z, Full z → ∀ v, legal z v → Agree s y z →
      (∀ i, i < s → v i = w i) → f z v j = f y w j

structure Converters (Y : Success) where
  minus : Matrix → Source → Target
  plus : Matrix → Target → Source
  minus_ok : ∀ y, Full y → ∀ w, WitnessIFE y w → WitnessII Y y (minus y w)
  plus_ok : ∀ y, Full y → ∀ h, WitnessII Y y h → WitnessIFE y (plus y h)
  minus_local : LocalOn WitnessIFE minus
  plus_local : LocalOn (WitnessII Y) plus

theorem nearSelf {y : Matrix} {P : Matrix → Prop} (hp : Near y P) : P y := by
  obtain ⟨_,h⟩ := hp
  exact h y (fun _ _ _ _ _ => rfl)

theorem nearOpen {y : Matrix} {P : Matrix → Prop} (hp : Near y P) :
    Near y (fun z => Near z P) := by
  obtain ⟨s,h⟩ := hp
  exact ⟨s,fun z hz => ⟨s,fun w hw => h w (fun a i t hi ht =>
    (hw a i t hi ht).trans (hz a i t hi ht))⟩⟩

theorem hasSource {y : Matrix} (full : Full y) : ∃ w, WitnessIFE y w :=
  ⟨fun j => (j, Classical.choose (full j)),
    fun j => ⟨Nat.le_refl _, Classical.choose_spec (full j)⟩⟩

def sourceRule (Y : Success) (y : Matrix) (k : Nat) (r : Requests) :=
  Near y (fun z => Full z → (∀ q ∈ r, Tail z q.1 q.2) → Y z k)

def targetRule (Y : Success) (y : Matrix) (l : List Nat) (n b : Nat) :=
  Near y (fun z => Full z → (∀ k ∈ l, Y z k) → Tail z n b)

theorem generatedOK {Y : Success} {y : Matrix} (full : Full y) {k : Nat}
    (gen : Generated y (sourceRule Y y) k) : Y y k := by
  obtain ⟨_,rule,valid⟩ := gen
  exact nearSelf rule full valid

variable {Y : Success}

def toTraces (cv : Converters Y) : Traces where
  gen := sourceRule Y
  rv := targetRule Y
  genOpen := fun _ _ _ h => nearOpen h
  rvOpen := fun _ _ _ _ h => nearOpen h
  forward := by
    intro y fy w legal j
    obtain ⟨s,hs⟩ := cv.minus_local y fy w legal j
    refine ⟨cv.minus y w j, (List.range s).map w, (cv.minus_ok y fy w legal j).1,
      ⟨s,?_⟩,?_⟩
    · intro z agree fz ok
      obtain ⟨w0,h0⟩ := hasSource fz
      let v : Source := fun i => if i < s then w i else w0 i
      have good : WitnessIFE z v := by
        intro i
        by_cases lt : i < s
        · simp only [v,if_pos lt]
          exact ⟨(legal i).1, ok _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)⟩
        · simpa [v,lt] using h0 i
      rw [← hs z fz v good agree (fun i lt => if_pos lt)]
      exact (cv.minus_ok z fz v good j).2
    · intro q mem
      obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
      exact ⟨i,eq⟩
  backward := by
    intro y fy d h gen
    have legal : WitnessII Y y h :=
      fun i => ⟨(gen i).1, generatedOK fy (gen i).2⟩
    obtain ⟨s,hs⟩ := cv.plus_local y fy h legal d
    refine ⟨(List.range s).map h, (cv.plus y h d).1, (cv.plus y h d).2,
      (cv.plus_ok y fy h legal d).1, ⟨s,?_⟩,?_⟩
    · intro z agree fz ok
      obtain ⟨w,hw⟩ := hasSource fz
      let v : Target := fun i => if i < s then h i else cv.minus z w i
      have good : WitnessII Y z v := by
        intro i
        by_cases lt : i < s
        · simp only [v,if_pos lt]
          exact ⟨(legal i).1, ok _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)⟩
        · simpa [v,lt] using cv.minus_ok z fz w hw i
      rw [← hs z fz v good agree (fun i lt => if_pos lt)]
      exact (cv.plus_ok z fz v good d).2
    · intro k mem
      obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
      exact ⟨i,eq⟩
  replay := by
    intro y fy l n b rule all
    exact nearSelf rule fy (fun j hj => generatedOK fy (all j hj))

/-- Full-space witness separation. Even an arbitrary family of successful
    II labels cannot support both locally determined witness transformations. -/
theorem ife_not_le_ii (Y : Success) : ¬ Nonempty (Converters Y) := by
  rintro ⟨cv⟩
  exact noOpenTraces (toTraces cv)

end QP4.Sparse.Marker

namespace QP4.Sparse.Marker

abbrev StreamMatrix := Nat → Nat → Bool
def InfiniteRow (y : StreamMatrix) (a : Nat) := ∀ i, ∃ t, i ≤ t ∧ y a t = true
def liftII (y : StreamMatrix) : Matrix := fun a i t => decide (i ≤ t) && y a t

theorem liftTail (y : StreamMatrix) (a b : Nat) :
    Tail (liftII y) a b ↔ InfiniteRow y a := by
  constructor
  · intro tail i
    obtain ⟨t,ht⟩ := tail (max b i) (Nat.le_max_left _ _)
    simp [liftII] at ht
    exact ⟨t,by omega,ht.2⟩
  · intro inf i _
    obtain ⟨t,le,hit⟩ := inf i
    exact ⟨t,by simp [liftII,le,hit]⟩

theorem ii_to_ife (y : StreamMatrix) (h : Target)
    (legal : ∀ i, i ≤ h i ∧ InfiniteRow y (h i)) :
    WitnessIFE (liftII y) (fun i => (h i,0)) :=
  fun i => ⟨(legal i).1,(liftTail y _ _).mpr (legal i).2⟩

theorem ife_to_ii_on_lift (y : StreamMatrix) (w : Source)
    (legal : WitnessIFE (liftII y) w) :
    ∀ i, i ≤ (w i).1 ∧ InfiniteRow y (w i).1 :=
  fun i => ⟨(legal i).1,(liftTail y _ _).mp (legal i).2⟩

end QP4.Sparse.Marker
