import OMAStatements.S_mo_319132
import Mathlib

-- Problem: mo-319132
-- Upstream: https://mathoverflow.net/questions/319132
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux319132

open MeasureTheory ProbabilityTheory OMA.S_mo_319132

theorem hit_le (X : ℕ → ℤ) (a : ℤ) (n : ℕ) (h : X n = a) : hit X a ≤ n := iInf₂_le n h

theorem lt_hit (X : ℕ → ℤ) (a : ℤ) (n : ℕ) (h : ∀ k ≤ n, X k ≠ a) : (n : ℕ∞) < hit X a := by
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ hit X a := by
    refine le_iInf₂ fun k hk => ?_
    have : n < k := by
      by_contra hc
      exact h k (by omega) hk
    exact_mod_cast this
  refine lt_of_lt_of_le ?_ h1
  exact_mod_cast Nat.lt_succ_self n

/-- The event. -/
def Ev (N : ℕ) (X : ℕ → ℤ) : Prop :=
  hit X (N : ℤ) < hit X (-(N : ℤ)) ∧ hit X (-((N : ℤ) - 1)) < hit X ((N : ℤ) + 1)

theorem ev_of {N : ℕ} {X : ℕ → ℤ} (n : ℕ) (h1 : ∃ m ≤ n, X m = N) (h2 : ∀ k ≤ n, X k ≠ -(N : ℤ))
    (h3 : ∃ m ≤ n, X m = -((N : ℤ) - 1)) (h4 : ∀ k ≤ n, X k ≠ (N : ℤ) + 1) : Ev N X := by
  obtain ⟨m1, hm1, e1⟩ := h1
  obtain ⟨m3, hm3, e3⟩ := h3
  exact ⟨lt_of_le_of_lt ((hit_le X _ m1 e1).trans (by exact_mod_cast hm1)) (lt_hit X _ n h2),
    lt_of_le_of_lt ((hit_le X _ m3 e3).trans (by exact_mod_cast hm3)) (lt_hit X _ n h4)⟩

theorem not_ev_left {N : ℕ} {X : ℕ → ℤ} (n : ℕ) (h1 : ∃ m ≤ n, X m = -(N : ℤ))
    (h2 : ∀ k ≤ n, X k ≠ (N : ℤ)) : ¬ Ev N X := by
  obtain ⟨m1, hm1, e1⟩ := h1
  intro h
  exact absurd h.1 (not_lt.mpr (le_of_lt
    (lt_of_le_of_lt ((hit_le X _ m1 e1).trans (by exact_mod_cast hm1)) (lt_hit X _ n h2))))

theorem not_ev_right {N : ℕ} {X : ℕ → ℤ} (n : ℕ) (h1 : ∃ m ≤ n, X m = (N : ℤ) + 1)
    (h2 : ∀ k ≤ n, X k ≠ -((N : ℤ) - 1)) : ¬ Ev N X := by
  obtain ⟨m1, hm1, e1⟩ := h1
  intro h
  exact absurd h.2 (not_lt.mpr (le_of_lt
    (lt_of_le_of_lt ((hit_le X _ m1 e1).trans (by exact_mod_cast hm1)) (lt_hit X _ n h2))))

inductive Ph | P0 | D | U | W | L
deriving DecidableEq

def Ph.code : Ph → ℕ
  | .P0 => 0 | .D => 1 | .U => 2 | .W => 3 | .L => 4

instance : Finite Ph :=
  Finite.of_injective (fun p : Ph => (⟨p.code, by cases p <;> simp [Ph.code]⟩ : Fin 5))
    (fun a b h => by cases a <;> cases b <;> simp_all [Ph.code])

instance : MeasurableSpace Ph := ⊤
instance : DiscreteMeasurableSpace Ph := ⟨fun _ => trivial⟩

abbrev St := Ph × ℤ

def upd (N : ℕ) : Ph → ℤ → Ph
  | .P0, x => if x = N then .U else if x = -((N : ℤ) - 1) then .D else .P0
  | .D, x => if x = N then .W else if x = -(N : ℤ) then .L else .D
  | .U, x => if x = -((N : ℤ) - 1) then .W else if x = (N : ℤ) + 1 then .L else .U
  | .W, _ => .W
  | .L, _ => .L

def step (N : ℕ) (s : St) (e : ℤ) : St :=
  match s.1 with
  | .W => s
  | .L => s
  | _ => (upd N s.1 (s.2 + e), s.2 + e)

def init (N : ℕ) : St := (upd N .P0 0, 0)

def S (N : ℕ) (a : ℕ → ℤ) : ℕ → St
  | 0 => init N
  | n + 1 => step N (S N a n) (a n)

def Inv (N : ℕ) (X : ℕ → ℤ) (n : ℕ) : St → Prop
  | (.P0, p) => p = X n ∧ ∀ k ≤ n, -((N : ℤ) - 1) < X k ∧ X k < N
  | (.D, p) => p = X n ∧ (∃ m ≤ n, X m = -((N : ℤ) - 1)) ∧ ∀ k ≤ n, -(N : ℤ) < X k ∧ X k < N
  | (.U, p) => p = X n ∧ (∃ m ≤ n, X m = N) ∧ ∀ k ≤ n, -((N : ℤ) - 1) < X k ∧ X k ≤ N
  | (.W, _) => Ev N X
  | (.L, _) => ¬ Ev N X

theorem inv_step {N : ℕ} (hN : 0 < N) (X : ℕ → ℤ) (n : ℕ) (e : ℤ) (he : e = 1 ∨ e = -1)
    (hX : X (n + 1) = X n + e) (s : St) (hs : Inv N X n s) : Inv N X (n + 1) (step N s e) := by
  obtain ⟨ph, p⟩ := s
  have hr' : ∀ k ≤ n + 1, k ≤ n ∨ k = n + 1 := by omega
  cases ph
  · obtain ⟨rfl, hr⟩ := hs
    have hn := hr n le_rfl
    simp only [step, upd]
    split_ifs with h1 h2
    · refine ⟨hX.symm, ⟨n + 1, le_rfl, by rw [hX]; exact h1⟩, fun k hk => ?_⟩
      rcases hr' k hk with h | rfl
      · exact ⟨(hr k h).1, (hr k h).2.le⟩
      · omega
    · refine ⟨hX.symm, ⟨n + 1, le_rfl, by rw [hX]; exact h2⟩, fun k hk => ?_⟩
      rcases hr' k hk with h | rfl
      · have := hr k h; omega
      · omega
    · refine ⟨hX.symm, fun k hk => ?_⟩
      rcases hr' k hk with h | rfl
      · exact hr k h
      · omega
  · obtain ⟨rfl, ⟨m, hm, em⟩, hr⟩ := hs
    have hn := hr n le_rfl
    simp only [step, upd]
    split_ifs with h1 h2
    · refine ev_of (n + 1) ⟨n + 1, le_rfl, by rw [hX]; exact h1⟩ (fun k hk => ?_)
        ⟨m, by omega, em⟩ (fun k hk => ?_)
      · rcases hr' k hk with h | rfl
        · have := hr k h; omega
        · omega
      · rcases hr' k hk with h | rfl
        · have := hr k h; omega
        · omega
    · refine not_ev_left (n + 1) ⟨n + 1, le_rfl, by rw [hX]; exact h2⟩ (fun k hk => ?_)
      rcases hr' k hk with h | rfl
      · have := hr k h; omega
      · omega
    · refine ⟨hX.symm, ⟨m, by omega, em⟩, fun k hk => ?_⟩
      rcases hr' k hk with h | rfl
      · exact hr k h
      · omega
  · obtain ⟨rfl, ⟨m, hm, em⟩, hr⟩ := hs
    have hn := hr n le_rfl
    simp only [step, upd]
    split_ifs with h1 h2
    · refine ev_of (n + 1) ⟨m, by omega, em⟩ (fun k hk => ?_)
        ⟨n + 1, le_rfl, by rw [hX]; exact h1⟩ (fun k hk => ?_)
      · rcases hr' k hk with h | rfl
        · have := hr k h; omega
        · omega
      · rcases hr' k hk with h | rfl
        · have := hr k h; omega
        · omega
    · refine not_ev_right (n + 1) ⟨n + 1, le_rfl, by rw [hX]; exact h2⟩ (fun k hk => ?_)
      rcases hr' k hk with h | rfl
      · have := hr k h; omega
      · omega
    · refine ⟨hX.symm, ⟨m, by omega, em⟩, fun k hk => ?_⟩
      rcases hr' k hk with h | rfl
      · exact hr k h
      · omega
  · exact hs
  · exact hs

theorem inv_all {N : ℕ} (hN : 0 < N) (a : ℕ → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) (n : ℕ) :
    Inv N (fun n => ∑ i ∈ Finset.range n, a i) n (S N a n) := by
  induction n with
  | zero =>
    simp only [S, init, upd]
    split_ifs with h1 h2
    · omega
    · refine ⟨by simp, ⟨0, le_rfl, by simpa using h2⟩, fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      simp only [Finset.range_zero, Finset.sum_empty]
      omega
    · refine ⟨by simp, fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      simp only [Finset.range_zero, Finset.sum_empty]
      omega
  | succ n ih =>
    exact inv_step hN _ n (a n) (ha n) (Finset.sum_range_succ _ _) _ ih

def Good (N : ℕ) : St → Prop
  | (.P0, p) => -((N : ℤ) - 1) < p ∧ p < N
  | (.D, p) => -(N : ℤ) < p ∧ p < N
  | (.U, p) => -((N : ℤ) - 1) < p ∧ p ≤ N
  | (.W, p) => -((N : ℤ) + 1) ≤ p ∧ p ≤ N + 1
  | (.L, p) => -((N : ℤ) + 1) ≤ p ∧ p ≤ N + 1

theorem good_step {N : ℕ} (hN : 0 < N) (e : ℤ) (he : e = 1 ∨ e = -1) (s : St) (hs : Good N s) :
    Good N (step N s e) := by
  obtain ⟨ph, p⟩ := s
  cases ph <;> simp only [step, upd, Good] at hs ⊢
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · exact hs
  · exact hs

theorem good_all {N : ℕ} (hN : 0 < N) (a : ℕ → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) (n : ℕ) :
    Good N (S N a n) := by
  induction n with
  | zero =>
    simp only [S, init, upd]
    split_ifs <;> simp only [Good] <;> omega
  | succ n ih => exact good_step hN _ (ha n) _ ih

/-- `2N` times the winning probability. -/
def H (N : ℕ) : St → ℤ
  | (.P0, _) => 1
  | (.D, p) => p + N
  | (.U, p) => N + 1 - p
  | (.W, _) => 2 * N
  | (.L, _) => 0

def win : St → ℤ
  | (.W, _) => 1
  | _ => 0

def lose : St → ℤ
  | (.L, _) => 1
  | _ => 0

def und : St → ℤ
  | (.W, _) => 0
  | (.L, _) => 0
  | _ => 1

theorem H_harm {N : ℕ} (s : St) (hs : Good N s) :
    H N (step N s 1) + H N (step N s (-1)) = 2 * H N s := by
  obtain ⟨ph, p⟩ := s
  cases ph <;> simp only [step, upd, Good] at hs ⊢
  · split_ifs <;> simp only [H] <;> omega
  · split_ifs <;> simp only [H] <;> omega
  · split_ifs <;> simp only [H] <;> omega
  · omega
  · omega

theorem sq_step {N : ℕ} (s : St) :
    (step N s 1).2 ^ 2 + (step N s (-1)).2 ^ 2 = 2 * s.2 ^ 2 + 2 * und s := by
  obtain ⟨ph, p⟩ := s
  cases ph <;> simp only [step, und] <;> ring

theorem und_step {N : ℕ} (s : St) (e : ℤ) : und (step N s e) ≤ und s := by
  obtain ⟨ph, p⟩ := s
  cases ph <;> simp only [step, upd, und]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · exact le_rfl
  · exact le_rfl

theorem H_le {N : ℕ} (s : St) (hs : Good N s) : H N s ≤ 2 * (N : ℤ) * win s + 2 * (N : ℤ) * und s := by
  obtain ⟨ph, p⟩ := s
  cases ph <;> simp only [H, win, und, Good] at hs ⊢ <;> omega

theorem Hc_le {N : ℕ} (s : St) (hs : Good N s) :
    2 * (N : ℤ) - H N s ≤ 2 * (N : ℤ) * lose s + 2 * (N : ℤ) * und s := by
  obtain ⟨ph, p⟩ := s
  cases ph <;> simp only [H, lose, und, Good] at hs ⊢ <;> omega

theorem sq_le {N : ℕ} (s : St) (hs : Good N s) : s.2 ^ 2 ≤ ((N : ℤ) + 1) ^ 2 := by
  obtain ⟨ph, p⟩ := s
  have : -((N : ℤ) + 1) ≤ p ∧ p ≤ N + 1 := by
    cases ph <;> simp only [Good] at hs <;> omega
  show p ^ 2 ≤ _
  nlinarith

theorem H_init {N : ℕ} (hN : 0 < N) : H N (init N) = 1 := by
  simp only [init, upd]
  split_ifs <;> simp only [H] <;> omega

section prob

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ℕ → Ω → ℤ) (N : ℕ)

def SΩ (n : ℕ) (x : Ω) : St := S N (fun i => ω i x) n

theorem measurable_SΩ (hω : ∀ i, Measurable (ω i)) (n : ℕ) : Measurable (SΩ ω N n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (Measurable.of_discrete (f := fun q : St × ℤ => step N q.1 q.2)).comp (ih.prodMk (hω n))

omit [IsProbabilityMeasure P] in
theorem indep_SΩ (hω : ∀ i, Measurable (ω i)) (hind : iIndepFun ω P) (n : ℕ) :
    IndepFun (SΩ ω N n) (ω n) P := by
  let m : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (ω i) inferInstance
  have hle : ∀ i, m i ≤ ‹MeasurableSpace Ω› := fun i => (hω i).comap_le
  have hI : Indep (⨆ i ∈ {i | i < n}, m i) (⨆ i ∈ ({n} : Set ℕ), m i) P :=
    indep_iSup_of_disjoint hle hind (by simp)
  have hmeas : ∀ k, Measurable[⨆ i ∈ {i | i < k}, m i] (SΩ ω N k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have h1 : Measurable[⨆ i ∈ {i | i < k + 1}, m i] (SΩ ω N k) :=
        ih.mono (biSup_mono (fun i hi => Nat.lt_succ_of_lt hi)) le_rfl
      have h2 : Measurable[⨆ i ∈ {i | i < k + 1}, m i] (ω k) :=
        (comap_measurable (ω k)).mono
          (le_biSup m (show k ∈ {i | i < k + 1} from Nat.lt_succ_self k)) le_rfl
      exact (Measurable.of_discrete (f := fun q : St × ℤ => step N q.1 q.2)).comp
        (h1.prodMk h2)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hI ?_) ?_
  · simp [m]
  · exact (hmeas n).comap_le

variable (hN : 0 < N) (hω : ∀ i, Measurable (ω i)) (hpm : ∀ i x, ω i x = 1 ∨ ω i x = -1)
  (hind : iIndepFun ω P) (hhalf : ∀ i, P {x | ω i x = 1} = 1 / 2)

include hN hω hpm in
theorem integrable_comp (f : St → ℝ) (n : ℕ) : Integrable (fun x => f (SΩ ω N n x)) P := by
  have hfin : {s : St | Good N s}.Finite := by
    refine (Set.finite_univ.prod (Set.finite_Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1))).subset ?_
    rintro ⟨ph, p⟩ hs
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [Set.mem_Icc]
    cases ph <;> simp only [Set.mem_ofPred_eq, Good] at hs <;> omega
  obtain ⟨C, hC⟩ := (hfin.image (fun s => |f s|)).bddAbove
  refine Integrable.of_bound
    ((Measurable.of_discrete.comp (measurable_SΩ ω N hω n)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hC ⟨_, good_all hN _ (fun i => hpm i x) n, rfl⟩

include hN hω hpm hind hhalf in
theorem step_integral (f : St → ℝ) (n : ℕ) :
    2 * ∫ x, f (SΩ ω N (n + 1) x) ∂P
      = ∫ x, (f (step N (SΩ ω N n x) 1) + f (step N (SΩ ω N n x) (-1))) ∂P := by
  set I : ℤ → ℝ := fun z => if z = 1 then 1 else 0 with hIdef
  set d : St → ℝ := fun s => f (step N s 1) - f (step N s (-1)) with hddef
  have hI1 : Integrable (fun x => f (step N (SΩ ω N n x) 1)) P :=
    integrable_comp P ω N hN hω hpm (fun s => f (step N s 1)) n
  have hI2 : Integrable (fun x => f (step N (SΩ ω N n x) (-1))) P :=
    integrable_comp P ω N hN hω hpm (fun s => f (step N s (-1))) n
  have hId : Integrable (fun x => d (SΩ ω N n x)) P := integrable_comp P ω N hN hω hpm d n
  have hpt : ∀ x, f (SΩ ω N (n + 1) x)
      = f (step N (SΩ ω N n x) (-1)) + I (ω n x) * d (SΩ ω N n x) := by
    intro x
    show f (step N (SΩ ω N n x) (ω n x)) = _
    rcases hpm n x with h | h <;> simp [I, d, h]
  have hindep : IndepFun (fun x => I (ω n x)) (fun x => d (SΩ ω N n x)) P :=
    (indep_SΩ P ω N hω hind n).symm.comp (φ := I) (ψ := d)
      Measurable.of_discrete Measurable.of_discrete
  have hmI : Measurable (fun x => I (ω n x)) :=
      (Measurable.of_discrete (f := I)).comp (hω n)
  have hIi : Integrable (fun x => I (ω n x)) P := by
    refine Integrable.of_bound hmI.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    simp only [I]
    split_ifs <;> simp
  have hIint : ∫ x, I (ω n x) ∂P = 1 / 2 := by
    have h1 : (fun x => I (ω n x)) = Set.indicator {x | ω n x = 1} 1 := by
      funext x
      by_cases h : ω n x = 1 <;> simp [I, Set.indicator, h]
    have hms : MeasurableSet {x | ω n x = 1} := hω n (measurableSet_singleton 1)
    rw [h1, integral_indicator_one hms]
    simp [Measure.real, hhalf n]
  have hmul : ∫ x, I (ω n x) * d (SΩ ω N n x) ∂P = 1 / 2 * ∫ x, d (SΩ ω N n x) ∂P := by
    rw [← hIint]
    exact hindep.integral_fun_mul_eq_mul_integral hmI.aestronglyMeasurable hId.aestronglyMeasurable
  have hprod : Integrable (fun x => I (ω n x) * d (SΩ ω N n x)) P := hindep.integrable_mul hIi hId
  have hd : ∫ x, d (SΩ ω N n x) ∂P
      = ∫ x, f (step N (SΩ ω N n x) 1) ∂P - ∫ x, f (step N (SΩ ω N n x) (-1)) ∂P :=
    integral_sub hI1 hI2
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hI2 hprod, hmul, hd,
    integral_add hI1 hI2]
  ring

include hN hω hpm hind hhalf in
theorem EH (n : ℕ) : ∫ x, (H N (SΩ ω N n x) : ℝ) ∂P = 1 := by
  induction n with
  | zero =>
    have : ∀ x, (H N (SΩ ω N 0 x) : ℝ) = 1 := fun x => by
      show ((H N (init N) : ℤ) : ℝ) = 1
      rw [H_init hN]; simp
    simp [this]
  | succ n ih =>
    have h := step_integral P ω N hN hω hpm hind hhalf (fun s => (H N s : ℝ)) n
    have h2 : ∀ x, ((H N (step N (SΩ ω N n x) 1) : ℝ) + (H N (step N (SΩ ω N n x) (-1)) : ℝ))
        = 2 * (H N (SΩ ω N n x) : ℝ) := fun x => by
      exact_mod_cast H_harm _ (good_all hN _ (fun i => hpm i x) n)
    rw [integral_congr_ae (Filter.Eventually.of_forall h2), integral_const_mul, ih] at h
    linarith

include hN hω hpm hind hhalf in
theorem EB (n : ℕ) : ∫ x, ((SΩ ω N (n + 1) x).2 : ℝ) ^ 2 ∂P
    = ∫ x, ((SΩ ω N n x).2 : ℝ) ^ 2 ∂P + ∫ x, (und (SΩ ω N n x) : ℝ) ∂P := by
  have h := step_integral P ω N hN hω hpm hind hhalf (fun s => (s.2 : ℝ) ^ 2) n
  have h2 : ∀ x, (((step N (SΩ ω N n x) 1).2 : ℝ) ^ 2 + ((step N (SΩ ω N n x) (-1)).2 : ℝ) ^ 2)
      = 2 * ((SΩ ω N n x).2 : ℝ) ^ 2 + 2 * (und (SΩ ω N n x) : ℝ) := fun x => by
    exact_mod_cast sq_step (N := N) (SΩ ω N n x)
  rw [integral_congr_ae (Filter.Eventually.of_forall h2),
    integral_add ((integrable_comp P ω N hN hω hpm (fun s => (s.2 : ℝ) ^ 2) n).const_mul 2)
      ((integrable_comp P ω N hN hω hpm (fun s => (und s : ℝ)) n).const_mul 2),
    integral_const_mul, integral_const_mul] at h
  linarith

include hN hω hpm hind hhalf in
theorem u_bound (n : ℕ) : (n : ℝ) * ∫ x, (und (SΩ ω N n x) : ℝ) ∂P ≤ ((N : ℝ) + 1) ^ 2 := by
  have hanti : ∀ k, ∫ x, (und (SΩ ω N (k + 1) x) : ℝ) ∂P ≤ ∫ x, (und (SΩ ω N k x) : ℝ) ∂P := by
    intro k
    refine integral_mono (integrable_comp P ω N hN hω hpm (fun s => (und s : ℝ)) (k + 1))
      (integrable_comp P ω N hN hω hpm (fun s => (und s : ℝ)) k) (fun x => ?_)
    show ((und (step N (SΩ ω N k x) (ω k x)) : ℤ) : ℝ) ≤ _
    exact_mod_cast und_step _ _
  have hB : ∀ k : ℕ, (k : ℝ) * ∫ x, (und (SΩ ω N k x) : ℝ) ∂P ≤ ∫ x, ((SΩ ω N k x).2 : ℝ) ^ 2 ∂P := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact integral_nonneg fun x => by positivity
    | succ k ih =>
      rw [EB P ω N hN hω hpm hind hhalf k]
      have := hanti k
      push_cast
      nlinarith
  refine (hB n).trans ?_
  have : ∫ x, ((SΩ ω N n x).2 : ℝ) ^ 2 ∂P ≤ ∫ _x, ((N : ℝ) + 1) ^ 2 ∂P := by
    refine integral_mono (integrable_comp P ω N hN hω hpm (fun s => (s.2 : ℝ) ^ 2) n)
      (integrable_const _) (fun x => ?_)
    have hh := sq_le (SΩ ω N n x) (good_all hN _ (fun i => hpm i x) n)
    have hh' : (((SΩ ω N n x).2 ^ 2 : ℤ) : ℝ) ≤ ((((N : ℤ) + 1) ^ 2 : ℤ) : ℝ) :=
      Int.cast_le.mpr hh
    push_cast at hh'
    exact hh'
  simpa using this

include hN hω hpm hind hhalf in
theorem prob_real : P.real {x | Ev N (walk ω x)} = 1 / (2 * (N : ℝ)) := by
  set q := P.real {x | Ev N (walk ω x)} with hq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv : ∀ n x, Inv N (walk ω x) n (SΩ ω N n x) := fun n x =>
    inv_all hN (fun i => ω i x) (fun i => hpm i x) n
  have hmS := measurable_SΩ ω N hω
  have key : ∀ n : ℕ, |2 * N * q - 1| ≤ 2 * N * ∫ x, (und (SΩ ω N n x) : ℝ) ∂P := by
    intro n
    set u := ∫ x, (und (SΩ ω N n x) : ℝ) ∂P with hu
    have hiu := integrable_comp P ω N hN hω hpm (fun s => (und s : ℝ)) n
    -- winning set
    have hWm : MeasurableSet {x | (SΩ ω N n x).1 = Ph.W} :=
      (hmS n) (Measurable.of_discrete (f := fun s : St => s.1) (measurableSet_singleton Ph.W))
    have hLm : MeasurableSet {x | (SΩ ω N n x).1 = Ph.L} :=
      (hmS n) (Measurable.of_discrete (f := fun s : St => s.1) (measurableSet_singleton Ph.L))
    have hWsub : {x | (SΩ ω N n x).1 = Ph.W} ⊆ {x | Ev N (walk ω x)} := by
      intro x hx
      have h := hinv n x
      rcases hs : SΩ ω N n x with ⟨ph, p⟩
      rw [hs] at h
      have hx' : (SΩ ω N n x).1 = Ph.W := hx
      rw [hs] at hx'
      subst hx'
      exact h
    have hLsub : {x | Ev N (walk ω x)} ⊆ {x | (SΩ ω N n x).1 = Ph.L}ᶜ := by
      intro x hx hx'
      have h := hinv n x
      rcases hs : SΩ ω N n x with ⟨ph, p⟩
      rw [hs] at h
      have hx'' : (SΩ ω N n x).1 = Ph.L := hx'
      rw [hs] at hx''
      subst hx''
      exact h hx
    have hWint : ∫ x, (win (SΩ ω N n x) : ℝ) ∂P = P.real {x | (SΩ ω N n x).1 = Ph.W} := by
      have h1 : (fun x => (win (SΩ ω N n x) : ℝ))
          = Set.indicator {x | (SΩ ω N n x).1 = Ph.W} 1 := by
        funext x
        rcases hs : SΩ ω N n x with ⟨ph, p⟩
        cases ph <;> simp [win, Set.indicator, hs]
      rw [h1, integral_indicator_one hWm]
    have hLint : ∫ x, (lose (SΩ ω N n x) : ℝ) ∂P = P.real {x | (SΩ ω N n x).1 = Ph.L} := by
      have h1 : (fun x => (lose (SΩ ω N n x) : ℝ))
          = Set.indicator {x | (SΩ ω N n x).1 = Ph.L} 1 := by
        funext x
        rcases hs : SΩ ω N n x with ⟨ph, p⟩
        cases ph <;> simp [lose, Set.indicator, hs]
      rw [h1, integral_indicator_one hLm]
    have hiw := integrable_comp P ω N hN hω hpm (fun s => (win s : ℝ)) n
    have hil := integrable_comp P ω N hN hω hpm (fun s => (lose s : ℝ)) n
    have hiH := integrable_comp P ω N hN hω hpm (fun s => (H N s : ℝ)) n
    have h1 : (1 : ℝ) ≤ 2 * N * P.real {x | (SΩ ω N n x).1 = Ph.W} + 2 * N * u := by
      rw [← hWint, hu, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hiw.const_mul _) (hiu.const_mul _),
        ← EH P ω N hN hω hpm hind hhalf n]
      refine integral_mono hiH ((hiw.const_mul _).add (hiu.const_mul _)) (fun x => ?_)
      have hh := H_le (SΩ ω N n x) (good_all hN _ (fun i => hpm i x) n)
      show (H N (SΩ ω N n x) : ℝ) ≤ 2 * (N : ℝ) * (win (SΩ ω N n x) : ℝ)
        + 2 * (N : ℝ) * (und (SΩ ω N n x) : ℝ)
      exact_mod_cast hh
    have h2 : (2 * N - 1 : ℝ) ≤ 2 * N * P.real {x | (SΩ ω N n x).1 = Ph.L} + 2 * N * u := by
      have e : ∫ x, (2 * (N : ℝ) - (H N (SΩ ω N n x) : ℝ)) ∂P = 2 * N - 1 := by
        rw [integral_sub (integrable_const _) hiH, EH P ω N hN hω hpm hind hhalf n]
        simp
      rw [← hLint, hu, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hil.const_mul _) (hiu.const_mul _), ← e]
      refine integral_mono ((integrable_const _).sub hiH)
        ((hil.const_mul _).add (hiu.const_mul _)) (fun x => ?_)
      have hh := Hc_le (SΩ ω N n x) (good_all hN _ (fun i => hpm i x) n)
      show 2 * (N : ℝ) - (H N (SΩ ω N n x) : ℝ) ≤ 2 * (N : ℝ) * (lose (SΩ ω N n x) : ℝ)
        + 2 * (N : ℝ) * (und (SΩ ω N n x) : ℝ)
      exact_mod_cast hh
    have h3 : P.real {x | (SΩ ω N n x).1 = Ph.W} ≤ q := measureReal_mono hWsub
    have h4 : q ≤ 1 - P.real {x | (SΩ ω N n x).1 = Ph.L} := by
      rw [← probReal_compl_eq_one_sub hLm]
      exact measureReal_mono hLsub
    rw [abs_le]
    constructor <;> nlinarith
  have hzero : 2 * N * q - 1 = 0 := by
    by_contra hne
    have hδ : 0 < |2 * N * q - 1| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * N * ((N : ℝ) + 1) ^ 2 / |2 * N * q - 1|)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    rw [div_lt_iff₀ hδ] at hn
    have hk := key n
    have hub := u_bound P ω N hN hω hpm hind hhalf n
    have : (n : ℝ) * |2 * N * q - 1| ≤ 2 * N * ((N : ℝ) + 1) ^ 2 := by
      calc (n : ℝ) * |2 * N * q - 1| ≤ n * (2 * N * ∫ x, (und (SΩ ω N n x) : ℝ) ∂P) :=
            mul_le_mul_of_nonneg_left hk hn0.le
        _ = 2 * N * (n * ∫ x, (und (SΩ ω N n x) : ℝ) ∂P) := by ring
        _ ≤ 2 * N * ((N : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hub (by positivity)
    linarith
  field_simp
  linarith

end prob

end OMA.Aux319132

theorem OMA.solution : type_of% @OMA.S_mo_319132.main := by
  intro N hN Ω _ P _ ω hω hpm hind hhalf
  have h := OMA.Aux319132.prob_real P ω N hN hω hpm hind hhalf
  have h2 : P {x | OMA.Aux319132.Ev N (OMA.S_mo_319132.walk ω x)}
      = ENNReal.ofReal (1 / (2 * (N : ℝ))) := by
    rw [← h, MeasureTheory.ofReal_measureReal]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [ENNReal.ofReal_div_of_pos (by positivity)] at h2
  simpa [OMA.Aux319132.Ev, ENNReal.ofReal_mul] using h2
