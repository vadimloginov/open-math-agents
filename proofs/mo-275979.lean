import OMAStatements.S_mo_275979
import Mathlib

-- Problem: mo-275979
-- Upstream: https://mathoverflow.net/questions/275979
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.D275979
open OMA.S_mo_275979

abbrev Ix := Fin 2 × Fin 5
abbrev E := Ix → Fin 8 → Fin 8 → ℝ

def J (x : V 8) : Fin 8 → V 8 :=
  ![![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7],
    ![-x 1, x 0, -x 3, x 2, -x 5, x 4, x 7, -x 6],
    ![-x 2, x 3, x 0, -x 1, -x 6, -x 7, x 4, x 5],
    ![-x 3, -x 2, x 1, x 0, -x 7, x 6, -x 5, x 4],
    ![-x 4, x 5, x 6, x 7, x 0, -x 1, -x 2, -x 3],
    ![-x 5, -x 4, x 7, -x 6, x 1, x 0, x 3, -x 2],
    ![-x 6, -x 7, -x 4, x 5, x 2, -x 3, x 0, x 1],
    ![-x 7, x 6, -x 5, -x 4, x 3, x 2, -x 1, x 0]]

def dot (x y : V 8) : ℝ := ∑ r, x r * y r
def N (x : V 8) : ℝ := dot x x
def q (T : Fin 8 → Fin 8 → ℝ) (x : V 8) : ℝ := ∑ r, ∑ s, x r * T r s * x s
def e1 (e : Fin 2) : Fin 8 := ![1, 2] e
def e3 (d : Fin 5) : Fin 8 := ![3, 4, 5, 6, 7] d

def U (T : E) (e : Fin 2) (x : V 8) : V 8 :=
  N x • J x (e1 e) + ∑ d, q (T (e, d)) x • J x (e3 d)

lemma J_zero (x : V 8) : J x 0 = x := by
  funext r; fin_cases r <;> rfl

lemma J_orth (x : V 8) (a b : Fin 8) : dot (J x a) (J x b) = if a = b then N x else 0 := by
  fin_cases a <;> fin_cases b <;> simp [dot, N, J, Fin.sum_univ_eight] <;> ring

lemma N_pos {x : V 8} (h : x ≠ 0) : 0 < N x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun r _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

lemma dot_add (x y z : V 8) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_smul (x y : V 8) (c : ℝ) : dot x (c • y) = c * dot x y := by
  simp only [dot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma dot_zero (x : V 8) : dot x 0 = 0 := by simp [dot]

lemma dot_U (T : E) (e : Fin 2) (x : V 8) (a : Fin 8) :
    dot (J x a) (U T e x) = N x * (if a = e1 e then N x else 0)
      + ∑ d, q (T (e, d)) x * (if a = e3 d then N x else 0) := by
  simp only [U, Fin.sum_univ_five, dot_add, dot_smul, J_orth]

lemma J_smul (c : ℝ) (x : V 8) (a : Fin 8) : J (c • x) a = c • J x a := by
  funext r; fin_cases a <;> fin_cases r <;> simp [J]

lemma N_smul (c : ℝ) (x : V 8) : N (c • x) = c ^ 2 * N x := by
  simp only [N, dot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma q_smul (T) (c : ℝ) (x : V 8) : q T (c • x) = c ^ 2 * q T x := by
  simp only [q, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma U_smul (T : E) (e) (c : ℝ) (x : V 8) : U T e (c • x) = c ^ 3 • U T e x := by
  simp only [U, J_smul, N_smul, q_smul, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1; ring
  · exact Finset.sum_congr rfl fun _ _ => by congr 1; ring

def fr (T : E) (x : V 8) : Fin 3 → V 8 := ![x, U T 0 x, U T 1 x]

lemma fr_li (T : E) {x : V 8} (h : x ≠ 0) : LinearIndependent ℝ (fr T x) := by
  have hN := (N_pos h).ne'
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • J x 0 + g 1 • U T 0 x + g 2 • U T 1 x = 0 := by
    rw [J_zero]; simpa [Fin.sum_univ_three, fr] using hg
  have key : ∀ a, dot (J x a) (g 0 • J x 0 + g 1 • U T 0 x + g 2 • U T 1 x) = 0 := by
    intro a; rw [hg', dot_zero]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [dot_add, dot_smul, dot_U, J_orth] at k0 k1 k2
  simp [e1, e3, Fin.sum_univ_five, hN] at k0 k1 k2
  intro i; fin_cases i
  · exact k0
  · exact k1
  · exact k2

lemma span_fr_smul (T : E) {c : ℝ} (hc : c ≠ 0) (x : V 8) :
    Submodule.span ℝ (Set.range (fr T (c • x))) = Submodule.span ℝ (Set.range (fr T x)) := by
  have aux : ∀ (c : ℝ) (x : V 8), Submodule.span ℝ (Set.range (fr T (c • x))) ≤
      Submodule.span ℝ (Set.range (fr T x)) := by
    intro c x
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : ∀ i, fr T x i ∈ Submodule.span ℝ (Set.range (fr T x)) :=
      fun i => Submodule.subset_span ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.smul_mem _ c (h 0)
    · change U T 0 (c • x) ∈ _
      rw [U_smul]; exact Submodule.smul_mem _ _ (h 1)
    · change U T 1 (c • x) ∈ _
      rw [U_smul]; exact Submodule.smul_mem _ _ (h 2)
  refine le_antisymm (aux c x) ?_
  have := aux c⁻¹ (c • x)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

lemma ex_gen (L : Grass 8 1) : ∃ x : V 8, x ≠ 0 ∧ L.1 = Submodule.span ℝ {x} := by
  obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.mp L.2
  refine ⟨v.1, fun h0 => hv (Subtype.ext h0), le_antisymm ?_ ?_⟩
  · intro w hw
    obtain ⟨c, hc⟩ := h ⟨w, hw⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  · rw [Submodule.span_singleton_le_iff_mem]; exact v.2

noncomputable def gen (L : Grass 8 1) : V 8 := (ex_gen L).choose
lemma gen_ne (L) : gen L ≠ 0 := (ex_gen L).choose_spec.1
lemma gen_span (L : Grass 8 1) : L.1 = Submodule.span ℝ {gen L} := (ex_gen L).choose_spec.2

noncomputable def g3 (T : E) (L : Grass 8 1) : Grass 8 3 :=
  frameGrass ⟨fr T (gen L), fr_li T (gen_ne L)⟩

lemma g3_eq (T : E) (L : Grass 8 1) (x : V 8) (hx : x ≠ 0) (h : L.1 = Submodule.span ℝ {x}) :
    g3 T L = frameGrass ⟨fr T x, fr_li T hx⟩ := by
  apply Subtype.ext
  change Submodule.span ℝ (Set.range (fr T (gen L))) = Submodule.span ℝ (Set.range (fr T x))
  have : gen L ∈ Submodule.span ℝ {x} := by
    rw [← h, gen_span L]; exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact gen_ne L (by rw [← hc, zero_smul])
  rw [← hc, span_fr_smul T hc0]

lemma J_cont (a : Fin 8) : Continuous fun x : V 8 => J x a := by
  refine continuous_pi fun r => ?_
  fin_cases a <;> fin_cases r <;> simp [J] <;> fun_prop

lemma U_cont (T : E) (e) : Continuous (U T e) := by
  unfold U N dot q
  have hJ := J_cont
  refine Continuous.add ?_ (continuous_finsetSum _ fun d _ => ?_)
  · have := hJ (e1 e)
    fun_prop
  · have := hJ (e3 d)
    fun_prop

lemma fr_cont (T : E) : Continuous (fr T) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_id
  · exact U_cont T 0
  · exact U_cont T 1

lemma g3_cont (T : E) : Continuous (g3 T) := by
  refine continuous_coinduced_dom.mpr ?_
  have hne : ∀ v : Frame 8 1, v.1 0 ≠ 0 := fun v => v.2.ne_zero 0
  have : g3 T ∘ frameGrass = fun v : Frame 8 1 =>
      frameGrass (⟨fr T (v.1 0), fr_li T (hne v)⟩ : Frame 8 3) := by
    funext v
    refine g3_eq T _ _ (hne v) ?_
    change Submodule.span ℝ (Set.range v.1) = _
    rw [Set.range_unique]; rfl
  rw [this]
  have hc : Continuous (frameGrass (n := 8) (k := 3)) := continuous_coinduced_rng
  refine hc.comp ?_
  have h0 : Continuous fun v : Frame 8 1 => v.1 0 :=
    (continuous_apply (0 : Fin 1)).comp continuous_subtype_val
  exact Continuous.subtype_mk ((fr_cont T).comp h0) _

lemma le_g3 (T : E) (L : Grass 8 1) : L.1 ≤ (g3 T L).1 := by
  rw [gen_span L, Submodule.span_singleton_le_iff_mem]
  exact Submodule.subset_span ⟨0, rfl⟩

noncomputable def gk (T : E) (L : Grass 8 1) (k : ℕ) (hk : k ∈ ({1, 3} : Finset ℕ)) : Grass 8 k :=
  if h : k = 1 then h ▸ L else
    (show 3 = k by simp at hk; omega) ▸ g3 T L

lemma gk1 (T L hk) : gk T L 1 hk = L := by simp [gk]
lemma gk3 (T L hk) : gk T L 3 hk = g3 T L := by simp [gk]

lemma one_mem : 1 ∈ ({1} : Finset ℕ) := by simp

noncomputable def sec (T : E) (f : Flag 8 {1}) : Flag 8 {1, 3} :=
  ⟨fun k => gk T (f.1 ⟨1, one_mem⟩) k.1 k.2, by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi' := hi
    have hj' := hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact le_rfl
    · simp only [gk1, gk3]; exact le_g3 _ _
    · simp at hij
    · exact le_rfl⟩

lemma sec_cont (T : E) : Continuous (sec T) := by
  refine Continuous.subtype_mk (continuous_pi ?_) _
  rintro ⟨i, hi⟩
  have hi' := hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
  have h1 : Continuous fun f : Flag 8 {1} => f.1 ⟨1, one_mem⟩ :=
    (continuous_apply _).comp continuous_subtype_val
  rcases hi' with rfl | rfl
  · simp only [gk1]; exact h1
  · simp only [gk3]; exact (g3_cont T).comp h1

lemma sec_inv (T : E) (h : ({1} : Finset ℕ) ⊆ {1, 3}) : Function.RightInverse (sec T) (forget h) := by
  intro f
  apply Subtype.ext
  funext k
  obtain ⟨k, hk⟩ := k
  have hk' := hk
  simp only [Finset.mem_singleton] at hk'
  subst hk'
  exact gk1 T (f.1 ⟨1, one_mem⟩) (by simp)

lemma e3_ne0 : ∀ d, e3 d ≠ 0 := by decide
lemma e3_ne : ∀ d e, e3 d ≠ e1 e := by decide
lemma e3_inj : ∀ d d', d' ≠ d → e3 d ≠ e3 d' := by decide

noncomputable def dd (x y z : V 8) : ℝ :=
  dot (J x 1) y * dot (J x 2) z - dot (J x 1) z * dot (J x 2) y
noncomputable def F (c : Ix) (x y z : V 8) : ℝ :=
  (if c.1 = 0 then N x * (dot (J x 2) z * dot (J x (e3 c.2)) y - dot (J x 2) y * dot (J x (e3 c.2)) z)
   else N x * (dot (J x 1) y * dot (J x (e3 c.2)) z - dot (J x 1) z * dot (J x (e3 c.2)) y)) * (dd x y z)⁻¹

lemma recover (T : E) (x y z : V 8) (hx : x ≠ 0)
    (h0 : ∃ a b c : ℝ, U T 0 x = a • x + b • y + c • z)
    (h1 : ∃ a b c : ℝ, U T 1 x = a • x + b • y + c • z) :
    dd x y z ≠ 0 ∧ ∀ c, q (T c) x = F c x y z := by
  have hN := (N_pos hx).ne'
  obtain ⟨a0, a1, a2, h0⟩ := h0
  obtain ⟨b0, b1, b2, h1⟩ := h1
  have k0 : ∀ a, a ≠ 0 → dot (J x a) (U T 0 x) = a1 * dot (J x a) y + a2 * dot (J x a) z := by
    intro a ha
    have := J_orth x a 0
    rw [J_zero, if_neg ha] at this
    rw [h0, dot_add, dot_add, dot_smul, dot_smul, dot_smul, this]; ring
  have k1 : ∀ a, a ≠ 0 → dot (J x a) (U T 1 x) = b1 * dot (J x a) y + b2 * dot (J x a) z := by
    intro a ha
    have := J_orth x a 0
    rw [J_zero, if_neg ha] at this
    rw [h1, dot_add, dot_add, dot_smul, dot_smul, dot_smul, this]; ring
  have A1 := k0 1 (by decide)
  have A2 := k0 2 (by decide)
  have B1 := k1 1 (by decide)
  have B2 := k1 2 (by decide)
  rw [dot_U] at A1 A2 B1 B2
  simp [e1, e3, Fin.sum_univ_five] at A1 A2 B1 B2
  have hd : dd x y z ≠ 0 := by
    intro hd
    have : (N x * N x) * (N x * N x) = (a1 * b2 - a2 * b1) * dd x y z := by
      unfold dd
      linear_combination (N x * N x) * A1 + (a1 * dot (J x 1) y + a2 * dot (J x 1) z) * B2
        - (b1 * dot (J x 1) y + b2 * dot (J x 1) z) * A2
    rw [hd, mul_zero] at this
    exact hN (by simpa using this)
  refine ⟨hd, ?_⟩
  rintro ⟨e, d⟩
  have hne : e3 d ≠ 0 := e3_ne0 d
  have C0 := k0 (e3 d) hne
  have C1 := k1 (e3 d) hne
  rw [dot_U] at C0 C1
  have s0 : ∀ e, (∑ d', q (T (e, d')) x * (if e3 d = e3 d' then N x else 0)) = q (T (e, d)) x * N x := by
    intro e
    rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'
      have : e3 d ≠ e3 d' := e3_inj d d' hd'
      rw [if_neg this, mul_zero]
    · simp
  have t0 : e3 d ≠ e1 0 := e3_ne d 0
  have t1 : e3 d ≠ e1 1 := e3_ne d 1
  rw [s0, if_neg t0] at C0
  rw [s0, if_neg t1] at C1
  unfold F
  rw [← div_eq_mul_inv, eq_div_iff hd]
  apply mul_left_cancel₀ hN
  fin_cases e
  · simp only [Fin.zero_eta, if_true]
    unfold dd
    linear_combination (dot (J x 1) y * dot (J x 2) z - dot (J x 1) z * dot (J x 2) y) * C0
      - (dot (J x 2) z * dot (J x (e3 d)) y - dot (J x 2) y * dot (J x (e3 d)) z) * A1
      + (dot (J x 1) z * dot (J x (e3 d)) y - dot (J x 1) y * dot (J x (e3 d)) z) * A2
  · simp only [Fin.mk_one, one_ne_zero, if_false]
    unfold dd
    linear_combination (dot (J x 1) y * dot (J x 2) z - dot (J x 1) z * dot (J x 2) y) * C1
      - (dot (J x 2) z * dot (J x (e3 d)) y - dot (J x 2) y * dot (J x (e3 d)) z) * B1
      + (dot (J x 1) z * dot (J x (e3 d)) y - dot (J x 1) y * dot (J x (e3 d)) z) * B2

def enc : Fin 8 → Ix := ![(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2)]
lemma enc_inj : Function.Injective enc := by decide
lemma enc_ne : ∀ r, enc r ≠ (1, 4) := by decide

def BB (z : E) : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i r => z (enc r) i i
noncomputable def SS (σ : Fin 8 → Fin 8 × Fin 8) (z : E) (c : Ix) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => if i = j then F c (BB z i) (BB z (σ i).1) (BB z (σ i).2) else z c i j
noncomputable def inv (z : E) (i j : Fin 8) : ℝ := (BB z).det⁻¹ * (BB z).adjugate i j
noncomputable def ff (σ : Fin 8 → Fin 8 × Fin 8) (z : E) : E := fun c r s =>
  ∑ i, ∑ j, inv z r i * SS σ z c i j * inv z s j
def ZZ (σ : Fin 8 → Fin 8 × Fin 8) : Set E :=
  {z | z (1, 4) 0 0 = 0 ∧ (BB z).det ≠ 0 ∧ ∀ i, dd (BB z i) (BB z (σ i).1) (BB z (σ i).2) ≠ 0}

lemma diff_det (M : E → Matrix (Fin 8) (Fin 8) ℝ) (h : ∀ i j, Differentiable ℝ fun z => M z i j) :
    Differentiable ℝ fun z => (M z).det := by
  simp only [Matrix.det_apply']
  fun_prop

lemma diff_BB (i r) : Differentiable ℝ fun z : E => BB z i r := by
  simp only [BB, Matrix.of_apply]; fun_prop

lemma diff_inv (z : E) (hz : (BB z).det ≠ 0) (i j) : DifferentiableAt ℝ (fun z => inv z i j) z := by
  unfold inv
  refine DifferentiableAt.mul ((diff_det _ diff_BB z).inv hz) ?_
  simp only [Matrix.adjugate_apply]
  refine diff_det _ (fun a b => ?_) z
  by_cases h : a = j
  · subst h; simp only [Matrix.updateRow_self]; fun_prop
  · simp only [Matrix.updateRow_ne h]; exact diff_BB _ _

lemma diff_dot (i k a) : Differentiable ℝ fun z : E => dot (J (BB z i) a) (BB z k) := by
  have := diff_BB
  unfold dot
  refine Differentiable.fun_sum fun r _ => Differentiable.mul ?_ (diff_BB _ _)
  fin_cases a <;> fin_cases r <;> simp [J] <;> exact diff_BB _ _

lemma diff_N (i) : Differentiable ℝ fun z : E => N (BB z i) := by
  have := diff_BB
  unfold N dot
  fun_prop

lemma diff_F (c i j k) (z : E) (h : dd (BB z i) (BB z j) (BB z k) ≠ 0) :
    DifferentiableAt ℝ (fun z => F c (BB z i) (BB z j) (BB z k)) z := by
  have h1 := diff_dot
  have h2 := diff_N
  unfold F
  refine DifferentiableAt.mul ?_ (DifferentiableAt.inv ?_ h)
  · split_ifs
    · exact ((h2 i).mul (((h1 _ _ _).mul (h1 _ _ _)).sub ((h1 _ _ _).mul (h1 _ _ _)))) z
    · exact ((h2 i).mul (((h1 _ _ _).mul (h1 _ _ _)).sub ((h1 _ _ _).mul (h1 _ _ _)))) z
  · unfold dd
    exact (((h1 _ _ _).mul (h1 _ _ _)).sub ((h1 _ _ _).mul (h1 _ _ _))) z

lemma diff_ff (σ) : DifferentiableOn ℝ (ff σ) (ZZ σ) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_pi.mpr fun c => differentiableAt_pi.mpr fun r => differentiableAt_pi.mpr fun s => ?_
  unfold ff
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  refine ((diff_inv z hz.2.1 _ _).mul ?_).mul (diff_inv z hz.2.1 _ _)
  simp only [SS, Matrix.of_apply]
  split_ifs
  · exact diff_F _ _ _ _ z (hz.2.2 i)
  · fun_prop

open MeasureTheory in
lemma null_ZZ (σ) : (Measure.addHaar : Measure E) (ZZ σ) = 0 := by
  let l : E →ₗ[ℝ] ℝ :=
    { toFun := fun z => z (1, 4) 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hl : LinearMap.ker l ≠ ⊤ := by
    intro h
    have : (fun _ _ _ => 1 : E) ∈ LinearMap.ker l := by rw [h]; trivial
    have : (1 : ℝ) = 0 := this
    exact one_ne_zero this
  refine measure_mono_null ?_ (Measure.addHaar_submodule (Measure.addHaar : Measure E) _ hl)
  intro z hz
  exact hz.1

open MeasureTheory in
lemma exists_good : ∃ T : E, ∀ σ, T ∉ ff σ '' ZZ σ := by
  have h : (Measure.addHaar : Measure E) (⋃ σ, ff σ '' ZZ σ) = 0 := measure_iUnion_null fun σ =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (diff_ff σ) (null_ZZ σ)
  by_contra hc
  simp only [not_exists, not_forall, not_not] at hc
  have : (⋃ σ, ff σ '' ZZ σ) = Set.univ := Set.eq_univ_of_forall fun T => Set.mem_iUnion.mpr (hc T)
  rw [this] at h
  exact (isOpen_univ.measure_pos (Measure.addHaar : Measure E) Set.univ_nonempty).ne' h

lemma bad (T : E) (b : Module.Basis (Fin 8) ℝ (V 8)) (σ : Fin 8 → Fin 8 × Fin 8)
    (h : ∀ i, dd (b i) (b (σ i).1) (b (σ i).2) ≠ 0 ∧
      ∀ c, q (T c) (b i) = F c (b i) (b (σ i).1) (b (σ i).2)) : T ∈ ff σ '' ZZ σ := by
  classical
  let B : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i r => b i r
  let S : Ix → Matrix (Fin 8) (Fin 8) ℝ := fun c => B * Matrix.of (T c) * B.transpose
  let z : E := fun c i j => if i = j then (∑ r, if enc r = c then b i r else 0) else S c i j
  have hB : BB z = B := by
    ext i r
    simp [BB, z, B, enc_inj.eq_iff]
  have hBi : ∀ i, BB z i = b i := by intro i; rw [hB]; rfl
  have hdet : B.det ≠ 0 := by
    have hli : LinearIndependent ℝ B.row := b.linearIndependent
    have := Matrix.linearIndependent_rows_iff_isUnit.mp hli
    exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
  have hS : ∀ c, SS σ z c = S c := by
    intro c
    ext i j
    simp only [SS, Matrix.of_apply, hBi]
    split_ifs with hij
    · subst hij
      rw [← (h i).2 c]
      simp only [S, q, Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_comm
    · simp [z, hij]
  refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [z, enc_ne]
  · rw [hB]; exact hdet
  · intro i; simp only [hBi]; exact (h i).1
  · funext c r s
    have hinv : ∀ i j, inv z i j = B⁻¹ i j := by
      intro i j
      simp [inv, hB, Matrix.inv_def]
    have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
    have e : B⁻¹ * S c * B⁻¹.transpose = Matrix.of (T c) := by
      have h1 : B.transpose * B⁻¹.transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
      simp only [S]
      rw [Matrix.mul_assoc B, Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.mul_assoc, h1, Matrix.mul_one]
    have e' := congrFun (congrFun e r) s
    simp only [Matrix.of_apply] at e'
    rw [← e']
    simp only [ff, hinv, hS, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm

lemma coord (T : E) (b : Module.Basis (Fin 8) ℝ (V 8))
    (hb : ∀ f : Flag 8 {1}, Coordinate b f → Coordinate b (sec T f)) (i : Fin 8) :
    ∃ p : Fin 8 × Fin 8, dd (b i) (b p.1) (b p.2) ≠ 0 ∧
      ∀ c, q (T c) (b i) = F c (b i) (b p.1) (b p.2) := by
  classical
  have hne : b i ≠ 0 := b.ne_zero i
  let L : Grass 8 1 := ⟨Submodule.span ℝ {b i}, finrank_span_singleton hne⟩
  let f : Flag 8 {1} := ⟨fun k => (Finset.mem_singleton.mp k.2).symm ▸ L, by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ _
    have hi' := Finset.mem_singleton.mp hi
    have hj' := Finset.mem_singleton.mp hj
    subst hi'; subst hj'; exact le_rfl⟩
  have hf : Coordinate b f := by
    rintro ⟨k, hk⟩
    have hk' := Finset.mem_singleton.mp hk
    subst hk'
    refine ⟨{i}, by simp, ?_⟩
    simp [f, L]
  obtain ⟨t, ht, hs⟩ := hb f hf ⟨3, by simp⟩
  have hs' : Submodule.span ℝ (Set.range (fr T (b i))) = Submodule.span ℝ (b '' (t : Set (Fin 8))) := by
    rw [← hs]
    have e1 : (sec T f).1 ⟨3, by simp⟩ = g3 T L := gk3 T L (by simp)
    rw [e1, g3_eq T L (b i) hne rfl]
    rfl
  have mem : ∀ m, fr T (b i) m ∈ Submodule.span ℝ (b '' (t : Set (Fin 8))) := by
    intro m; rw [← hs']; exact Submodule.subset_span ⟨m, rfl⟩
  have hit : i ∈ t := by
    have h2 : b i ∈ Submodule.span ℝ (b '' (t : Set (Fin 8))) := mem 0
    by_contra hn
    exact b.linearIndependent.notMem_span_image (s := (t : Set (Fin 8))) (by simpa using hn) h2
  have hc : (t.erase i).card = 2 := by rw [Finset.card_erase_of_mem hit, ht]; rfl
  obtain ⟨j, k, _, hjk⟩ := Finset.card_eq_two.mp hc
  have ht' : t = {i, j, k} := by rw [← Finset.insert_erase hit, hjk]
  have ex : ∀ v ∈ Submodule.span ℝ (b '' (t : Set (Fin 8))),
      ∃ a b' c : ℝ, v = a • b i + b' • b j + c • b k := by
    intro v hv
    rw [ht'] at hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] at hv
    obtain ⟨a, b', c, h⟩ := Submodule.mem_span_triple.mp hv
    exact ⟨a, b', c, h.symm⟩
  exact ⟨(j, k), recover T _ _ _ hne (ex _ (mem 1)) (ex _ (mem 2))⟩

end OMA.D275979

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275979.main) := by
  intro H
  obtain ⟨T, hT⟩ := OMA.D275979.exists_good
  have hAB : ({1} : Finset ℕ) ⊆ {1, 3} := by decide
  obtain ⟨b, hb⟩ := H 8 {1} {1, 3} hAB (by decide) (OMA.D275979.sec T)
    (OMA.D275979.sec_cont T) (OMA.D275979.sec_inv T hAB)
  choose σ hσ using OMA.D275979.coord T b hb
  exact hT σ (OMA.D275979.bad T b σ hσ)
