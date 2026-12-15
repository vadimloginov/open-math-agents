import OMAStatements.S_mo_428833
import Mathlib

-- Problem: mo-428833
-- Upstream: https://mathoverflow.net/questions/428833
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




open Set Topology
open OMA.S_mo_428833
namespace OMA.Aux_mo_428833

noncomputable def arc (r : ℝ) : Torus := (1, Circle.exp (Real.arccos r), 1)

lemma re_arc {r : ℝ} (h : r ∈ Icc (-1 : ℝ) 1) :
    ((arc r).2.1 : ℂ).re = r := by
  simp only [arc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos h.1 h.2]

lemma many {B : Type*} (f : Torus → B) (s : ℝ) (hs : s ≠ 0)
    (test : ∀ x y, f x = f y →
      Circle.exp (s * (x.2.1 : ℂ).re) = Circle.exp (s * (y.2.1 : ℂ).re)) :
    ¬ LocallyFew f := by
  intro hf
  obtain ⟨U, ho, hu, hfin⟩ := hf (arc 0)
  have hc : Continuous arc := by unfold arc; fun_prop
  have hn : ∀ᶠ r : ℝ in 𝓝 0, arc r ∈ U ∧ r ∈ Icc (-1 : ℝ) 1 ∧
      s * r ∈ Icc (-1 : ℝ) 1 := by
    have hm : Continuous (fun r : ℝ => s * r) := by fun_prop
    have hi : Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
    have hj : Icc (-1 : ℝ) 1 ∈ 𝓝 (s * 0) := by simp
    exact Filter.Eventually.and (hc.continuousAt (ho.mem_nhds hu))
      (Filter.Eventually.and hi (hm.continuousAt hj))
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp hn
  have hp (r : ℝ) (hr : r ∈ Ioo 0 ε) := hb (show r ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2)
  apply Ioo_infinite he
  refine Set.Finite.of_injOn (t := f '' U) (s := Ioo 0 ε) (f := fun r => f (arc r))
    (fun r hr => ⟨arc r, (hp r hr).1, rfl⟩) ?_ hfin
  intro r hr t ht h
  have e := test (arc r) (arc t) h
  rw [re_arc (hp r hr).2.1, re_arc (hp t ht).2.1] at e
  exact mul_left_cancel₀ hs (Circle.exp_injOn_Icc
    (by linarith [Real.pi_gt_three] : (1 : ℝ) - -1 < 2 * Real.pi)
    (hp r hr).2.2 (hp t ht).2.2 e)

lemma fixed (a : Cylinder) (x : Torus) :
    turn a x = x ↔ a.1 * Circle.exp (a.2 * (x.2.1 : ℂ).re) = 1 := by
  simp [turn, Prod.ext_iff]

variable {G S X : Type*} [Group G] [MulAction G S] [MulAction G X]

lemma full (cy : CyclicOrderTest G S) (x : X) (F : Finset S) (hc : F.card ≤ 3)
    (lo : ∀ g : G, Fix F g → g • x = x)
    (hi : ∀ g : G, g • x = x → Preserve F g)
    (h : G) (hx : h • x = x) (a : S) (ha : a ∈ F) (hm : h • a ≠ a)
    (g : G) (hg : Preserve F g) : g • x = x := by
  classical
  have step (k : G) (hk : Preserve F k) (e : k • a = h • a) : k • x = x := by
    have p : Preserve F (h⁻¹ * k) := by
      intro b
      rw [mul_smul, ← hi h hx (h⁻¹ • (k • b)), smul_inv_smul, hk b]
    have q := lo _ (cy F hc _ p a ha (by rw [mul_smul, e, inv_smul_smul]))
    rw [mul_smul, inv_smul_eq_iff, hx] at q
    exact q
  by_cases e : g • a = a
  · exact lo _ (cy F hc g hg a ha e)
  by_cases d : g • a = h • a
  · exact step g hg d
  have hb := (hi h hx a).mpr ha
  have j : g • (h • a) ≠ h • a := fun eq => e (cy F hc g hg _ hb eq a ha)
  have l : g • (h • a) ≠ g • a := fun eq => hm (MulAction.injective g eq)
  have z : g • (h • a) = a := by
    by_contra ne
    have sub : ({g • (h • a), g • a, h • a, a} : Finset S) ⊆ F := by
      intro b hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact (hg _).mpr hb
      · exact (hg _).mpr ha
      · exact hb
      · exact ha
    have b := Finset.card_le_card sub
    simp [l, j, ne, d, e, hm] at b
    omega
  have p : Preserve F g⁻¹ := by
    intro b
    rw [← hg (g⁻¹ • b), smul_inv_smul]
  have q := step g⁻¹ p (inv_smul_eq_iff.mpr z.symm)
  exact (inv_smul_eq_iff.mp q).symm

lemma transport (F D : Finset S) (t g : G) (ht : ∀ a : S, t • a ∈ D ↔ a ∈ F) :
    (Fix F g ↔ Fix D (t*g*t⁻¹)) ∧ (Preserve F g ↔ Preserve D (t*g*t⁻¹)) := by
  have e (a : S) : (t*g*t⁻¹) • (t • a) = t • (g • a) := by
    rw [mul_smul, inv_smul_smul, mul_smul]
  constructor
  · constructor
    · intro h b
      obtain ⟨a, rfl⟩ := MulAction.surjective t b
      intro ha
      rw [e, h a ((ht a).mp ha)]
    · intro h a ha
      have q := h _ ((ht a).mpr ha)
      rw [e] at q
      exact MulAction.injective t q
  · constructor
    · intro h b
      obtain ⟨a, rfl⟩ := MulAction.surjective t b
      rw [e, ht, ht, h a]
    · intro h a
      have q := h (t • a)
      rw [e, ht, ht] at q
      exact q

end OMA.Aux_mo_428833
open OMA.Aux_mo_428833

theorem OMA.solution : type_of% @OMA.S_mo_428833.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ S _ X _ cy tr sup
    obtain ⟨std, st⟩ := tr
    refine ⟨![{g | Fix (std 1) g}, {g | Fix (std 2) g}, {g | Fix (std 3) g},
      {g | Preserve (std 2) g}, {g | Preserve (std 3) g}], ?_⟩
    intro x
    obtain ⟨F, hn, hc, lo, hi⟩ := sup x
    obtain ⟨t, ht⟩ := st F hn hc
    have pos := Finset.card_pos.mpr hn
    by_cases h : ∀ g : G, g • x = x → Fix F g
    · have eq (g : G) : g • x = x ↔ Fix (std F.card) (t*g*t⁻¹) :=
        Iff.trans ⟨h g, lo g⟩ (transport _ _ t g ht).1
      rcases (show F.card = 1 ∨ F.card = 2 ∨ F.card = 3 by omega) with e | e | e
      · rw [e] at eq
        exact ⟨0,t,eq⟩
      · rw [e] at eq
        exact ⟨1,t,eq⟩
      · rw [e] at eq
        exact ⟨2,t,eq⟩
    · unfold OMA.S_mo_428833.Fix at h
      push Not at h
      obtain ⟨k, hk, a, ha, ne⟩ := h
      have two : 1 < F.card := Finset.one_lt_card.mpr
        ⟨k • a, (hi k hk a).mpr ha, a, ha, ne⟩
      have eq (g : G) : g • x = x ↔ Preserve (std F.card) (t*g*t⁻¹) :=
        Iff.trans ⟨hi g, full cy x F hc lo hi k hk a ha ne g⟩ (transport _ _ t g ht).2
      rcases (show F.card = 2 ∨ F.card = 3 by omega) with e | e
      · rw [e] at eq
        exact ⟨3,t,eq⟩
      · rw [e] at eq
        exact ⟨4,t,eq⟩
  · intro A inst act
    apply many _ 1 one_ne_zero
    intro x y he
    obtain ⟨a⟩ := inst
    have hm : (act a x.1, x.2) ∈ range (fun g => (act g y.1, y.2)) :=
      he ▸ (show (act a x.1, x.2) ∈ range (fun g => (act g x.1, x.2)) from ⟨a,rfl⟩)
    obtain ⟨b,hb⟩ := hm
    have e : y.2 = x.2 := (Prod.mk.inj hb).2
    rw [e]
  · unfold turn
    fun_prop
  · intro x
    simp [turn]
  · intro a b x
    simp only [turn, add_mul, Circle.exp_add]
    congr 1
    ac_rfl
  · intro a h
    have q (x : Torus) := (fixed a x).mp (h x)
    have hz : a.2 = 0 := by
      by_contra ne
      apply many (fun _ => ()) a.2 ne
      · intro x y _
        exact mul_left_cancel ((q x).trans (q y).symm)
      · intro x
        exact ⟨univ, isOpen_univ, mem_univ _, Set.toFinite _⟩
    exact Prod.ext (by simpa [hz] using q (1,1,1)) hz
  · intro x
    let z := Circle.exp 1
    have hz : z ≠ 1 := by
      intro eq
      have bad := Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three] : (1 : ℝ) - 0 < 2 * Real.pi)
        (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) (eq.trans Circle.exp_zero.symm)
      exact one_ne_zero bad
    exact ⟨(z,0), fun h => hz (by simpa using (fixed _ _).mp h)⟩
  · intro x y
    constructor
    · rintro ⟨g,rfl⟩
      rfl
    · intro h
      refine ⟨(y.1 / x.1, 0), Prod.ext ?_ h.symm⟩
      simp [turn]
  · intro x s
    exact ⟨(Circle.exp (s * (x.2.1 : ℂ).re))⁻¹, (fixed _ _).mpr (inv_mul_cancel _)⟩
  · apply many _ 1 one_ne_zero
    intro x y h
    let a : Cylinder := ((Circle.exp (1 * (x.2.1 : ℂ).re))⁻¹, 1)
    have hx : a.1 * Circle.exp (a.2 * (x.2.1 : ℂ).re) = 1 := inv_mul_cancel _
    have hy : a ∈ stabilizer y := h ▸ (show a ∈ stabilizer x from (fixed a x).mpr hx)
    exact mul_left_cancel (hx.trans ((fixed a y).mp hy).symm)
