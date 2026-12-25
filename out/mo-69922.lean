import OMAStatements.S_mo_69922
import Mathlib

-- ID: mo-69922
-- UTC: 2026-12-25T13:41:53Z
-- SHA: 329030e84ca7f4b7d00a27261c597ff0ed1abf7b
-- Model: GPT-6

open OMA.S_mo_69922

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_69922.main := by
  classical
  have ha : ∀ g h p, act (mul g h) p = act g (act h p) := by
    intro g h p
    ext <;> simp [act, mul] <;> ring
  have he : ∀ p, act (0, 0, 0) p = p := by
    intro p
    simp [act]
  have hi (p : ℝ × ℝ × ℝ) : Function.Injective (fun g => act g p) := by
    rintro ⟨t,m,k⟩ ⟨s,a,b⟩ h
    simp [act] at h
    obtain ⟨rfl,rfl,h⟩ := h
    simp_all only [add_left_cancel_iff, add_right_cancel_iff]
  refine ⟨ha, he, fun g p h => hi p (h.trans (he p).symm), ?_, ?_, ?_, ?_⟩
  · intro p q
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨⟨g.2.1,rfl⟩,⟨g.2.2,rfl⟩⟩
    · rintro ⟨⟨m,hm⟩,⟨k,hk⟩⟩
      refine ⟨(q.2.2 - p.2.2 - m * p.2.1,m,k), ?_⟩
      ext <;> simp [act, hm, hk] <;> ring
  · intro t s
    simp [mul]
    ring
  · intro E _ _ ρ h0 hr p
    let o : Orbit p := ⟨p, (0,0,0), he p⟩
    choose u hu using (show ∀ q : Orbit p, ∃ g, act g p = q.val from fun q => q.property)
    constructor
    · intro v
      refine ⟨fun q => ρ (u q) v, ⟨?_, ?_⟩, ?_⟩
      · intro q h
        have h1 : u q = (0,0,0) := hi p ((hu q).trans (h.trans (he p).symm))
        simp [h1,h0]
      · intro g q r h
        have h1 : u r = mul g (u q) := by
          apply hi p
          dsimp only
          rw [hu, ha, hu, h]
        dsimp only
        rw [h1,hr]
        rfl
      · rintro f ⟨hf,hg⟩
        funext q
        rw [hg (u q) o q (hu q), hf o rfl]
    · intro B hb f f' hf hf' q r
      rw [hf (u q) o q (hu q), hf' (u q) o q (hu q), hb,
        hf (u r) o r (hu r), hf' (u r) o r (hu r), hb]
  · intro n _ d
    let F (t : ℝ) := Complex.exp (2 * Real.pi * Complex.I * (d * t / n))
    have hadd (x y : ℝ) : F (x+y) = F x * F y := by
      unfold F
      rw [← Complex.exp_add, Complex.ofReal_add]
      congr 1
      ring
    have hz : F 0 = 1 := by simp [F]
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hper (z : ℤ) : F (n * (z : ℝ)) = 1 := by
      unfold F
      rw [← Complex.exp_int_mul_two_pi_mul_I (d*z)]
      congr 1
      push_cast
      field_simp
      <;> ring
    have hunit (x : ℝ) : starRingEnd ℂ (F x) * F x = 1 := by
      unfold F
      rw [← Complex.exp_conj, ← Complex.exp_add]
      convert Complex.exp_zero using 1
      have htwo : starRingEnd ℂ 2 = 2 := by rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]
      simp [htwo] <;> ring
    let T (g : Gam) (j : ZMod n) : ℝ := g.1 + (g.2.2 : ℝ) * j.val
    let ρ (g : Gam) : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) :=
      { toFun := fun v j => F (T g j) * v (j + g.2.1)
        map_add' := by intros; ext1; simp [mul_add]
        map_smul' := by intros; ext1; simp; ring }
    refine ⟨ρ, ?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext; intro v; funext j
      simp [ρ,T,hz]
    · intro g h
      apply LinearMap.ext; intro v; funext j
      have hd : (n : ℤ) ∣ ((j + (g.2.1 : ZMod n)).val : ℤ) - j.val - g.2.1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp <;> abel
      obtain ⟨z,hz'⟩ := hd
      have hj : ((j + (g.2.1 : ZMod n)).val : ℝ) - j.val - g.2.1 = n * (z : ℝ) := by
        exact_mod_cast hz'
      have ht : T g j + T h (j + g.2.1) = T (mul g h) j + n * ((z*h.2.2 : ℤ) : ℝ) := by
        simp only [T,mul,Int.cast_add,Int.cast_mul]
        linear_combination (h.2.2 : ℝ) * hj
      simp only [ρ,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply]
      rw [← mul_assoc, ← hadd, ht, hadd _ (n * ((z*h.2.2 : ℤ) : ℝ)), hper, mul_one]
      simp [mul, add_assoc]
    · intro g v w
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (g.2.1 : ZMod n))
        (fun j => starRingEnd ℂ (v j) * w j))
      apply Finset.sum_congr rfl
      intro j _
      simp only [ρ,LinearMap.coe_mk,AddHom.coe_mk,map_mul,Equiv.coe_addRight]
      rw [mul_mul_mul_comm,hunit,one_mul]
    · intro t
      apply LinearMap.ext; intro v; funext j
      simp [ρ,T,F]

