import OMAStatements.S_mo_300649
import Mathlib

-- Problem: mo-300649
-- Upstream: https://mathoverflow.net/questions/300649
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_300649
open WeierstrassCurve Polynomial
variable {k : Type*} [Field k]

lemma twist [IsAlgClosed k] (a b q : k) (hq : q ≠ 0) :
    ∃ C : VariableChange k, C • (⟨0,0,0,a,b⟩ : WeierstrassCurve k) =
      ⟨0,0,0,a*q^2,b*q^3⟩ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q (show 0 < 2 by decide)
  subst q
  have hn : r ≠ 0 := by contrapose! hq; simp [hq]
  refine ⟨⟨(Units.mk0 r hn)⁻¹,0,0,0⟩, ?_⟩
  rw [variableChange_def]
  simp
  ring_nf; trivial

lemma hasse (p : ℕ) (hp : p % 4 = 3) :
    ((X ^ 3 - X : Polynomial k) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  rw [sub_eq_add_neg, add_pow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hn : p - 1 ≠ 3*i + ((p-1)/2 - i) := by omega
  rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_left_comm, ← pow_add,
    mul_comm, ← mul_assoc, ← map_natCast (C : k →+* Polynomial k),
    ← map_one (C : k →+* Polynomial k), ← map_neg, ← map_pow, ← map_mul,
    coeff_C_mul, coeff_X_pow, if_neg hn, mul_zero]

lemma jval (W : WeierstrassCurve k) [W.IsElliptic] (v : k)
    (h : W.c₄ ^ 3 = W.Δ * v) : W.j = v := by
  rw [j, h, ← coe_Δ', ← mul_assoc, Units.inv_mul, one_mul]

lemma roots [IsAlgClosed k] (h2 : (2:k) ≠ 0) :
    ∃ ζ : Fin 4 ↪ k, ∀ i, ζ i ^ 4 = -1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1:k) (show 0 < 4 by decide)
  have hd : orderOf r ∣ 8 := orderOf_dvd_of_pow_eq_one (by
    rw [show 8 = 4*2 by decide, pow_mul, hr]; ring)
  have hn : ¬ orderOf r ∣ 4 := by
    intro h
    have e := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hr] at e
    exact h2 (by linear_combination -e)
  have he : orderOf r = 8 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
    generalize orderOf r = n at *
    interval_cases n <;> norm_num at *
  have hprim : IsPrimitiveRoot r 8 := he ▸ IsPrimitiveRoot.orderOf r
  refine ⟨⟨fun i => r ^ (2*i.val+1), ?_⟩, ?_⟩
  · intro i j h
    have := hprim.pow_inj (i := 2*i.val+1) (j := 2*j.val+1) (by omega) (by omega) h
    exact Fin.ext (by omega)
  · intro i
    change (r ^ (2*i.val+1)) ^ 4 = -1
    rw [← pow_mul, mul_comm, pow_mul, hr, pow_add, pow_mul]
    simp

noncomputable def pencil (u : k) : WeierstrassCurve k :=
  ⟨0, -12 * u ^ 6, 0, 48 * u ^ 3 * (u ^ 9 - u), -64 * (u ^ 9 - u) ^ 2⟩

lemma disc (u : k) : (pencil u).Δ = -1769472 * u ^ 4 * (u ^ 8 - 1) ^ 2 := by
  simp only [pencil, Δ, b₂, b₄, b₆, b₈]
  ring

lemma smooth (h2 : (2:k) ≠ 0) (h3 : (3:k) ≠ 0) (u : k) (hu : u ≠ 0)
    (hu' : u^8 ≠ 1) :
    ∃ h : (pencil u).IsElliptic,
      @WeierstrassCurve.j k _ (pencil u) h = -6912 * u ^ 8 / (u ^ 8 - 1) ^ 2 := by
  have hn := sub_ne_zero.mpr hu'
  have hc : (1769472:k) ≠ 0 := by
    rw [show (1769472:k) = 2^16 * 3^3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have he : (pencil u).IsElliptic := by
    constructor
    rw [disc, isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero _ hu)) (pow_ne_zero _ hn)
  refine ⟨he, jval _ _ ?_⟩
  rw [disc]
  simp only [pencil, c₄, b₂, b₄]
  field_simp
  ring

lemma vary [IsAlgClosed k] (h2 : (2:k) ≠ 0) (h3 : (3:k) ≠ 0) :
    ∃ (x y : k) (hx : (pencil x).IsElliptic) (hy : (pencil y).IsElliptic),
      @WeierstrassCurve.j k _ (pencil x) hx ≠ @WeierstrassCurve.j k _ (pencil y) hy := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (2:k) (show 0 < 8 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-1:k) (show 0 < 8 by decide)
  obtain ⟨ex, jx⟩ := smooth h2 h3 x (by intro h; subst x; simp at hx; exact h2 hx.symm)
    (by rw [hx]; intro h; exact one_ne_zero (by linear_combination h))
  obtain ⟨ey, jy⟩ := smooth h2 h3 y (by intro h; subst y; simp at hy)
    (by rw [hy]; intro h; exact h2 (by linear_combination -h))
  refine ⟨x,y,ex,ey,?_⟩
  rw [jx, jy, hx, hy, show (2:k)-1 = 1 by ring, show (-1:k)-1 = -2 by ring]
  intro e
  field_simp at e
  apply mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 5 h3)
  linear_combination -e

lemma splitPlane (h2 : (2:k) ≠ 0) (ζ : k) (hz : ζ^4 = -1) (u y z t : k) :
    let w := z - ζ*t
    let Y := ζ*y + u*w/2
    let T := ζ*t + w/2
    (ζ*y+u*w)^4 + y^4 + z^4 + t^4 = w*(4*T^3+T*w^2+4*u*Y^3+u^3*Y*w^2) := by
  dsimp only
  generalize hw : z - ζ*t = w
  rw [show z = w + ζ*t by linear_combination hw]
  field_simp
  linear_combination 8*(y^4+t^4)*hz

lemma chart (u T w : k) (hs : T+u^3 ≠ 0)
    (h : 4*T^3+T*w^2+4*u+u^3*w^2 = 0) :
    let x := 4*(u^9-u)*(T+u^3)⁻¹
    let y := 4*(u^9-u)*w*(T+u^3)⁻¹
    y^2 = x^3+(pencil u).a₂*x^2+(pencil u).a₄*x+(pencil u).a₆ := by
  simp only [pencil]
  field_simp
  linear_combination 16*(u^9-u)^2*h

end OMA.Aux_mo_300649

open OMA.Aux_mo_300649 WeierstrassCurve

theorem OMA.solution : type_of% @OMA.S_mo_300649.main := by
  intro k _ _ p hp _ hmod
  have h2 : (2:k) ≠ 0 := by
    have hn : ¬ p ∣ 2 := by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using mt (CharP.cast_eq_zero_iff k p 2).mp hn
  have h4 : (4:k) ≠ 0 := by
    rw [show (4:k) = 2^2 by ring]
    exact pow_ne_zero _ h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z t
    simp [h4]
  · obtain ⟨ζ, hz⟩ := roots h2
    refine ⟨ζ, hz, ?_⟩
    intro a b s w
    simp only [mul_pow, hz]
    exact ⟨by ring, by ring, by ring⟩
  · intro ζ hz E
    refine ⟨splitPlane h2 ζ hz, ?_, disc, ?_, ?_⟩
    · intro u T w s hs h
      exact chart u T w hs h
    · intro hn
      have h3 : (3:k) ≠ 0 := by
        have hd : ¬ p ∣ 3 := by intro h; have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
        simpa using mt (CharP.cast_eq_zero_iff k p 3).mp hd
      exact ⟨smooth h2 h3, vary h2 h3⟩
    · intro he u
      have h3 : (3:k) = 0 := by subst p; simpa using CharP.cast_eq_zero k 3
      change (pencil u).Δ = 0
      rw [disc, show (1769472:k) = 2^16 * 3^3 by ring, h3]
      ring
  · intro E₀ W
    have hd (u : k) : (W u).Δ = 64 * (u^3-u)^6 := by
      simp only [W, Δ, b₂, b₄, b₆, b₈]
      ring
    refine ⟨hd, ?_, hasse p hmod⟩
    intro u hu
    have he : (W u).IsElliptic := by
      constructor
      rw [hd, isUnit_iff_ne_zero, show (64:k) = 2^6 by ring]
      exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hu)
    refine ⟨he, jval _ _ ?_, ?_⟩
    · rw [hd]
      simp only [W, c₄, b₂, b₄]
      ring
    · simpa [E₀, W] using twist (-1) 0 _ hu
  · intro a b Q W₀ W h₀
    refine ⟨?_, ?_, ?_⟩
    · intro u
      simp only [W, W₀, Δ, b₂, b₄, b₆, b₈]
      ring
    · intro u hu
      obtain ⟨C, hc⟩ : ∃ C : VariableChange k, C • W₀ = W u := twist a b _ hu
      generalize W u = V at hc ⊢
      subst V
      exact ⟨inferInstance, variableChange_j W₀ C, C, rfl⟩
    · intro u x v w hv hw
      simp only [W, mul_pow, hv, hw]
      ring
