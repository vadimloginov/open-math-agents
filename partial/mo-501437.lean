import OMAStatements.S_mo_501437
import Mathlib

-- ID: mo-501437
-- UTC: 2026-12-23T10:47:25Z
-- SHA: 4b0679fd624080b9b03346808e76eb4ec5701904
-- Upstream: 810ccfc210aef877c03d92c0dca6d871bf41bb73
-- Model: GPT-6

open OMA.S_mo_501437
set_option maxHeartbeats 850000
variable {k : Type} [Field k]
-- The common lift below computes both projections for arbitrary fractions.
-- Remaining goals include injectivity of cechPiI, surjectivity onto the
-- target, and the normalized isomorphism with InvPoly.
theorem OMA.partial_1 (u v : PolyR k) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (x₁ k * v - u * y₁ k) ^ (a+b-1) =
    transA k u v a b * x₁ k ^ a + transB k u v a b * y₁ k ^ b := by
  let X := x₁ k
  let Y := y₁ k
  let n := a+b-1
  let F := fun i : ℕ => (X*v)^i * (-u*Y)^(n-i) * (n.choose i : PolyR k)
  have he : x₁ k * v - u * y₁ k = X*v + -u*Y := by rw [neg_mul, sub_eq_add_neg]
  rw [he, add_pow]
  change ∑ i ∈ Finset.range (n+1), F i = _
  rw [show n+1 = a+b by unfold n; omega]
  have hs := Finset.sum_range_add_sum_Ico F (show a ≤ a+b by omega)
  rw [← hs, add_comm (∑ i ∈ Finset.range a, F i)]
  unfold transA transB
  rw [Finset.sum_mul, Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    have H := (Finset.mem_Ico.mp hi).1
    have G : X^i = X^(i-a)*X^a := by rw [← pow_add, Nat.sub_add_cancel H]
    unfold F
    rw [mul_pow, mul_pow, G]
    dsimp only [n,X,Y]
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    have H := Finset.mem_range.mp hi
    have G : Y^(n-i) = Y^(a-1-i)*Y^b := by
      rw [← pow_add, show n-i = a-1-i+b by unfold n; omega]
    unfold F
    rw [mul_pow, mul_pow, G]
    dsimp only [n,X,Y]
    ring

theorem OMA.partial_2 (t u v w z d : FracR k)
    (ht : t ∈ locSub (x₁ k * y₁ k * Δ₂₃ k))
    (hu : u ∈ locSub (x₁ k * Δ₂₃ k * Δ₁₂ k))
    (hv : v ∈ locSub (x₁ k * Δ₂₃ k * Δ₁₃ k))
    (hw : w ∈ locSub (y₁ k * Δ₂₃ k * Δ₁₂ k))
    (hz : z ∈ locSub (y₁ k * Δ₂₃ k * Δ₁₃ k))
    (hd : d ∈ locSub (Δ₂₃ k * Δ₁₂ k * Δ₁₃ k))
    (e : w - u = t) (f : z - v = t) (g : w - z = d) :
    ∃ α : Cech5H3S k, cechPiI k α = Submodule.Quotient.mk ⟨t, ht⟩ ∧
      cechPiJ k α = Submodule.Quotient.mk ⟨d, hd⟩ := by
  let A : Idx3 → FracR k := fun p =>
    match p.val with
    | (0,1,2) => t
    | (0,2,3) => u
    | (0,2,4) => v
    | (1,2,3) => w
    | (1,2,4) => z
    | (2,3,4) => d
    | _ => 0
  have h : A ∈ Cech5Z3 (genS k) := by
    constructor
    · rintro ⟨⟨i,j,l⟩, hij, hjl⟩
      change i < j at hij
      change j < l at hjl
      have cases : (i = 0 ∧ j = 1 ∧ l = 2) ∨
          (i = 0 ∧ j = 1 ∧ l = 3) ∨
          (i = 0 ∧ j = 1 ∧ l = 4) ∨
          (i = 0 ∧ j = 2 ∧ l = 3) ∨
          (i = 0 ∧ j = 2 ∧ l = 4) ∨
          (i = 0 ∧ j = 3 ∧ l = 4) ∨
          (i = 1 ∧ j = 2 ∧ l = 3) ∨
          (i = 1 ∧ j = 2 ∧ l = 4) ∨
          (i = 1 ∧ j = 3 ∧ l = 4) ∨
          (i = 2 ∧ j = 3 ∧ l = 4) := by
        revert i j l
        decide
      rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ht
      · exact (locSub _).zero_mem
      · exact (locSub _).zero_mem
      · exact hu
      · exact hv
      · exact (locSub _).zero_mem
      · exact hw
      · exact hz
      · exact (locSub _).zero_mem
      · exact hd
    intro i j l m hij hjl hlm
    have cases : (i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3) ∨
        (i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 4) ∨
        (i = 0 ∧ j = 1 ∧ l = 3 ∧ m = 4) ∨
        (i = 0 ∧ j = 2 ∧ l = 3 ∧ m = 4) ∨
        (i = 1 ∧ j = 2 ∧ l = 3 ∧ m = 4) := by
      revert i j l m
      decide
    rcases cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · change w - u + 0 - t = 0
      rw [e]; ring
    · change z - v + 0 - t = 0
      rw [f]; ring
    · change (0 : FracR k) - 0 + 0 - 0 = 0
      ring
    · change d - 0 + v - u = 0
      linear_combination e - f - g
    · change d - 0 + z - w = 0
      linear_combination -g
  exact ⟨Submodule.Quotient.mk ⟨A,h⟩, rfl, rfl⟩

local notation "ι" => algebraMap (PolyR k) (FracR k)

theorem OMA.partial_3 (x y z r : PolyR k) (a b c : ℕ)
    (hx : ι x ≠ 0) (hy : ι y ≠ 0) (hz : ι z ≠ 0) :
    ∃ h : ι r / (ι x ^ a * ι y ^ b * ι z ^ c) ∈ locSub (x*y*z),
      cech3Class x y z r a b c = Submodule.Quotient.mk ⟨_,h⟩ := by
  let m := max a (max b c)
  have E : ι r / (ι x ^ a * ι y ^ b * ι z ^ c) =
      ι (r * x ^ (m-a) * y ^ (m-b) * z ^ (m-c)) / ι (x*y*z) ^ m := by
    simp only [map_mul, map_pow, mul_pow]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    calc
      _ = ι r * (ι x ^ (m-a+a) * ι y ^ (m-b+b) * ι z ^ (m-c+c)) := by
        have ha : a ≤ m := by unfold m; omega
        have hb : b ≤ m := by unfold m; omega
        have hc : c ≤ m := by unfold m; omega
        rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]
      _ = _ := by simp only [pow_add]; ring
  refine ⟨⟨_,m,E⟩, ?_⟩
  unfold cech3Class
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext E.symm

theorem OMA.partial_4 {K : Type} [Field K] (R X Y D P Q A B C E : K)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hd : D ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (e : P = A*X+B*Y) (f : Q = C*X+E*Y) :
    R*A/(Y*D*P) - -(R*B/(X*D*P)) = R/(X*Y*D) ∧
    R*C/(Y*D*Q) - -(R*E/(X*D*Q)) = R/(X*Y*D) ∧
    R*A/(Y*D*P) - R*C/(Y*D*Q) = R*(A*E-B*C)/(D*P*Q) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    rw [e]
    ring
  · field_simp
    rw [f]
    ring
  · field_simp
    rw [e,f]
    ring

theorem OMA.partial_5 (r : PolyR k) (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ α : Cech5H3S k,
      cechPiI k α = cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) r a b c ∧
      cechPiJ k α = cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)
        (r * transDet k a b) c (a+b-1) (a+b-1) := by
  have nz (p : PolyR k) (h : p ≠ 0) : ι p ≠ 0 := fun e =>
    h (IsFractionRing.injective (PolyR k) (FracR k) (e.trans (map_zero _).symm))
  have hx := nz (x₁ k) (MvPolynomial.X_ne_zero 0)
  have hy := nz (y₁ k) (MvPolynomial.X_ne_zero 3)
  have hd := nz (Δ₂₃ k) (by
    intro h
    have H := congrArg (MvPolynomial.eval ![0, (1 : k), 0, 0, 0, 1]) h
    simp [Δ₂₃, x₂, x₃, y₂, y₃] at H)
  have hp := nz (Δ₁₂ k) (by
    intro h
    have H := congrArg (MvPolynomial.eval ![(1 : k), 0, 0, 0, 1, 0]) h
    simp [Δ₁₂, x₁, x₂, y₁, y₂] at H)
  have hq := nz (Δ₁₃ k) (by
    intro h
    have H := congrArg (MvPolynomial.eval ![(1 : k), 0, 0, 0, 0, 1]) h
    simp [Δ₁₃, x₁, x₃, y₁, y₃] at H)
  let n := a+b-1
  let A := transA k (x₂ k) (y₂ k) a b
  let B := transB k (x₂ k) (y₂ k) a b
  let C := transA k (x₃ k) (y₃ k) a b
  let E := transB k (x₃ k) (y₃ k) a b
  obtain ⟨ht,et⟩ := OMA.partial_3 _ _ _ r a b c hx hy hd
  obtain ⟨hd',ed⟩ := OMA.partial_3 _ _ _ (r * transDet k a b) c n n hd hp hq
  obtain ⟨hu,_⟩ := OMA.partial_3 _ _ _ (r*B) a c n hx hd hp
  obtain ⟨hv,_⟩ := OMA.partial_3 _ _ _ (r*E) a c n hx hd hq
  obtain ⟨hw,_⟩ := OMA.partial_3 _ _ _ (r*A) b c n hy hd hp
  obtain ⟨hz,_⟩ := OMA.partial_3 _ _ _ (r*C) b c n hy hd hq
  have ep : Δ₁₂ k ^ n = A * x₁ k ^ a + B * y₁ k ^ b :=
    OMA.partial_1 _ _ a b ha hb
  have eq : Δ₁₃ k ^ n = C * x₁ k ^ a + E * y₁ k ^ b :=
    OMA.partial_1 _ _ a b ha hb
  have e := congrArg (algebraMap (PolyR k) (FracR k)) ep
  have f := congrArg (algebraMap (PolyR k) (FracR k)) eq
  simp only [map_add, map_mul, map_pow] at e f
  obtain ⟨e₁,e₂,e₃⟩ := OMA.partial_4 (ι r) _ _ _ _ _ (ι A) (ι B) (ι C) (ι E)
    (pow_ne_zero a hx) (pow_ne_zero b hy) (pow_ne_zero c hd)
    (pow_ne_zero n hp) (pow_ne_zero n hq) e f
  rw [et, ed]
  apply OMA.partial_2 _ _ _ _ _ _ ht (neg_mem hu) (neg_mem hv) hw hz hd'
  · simp only [map_mul]; exact e₁
  · simp only [map_mul]; exact e₂
  · unfold transDet
    simp only [map_mul, map_sub]
    exact e₃

theorem OMA.partial_6 (k : Type) [Field k] : Function.Surjective (cechPiI k) := by
  intro s
  unfold CechH3 at s
  obtain ⟨⟨t,ht⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ s
  obtain ⟨r,m, rfl⟩ := ht
  by_cases hm : m = 0
  · subst m
    refine ⟨0, ?_⟩
    rw [map_zero]
    symm
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply Submodule.mem_comap.mpr
    apply Submodule.mem_sup_right
    exact ⟨r,0,by simp⟩
  obtain ⟨α,h,_⟩ := OMA.partial_5 r m m m (by omega) (by omega)
  refine ⟨α,h.trans ?_⟩
  unfold cech3Class
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp

open MvPolynomial in
theorem OMA.partial_7  :
    cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 1 ≠ 0 := by
  let x := x₁ k
  let y := y₁ k
  let z := Δ₂₃ k
  have hx : x ≠ 0 := X_ne_zero 0
  have hy : y ≠ 0 := X_ne_zero 3
  have hz : z ≠ 0 := by
    intro h
    have H := congrArg (MvPolynomial.eval ![0, (1 : k), 0, 0, 0, 1]) h
    simp [z, Δ₂₃, x₂, x₃, y₂, y₃] at H
  have nz (p : PolyR k) (h : p ≠ 0) : ι p ≠ 0 := fun e =>
    h (IsFractionRing.injective (PolyR k) (FracR k) (e.trans (map_zero _).symm))
  intro h
  have hm := (Submodule.Quotient.mk_eq_zero _).mp h
  change ι (1 * x ^ (1-1 : ℕ) * y ^ (1-1 : ℕ) * z ^ (1-1 : ℕ)) /
    ι (x*y*z) ^ 1 ∈ locSub (x*y) ⊔ locSub (x*z) ⊔ locSub (y*z) at hm
  simp only [Nat.sub_self, pow_zero, mul_one, pow_one, map_one] at hm
  obtain ⟨s,hs,t,ht,e⟩ := Submodule.mem_sup.mp hm
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨p,a,rfl⟩ := hu
  obtain ⟨q,b,rfl⟩ := hv
  obtain ⟨r,c,rfl⟩ := ht
  let n := a+b+c
  have clearD (g d w : PolyR k) (i : ℕ) (hi : i ≤ n+1)
      (hg : g ≠ 0) (he : x*y*z = g*d) :
      ι w / ι g ^ i * ι (x*y*z) ^ (n+1) =
      ι (w * g ^ (n+1-i) * d ^ (n+1)) := by
    rw [he, map_mul, mul_pow, show ι g ^ (n+1) = ι g ^ i * ι g ^ (n+1-i) from
      by rw [← pow_add, Nat.add_sub_of_le hi]]
    simp only [map_mul, map_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero i (nz g hg))]
  have E := congrArg (fun w : FracR k => w * ι (x*y*z) ^ (n+1)) e
  rw [add_mul, add_mul, clearD (x*y) z p a (by unfold n; omega) (mul_ne_zero hx hy) rfl,
    clearD (x*z) y q b (by unfold n; omega) (mul_ne_zero hx hz) (by ring),
    clearD (y*z) x r c (by unfold n; omega) (mul_ne_zero hy hz) (by ring),
    pow_succ (ι (x*y*z)) n, mul_comm (ι (x*y*z) ^ n), ← mul_assoc, div_mul_cancel₀ _ (nz _ (mul_ne_zero (mul_ne_zero hx hy) hz)),
    one_mul, ← map_pow, ← map_add, ← map_add] at E
  have H := IsFractionRing.injective (PolyR k) (FracR k) E
  let F : PolyR k →+* PolyR k := eval₂Hom (C : k →+* PolyR k) ![X 0,1,0,X 1,0,X 2]
  have F0 : F x = X 0 := by simp [F, x, x₁]
  have F1 : F y = X 1 := by simp [F, y, y₁]
  have F2 : F z = X 2 := by simp [F, z, Δ₂₃, x₂,x₃,y₂,y₃]
  have L := congrArg F H
  simp only [map_add, map_mul, map_pow, F0, F1, F2, mul_pow] at L
  let m : Fin 6 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 n + Finsupp.single 2 n
  have vanish (i : Fin 6) (hi : m i = n) (w : PolyR k) :
      coeff m (w * X i ^ (n+1)) = 0 := by
    rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
    rw [Finsupp.single_le_iff, hi]
    omega
  have T := congrArg (coeff m) L
  rw [coeff_add, coeff_add, vanish 2 (by simp [m]), vanish 1 (by simp [m]),
      vanish 0 (by simp [m])] at T
  simp [X_pow_eq_monomial, monomial_mul, coeff_monomial, m] at T

theorem OMA.partial_8 (Φ : CechH3 (x₁ k) (y₁ k) (Δ₂₃ k) →ₗ[PolyR k]
    CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)) (h : Φ.comp (cechPiI k) = cechPiJ k) :
    (∀ r a b c, 1 ≤ a → 1 ≤ b →
      Φ (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) r a b c) =
        cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) (r * transDet k a b) c (a+b-1) (a+b-1)) ∧
    (∀ Ψ : CechH3 (x₁ k) (y₁ k) (Δ₂₃ k) →ₗ[PolyR k] CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k),
      Ψ.comp (cechPiI k) = cechPiJ k → Ψ = Φ) := by
  constructor
  · intro r a b c ha hb
    obtain ⟨α,hI,hJ⟩ := OMA.partial_5 r a b c ha hb
    rw [← hI, ← hJ, ← LinearMap.comp_apply, h]
  · intro Ψ hΨ
    apply LinearMap.ext
    intro x
    obtain ⟨α,rfl⟩ := OMA.partial_6 k x
    exact LinearMap.congr_fun (hΨ.trans h.symm) α

theorem OMA.partial_9 (Φ : CechH3 (x₁ k) (y₁ k) (Δ₂₃ k) →ₗ[PolyR k]
    CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)) (h : Φ.comp (cechPiI k) = cechPiJ k) :
    ¬ Function.Injective Φ ∧
    Φ (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 1) = 0 ∧
    Φ (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 2) =
      cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 := by
  have det : 1 * transDet k 1 1 = Δ₂₃ k := by
    simp [transDet, transA, transB, Δ₂₃, show Finset.Ico 1 (1+1 : ℕ) = {1} by decide]
    ring
  have hd : ι (Δ₂₃ k) ≠ 0 := by
    intro e
    have H := IsFractionRing.injective (PolyR k) (FracR k) (e.trans (map_zero _).symm)
    have E := congrArg (MvPolynomial.eval ![0, (1 : k), 0, 0, 0, 1]) H
    simp [Δ₂₃, x₂,x₃,y₂,y₃] at E
  have F := (OMA.partial_8 Φ h).1 1 1 1
  have z : Φ (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 1) = 0 := by
    rw [F 1 le_rfl le_rfl, det]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply Submodule.mem_comap.mpr
    apply Submodule.mem_sup_right
    refine ⟨1,1,?_⟩
    simp only [Submodule.subtype_apply, show 1+1-1 = (1:ℕ) by decide, max_self,
      Nat.sub_self, pow_zero, mul_one, pow_one, map_mul, map_one]
    rw [mul_assoc, ← one_mul (ι (Δ₂₃ k))] 
    simpa [mul_comm] using mul_div_mul_right (1 : FracR k) (ι (Δ₁₂ k) * ι (Δ₁₃ k)) hd
  refine ⟨fun hinj => OMA.partial_7 (k := k) (hinj (z.trans (map_zero Φ).symm)),z,?_⟩
  rw [F 2 le_rfl le_rfl, det]
  unfold cech3Class
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  let a := ι (Δ₂₃ k * Δ₁₂ k * Δ₁₃ k)
  change ι (Δ₂₃ k * Δ₂₃ k ^ 0 * Δ₁₂ k ^ 1 * Δ₁₃ k ^ 1) / a ^ 2 =
    ι (1 * Δ₂₃ k ^ 0 * Δ₁₂ k ^ 0 * Δ₁₃ k ^ 0) / a ^ 1
  simp only [pow_zero, mul_one, pow_one, map_one]
  change a / a ^ 2 = 1 / a
  by_cases ha : a = 0
  · rw [ha]; simp
  · field_simp

