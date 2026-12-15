import OMAStatements.S_mo_56242
import Mathlib

-- Problem: mo-56242
-- Upstream: https://mathoverflow.net/questions/56242
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_56242
open OMA.S_mo_56242 Matrix UpperHalfPlane ModularForm EisensteinSeries SlashAction Filter CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section

def z (n : ℕ) : ℍ := ⟨((n : ℂ) + 1) * Complex.I, by simp; positivity⟩
def e (d : ZMod 5) := eisensteinSeries ![0,d] (4 : ℤ)
lemma lim (d : ZMod 5) (hd : d ≠ -1) :
    Tendsto (fun n => e d (z n)) atTop (𝓝 (if d = 1 then 1 else 0)) := by
  let V := gammaSet 5 1 ![0,d]
  let g : V → ℂ := fun v => if v.val 0 = 0 then 1 else 0
  have aux (v : V) (h : v.val 0 = 0) : v.val = ![0,1] ∧ d = 1 := by
    have H := v.property.2
    rw [h, Int.gcd_zero_left] at H
    have A := congrFun v.property.1 1
    change (v.val 1 : ZMod 5) = d at A
    rcases (show v.val 1 = 1 ∨ v.val 1 = -1 by omega) with a|a
    · rw [a, Int.cast_one] at A
      exact ⟨by funext i; fin_cases i <;> assumption, A.symm⟩
    · simp [a] at A
      exact (hd A.symm).elim
  have G : ∑' v : V, g v = if d = 1 then 1 else 0 := by
    split_ifs with h
    · let u : V := ⟨![0,1], by subst d; exact ⟨by funext i; fin_cases i <;> simp, by simp⟩⟩
      rw [tsum_eq_single u]
      · simp [g,u]
      · intro v hv
        exact if_neg fun a => hv (Subtype.ext (aux v a).1)
    · have hg : ∀ v, g v = 0 := fun v => if_neg fun a => h (aux v a).2
      simp [hg]
  rw [← G]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_norm_eisSummand (k := 4) (by decide) (z 0)).subtype V) ?_ ?_
  · intro v
    by_cases h : v.val 0 = 0
    · simp [eisSummand,g,h,(aux v h).1]
    simp only [g, if_neg h, eisSummand, _root_.zpow_neg, zpow_ofNat]
    apply tendsto_inv₀_cobounded.comp
    apply tendsto_norm_atTop_iff_cobounded.mp
    simp only [norm_pow]
    apply (tendsto_pow_atTop (α := ℝ) (by decide : 4 ≠ 0)).comp
    apply tendsto_atTop_mono (fun n => Complex.abs_im_le_norm _)
    simp [z,abs_mul]
    exact Tendsto.const_mul_atTop (by positivity)
      (tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ |(n : ℝ) + 1| by rw [abs_of_pos (by positivity)]; linarith) tendsto_natCast_atTop_atTop)
  · filter_upwards with n v
    simp only [Function.comp_apply, eisSummand, norm_inv, norm_pow, _root_.zpow_neg, zpow_ofNat]
    by_cases h : v.val 0 = 0
    · simp [h]
    apply inv_anti₀
    · apply pow_pos
      apply norm_pos_iff.mpr
      intro H
      have := congrArg Complex.im H
      simp [z,h] at this
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp [Complex.sq_norm,Complex.normSq_apply,z]
    nlinarith [mul_nonneg (sq_nonneg (v.val 0 : ℝ))
      (show 0 ≤ (n : ℝ)^2 + 2*n by positivity)]

lemma act (d : ZMod 5) (A : SL(2,ℤ)) (ha : A ∈ Gamma0 5) :
    e d ∣[(4 : ℤ)] A = e (d * A 1 1) := by
  unfold e
  rw [eisensteinSeries_slash_apply]
  congr 1
  funext i
  fin_cases i <;> simp [vecMul,dotProduct,Fin.sum_univ_two,Gamma0_mem.mp ha]

lemma eneg (d : ZMod 5) : e (-d) = e d := by
  have H := act d (-1) (by simp [Gamma0_mem])
  simp at H
  rw [← H]
  funext τ
  norm_num [SL_slash_apply,denom]

def F := e 1 + -(e 2)
lemma Fn : F ≠ 0 := by
  intro h
  have H := (lim 1 (by decide)).add (lim 2 (by decide)).neg
  have hh : ∀ n, e 1 (z n) + -e 2 (z n) = 0 := fun n => congrFun h (z n)
  simp [hh,show (2 : ZMod 5) ≠ 1 by decide] at H

def X (d : ZMod 5) : ℤ := if d = 0 then 0 else if d = 1 ∨ d = -1 then 1 else -1
lemma ch (n : ℤ) : character {5} n = X n := by
  simp [character,localChar,Int.natAbs]
  rw [jacobiSym.mod_left, ← ZMod.val_intCast]
  generalize (n : ZMod 5) = a
  have c : ∀ a : ZMod 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
  rcases c a with rfl|rfl|rfl|rfl|rfl
  · change jacobiSym 0 5 = 0; norm_num
  · change jacobiSym 1 5 = 1; norm_num
  · change jacobiSym 2 5 = -1; norm_num
  · change jacobiSym 3 5 = -1; norm_num
  · change jacobiSym 4 5 = 1; norm_num

lemma Fact (A : SL(2,ℤ)) (ha : A ∈ Gamma0 5) :
    F ∣[(4 : ℤ)] A = (X (A 1 1) : ℂ) • F := by
  have H := congrArg (Int.castRingHom (ZMod 5)) A.property
  rw [det_fin_two] at H
  simp only [Int.coe_castRingHom, Int.cast_sub,Int.cast_mul,Int.cast_one,Gamma0_mem.mp ha,mul_zero,sub_zero] at H
  have h : (A 1 1 : ZMod 5) ≠ 0 := by intro h; rw [h,mul_zero] at H; exact (by decide : (0 : ZMod 5) ≠ 1) H
  unfold F
  rw [add_slash,neg_slash,act _ _ ha,act _ _ ha,one_mul]
  generalize (A 1 1 : ZMod 5) = d at *
  have cases5 : ∀ a : ZMod 5, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = -1 ∨ a = -2 := by decide
  rcases cases5 d h with rfl|rfl|rfl|rfl
  · rw [show X 1 = 1 by decide]; simp
  · rw [show X 2 = -1 by decide,show (2 : ZMod 5)*2 = -1 by decide,eneg]; simp; abel
  · rw [show X (-1) = 1 by decide,mul_neg_one,eneg,eneg]; simp
  · rw [show X (-2) = -1 by decide,show (2 : ZMod 5)* -2 = 1 by decide,eneg]; simp; abel

def W : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![0,-1;5,0] (by norm_num [det_fin_two])
def B : SL(2,ℤ) := ⟨!![3,1;5,2],by norm_num [det_fin_two]⟩
def U := realGL W
lemma Um : U.val = !![0,-1;5,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [U,realGL,W,GeneralLinearGroup.map,GeneralLinearGroup.mkOfDetNeZero]
lemma Ud : U.det.val = 5 := by
  change U.val.det = _
  rw [Um]; norm_num [det_fin_two]
lemma twice (f : ℍ → ℂ) : (f ∣[(4 : ℤ)] U) ∣[(4 : ℤ)] U = (25 : ℂ) • f := by
  rw [← slash_mul]
  have m : (U*U).val = !![-5,0;0,-5] := by
    change U.val * U.val = _
    rw [Um]; norm_num
  have D : (U*U).det.val = 25 := by
    change (U*U).val.det = _
    rw [m]; norm_num [det_fin_two]
  funext τ
  have t : (U*U) • τ = τ := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (by rw [D]; norm_num)]
    norm_num [num,denom,m]
  rw [slash_apply,t]
  simp only [σ,D]; norm_num [denom,m]; ring

lemma castM (A : SL(2,ℤ)) : (A : GL (Fin 2) ℝ).val = A.val.map (Int.castRingHom ℝ) := rfl

lemma flip (A : SL(2,ℤ)) (ha : A ∈ Gamma0 5) :
    (F ∣[(4 : ℤ)] U) ∣[(4 : ℤ)] A = (X (A 1 1) : ℂ) • (F ∣[(4 : ℤ)] U) := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp ha)
  norm_num at hc
  have H := A.property
  rw [det_fin_two,hc] at H
  let C : SL(2,ℤ) := ⟨!![A 1 1,-c;-5*A 0 1,A 0 0], by
    simp [det_fin_two]; linarith⟩
  have hC : C ∈ Gamma0 5 := by
    rw [Gamma0_mem]; simp [C,show (5 : ZMod 5) = 0 by decide]
  have m : U * (A : GL (Fin 2) ℝ) = (C : GL (Fin 2) ℝ) * U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [GeneralLinearGroup.coe_mul,castM,Um] <;> simp [Matrix.mul_apply,Fin.sum_univ_two,C,hc] <;> ring
  have eq : X (C 1 1) = X (A 1 1) := by
    have r : (A 0 0 : ZMod 5) * (A 1 1 : ZMod 5) = 1 := by
      have q := congrArg (Int.castRingHom (ZMod 5)) H
      simpa [show (5 : ZMod 5) = 0 by decide] using q
    exact (show ∀ x y : ZMod 5, x*y = 1 → X x = X y by decide) _ _ r
  rw [SL_slash,← slash_mul,m,slash_mul,← SL_slash,Fact C hC,eq,smul_slash,map_intCast]

def mf : ModularForm Γ(5) 4 :=
  eisensteinSeriesMF (by decide) ![0,1] + -(eisensteinSeriesMF (by decide) ![0,2])

def Y (t : ℂ) := F + t • (F ∣[(4 : ℤ)] U)

lemma form (t : ℂ) : IsForm 5 {5} 4 (Y t) := by
  have E : Y t = F + ((t • F) ∣[(4 : ℤ)] U) := by
    rw [smul_slash]; simp only [σ, Ud]; norm_num [Y]
  refine ⟨?_,?_,?_⟩
  · rw [E]
    exact mf.holo'.add ((t • mf).holo'.slash 4 U)
  · intro c hc
    rw [E]
    apply OnePoint.IsBoundedAt.add
    · exact mf.bdd_at_cusps' ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hc)
    rw [← OnePoint.IsBoundedAt.smul_iff]
    apply (t • mf).bdd_at_cusps'
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z,isCusp_SL2Z_iff]
    obtain ⟨x,rfl⟩ := isCusp_SL2Z_iff.mp hc
    exact ⟨W • x,OnePoint.map_smul (Rat.castHom ℝ) W x⟩
  · intro A h
    unfold Y
    rw [add_slash,SL_smul_slash,Fact A h,flip A h,ch,smul_add,smul_comm t]

def V := GeneralLinearGroup.mkOfDetNeZero (!![5,-3;10,-5] : Matrix (Fin 2) (Fin 2) ℚ)
  (by norm_num [det_fin_two])
lemma Vm : realGL V = (B : GL (Fin 2) ℝ) * U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [GeneralLinearGroup.coe_mul,castM,Um] <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,B,
      V,realGL,GeneralLinearGroup.map,GeneralLinearGroup.mkOfDetNeZero]

lemma repW : IsRepresentative 5 5 W := by
  refine ⟨!![0,-1;5,0],?_,by norm_num [det_fin_two],by simp,by simp,by simp⟩
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [W,GeneralLinearGroup.mkOfDetNeZero]
lemma repV : IsRepresentative 5 5 V := by
  refine ⟨!![5,-3;10,-5],?_,by norm_num [det_fin_two],by simp,by simp,by norm_num⟩
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [V,GeneralLinearGroup.mkOfDetNeZero]

lemma scale : (↑(Real.sqrt (5 : ℝ)) : ℂ) ^ ((2 : ℤ) - 4) = 1/5 := by
  rw [show (2 : ℤ) - 4 = -2 by decide,_root_.zpow_neg,zpow_ofNat,← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

lemma eigen (s : ℤ) (hs : s = 1 ∨ s = -1) :
    atkinSlash 4 5 W (Y (s/5)) = (s : ℂ) • Y (s/5) := by
  unfold atkinSlash
  change (↑(Real.sqrt (↑(5 : ℕ))) : ℂ) ^ ((2 : ℤ) - 4) • (Y (s/5) ∣[(4 : ℤ)] U) = _
  rw [Nat.cast_ofNat,scale]
  unfold Y
  rw [add_slash,smul_slash,twice,map_div₀,map_intCast,map_ofNat]
  funext τ
  rcases hs with rfl|rfl <;> norm_num <;> ring

lemma opposite (f : ℍ → ℂ) (hf : IsForm 5 {5} 4 f) :
    atkinSlash 4 5 V f = -atkinSlash 4 5 W f := by
  have H := hf.2.2 B (by rw [Gamma0_mem]; decide)
  rw [ch,show X (B 1 1) = -1 by decide] at H
  unfold atkinSlash
  rw [Vm,slash_mul,← SL_slash,H]
  simp [U,neg_slash]

end
end OMA.Aux_mo_56242

open OMA.Aux_mo_56242 OMA.S_mo_56242

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56242.main) := by
  intro h
  have fac : Factorization {5} 5 := by
    simp [Factorization,PrimeDiscriminant]; decide
  have bad (s : ℤ) (hs : s = 1 ∨ s = -1) : Y (s/5) = 0 := by
    have H := h 5 {5} fac 4
    have hw := H (fun _ => W) (by simp; exact repW) (fun _ => s) (by simp [hs]) _ (form (s/5))
    have hv := H (fun _ => V) (by simp; exact repV) (fun _ => s) (by simp [hs]) _ (form (s/5))
    have r := (hv.mpr (hw.mp (by intro P hP; obtain rfl := Finset.mem_singleton.mp hP; exact eigen s hs))) 5 (by simp)
    change atkinSlash 4 5 V (Y (s/5)) = (s : ℂ) • Y (s/5) at r
    rw [opposite _ (form _),eigen s hs] at r
    funext τ
    have a := congrFun r τ
    rcases hs with rfl|rfl <;> norm_num at a ⊢
    · linear_combination a / (-2)
    · linear_combination a / 2
  apply Fn
  funext τ
  have p := congrFun (bad 1 (Or.inl rfl)) τ
  have q := congrFun (bad (-1) (Or.inr rfl)) τ
  norm_num [Y] at p q ⊢
  linear_combination (p + q) / 2
