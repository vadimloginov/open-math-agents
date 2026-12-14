import OMAStatements.S_mo_340007
import Mathlib

-- Problem: mo-340007
-- Upstream: https://mathoverflow.net/questions/340007
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_340007
open OMA.S_mo_340007

lemma detmul (A B : Mat2Z) : matDet (matMul A B) = matDet A * matDet B := by
  simp only [matDet, matMul]
  ring

lemma prim (M : Mat2Z) (h : IsPrimitive M) (g : SL2Z) :
    IsPrimitive (matMul g.mat M) := by
  have e : matMul g.invMat (matMul g.mat M) = M := by
    have d := g.det_eq_one
    unfold matDet at d
    obtain ⟨a,b,c,f⟩ := M
    simp only [matMul, SL2Z.invMat, Mat2Z.mk.injEq]
    exact ⟨by linear_combination a * d, by linear_combination b * d,
      by linear_combination c * d, by linear_combination f * d⟩
  intro k hk a b c d
  apply h k hk <;> rw [← e] <;> simp only [matMul] at * <;>
    exact dvd_add (dvd_mul_of_dvd_right (by assumption) _) (dvd_mul_of_dvd_right (by assumption) _)

lemma existH (n : ℕ) (hn : n ≥ 1) (M : Mat2Z) (h : IsPrimDet n M) :
    ∃ H, IsHNF n H ∧ SL2ZEquiv M H := by
  let r : ℤ := M.a.gcd M.c
  have hr : r > 0 := by
    unfold r
    have hd := h.1
    unfold matDet at hd
    by_cases ha : M.a = 0
    · have hc : M.c ≠ 0 := by intro hc; simp [ha, hc] at hd; omega
      exact_mod_cast Int.gcd_pos_of_ne_zero_right M.a hc
    · exact_mod_cast Int.gcd_pos_of_ne_zero_left M.c ha
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left M.a M.c
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right M.a M.c
  change M.a = r * u at hu
  change M.c = r * v at hv
  obtain ⟨x,y,hxy⟩ : ∃ x y : ℤ, M.a*x + M.c*y = r :=
    ⟨_, _, (Int.gcd_eq_gcd_ab M.a M.c).symm⟩
  have e : u*x + v*y = 1 := by
    apply mul_left_cancel₀ hr.ne'
    rw [hu,hv] at hxy
    linear_combination hxy
  let b := x*M.b + y*M.d
  let d := u*M.d - v*M.b
  have hd : r*d = n := by
    rw [← h.1]
    unfold matDet d
    rw [hu,hv]
    ring
  have dp : 0 < d := pos_of_mul_pos_right (hd.symm ▸ (show (0:ℤ) < n by omega) : 0 < r*d) hr.le
  let t := b / d
  let g : SL2Z := ⟨⟨x+t*v,y-t*u,-v,u⟩, by
    simp only [matDet]
    linear_combination e⟩
  have eq : matMul g.mat M = ⟨r,b%d,0,d⟩ := by
    simp only [g,matMul,Mat2Z.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩
    · rw [hu,hv]
      linear_combination r*e
    · rw [Int.emod_def]
      unfold t
      generalize b/d = s
      unfold b d
      ring
    · rw [hu,hv]; ring
    · unfold d; ring
  refine ⟨_, ⟨⟨?_,prim M h.2 g⟩,?_⟩,g,rfl⟩
  · rw [detmul,g.det_eq_one,h.1,one_mul]
  · rw [eq]
    exact ⟨rfl,hr,dp,Int.emod_nonneg _ dp.ne',Int.emod_lt_of_pos _ dp⟩

lemma uniq (n : ℕ) (A B : Mat2Z) (ha : IsHNF n A) (hb : IsHNF n B)
    (h : SL2ZEquiv A B) : A = B := by
  obtain ⟨⟨⟨x,y,z,w⟩,e⟩,rfl⟩ := h
  obtain ⟨_,ac,ap,dp,bp,bl⟩ := ha
  simp only [matMul,ac,mul_zero,add_zero,IsHNF] at hb ⊢
  simp only [matDet] at e
  obtain ⟨_,zc,xp,_,lo,hi⟩ := hb
  have ez := (mul_eq_zero.mp zc).resolve_right ap.ne'
  subst z
  simp only [mul_zero,sub_zero] at e
  have ex := Int.eq_one_of_mul_eq_one_left (by nlinarith [ap] : 0 ≤ x) (by rw [mul_comm]; exact e : w*x = 1)
  subst x
  rw [one_mul] at e
  subst w
  simp only [one_mul,zero_mul,zero_add] at lo hi ⊢
  have ey : y = 0 := by
    rcases lt_trichotomy y 0 with l|l|l
    · nlinarith [mul_le_mul_of_nonneg_right (show y ≤ -1 by omega) dp.le]
    · exact l
    · nlinarith [mul_le_mul_of_nonneg_right (show y ≥ 1 by omega) dp.le]
  cases A
  simp_all only [zero_mul,add_zero]

lemma enumH (p : ℕ) (hp : IsPrimeNat p) :
    ∃ f : Fin (p+1) → Mat2Z, (∀ i, IsHNF p (f i)) ∧
      (∀ i j, f i = f j → i = j) ∧ (∀ H, IsHNF p H → ∃ i, f i = H) := by
  have pp := hp.1
  have unit : ∀ k : ℕ, k > 0 → (k : ℤ) ∣ 1 → k = 1 := by
    intro k hk h
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) h
    omega
  refine ⟨fun i => if i.val = p then ⟨p,0,0,1⟩ else ⟨1,i.val,0,p⟩,?_,?_,?_⟩
  · intro i
    dsimp only
    split <;> simp only [IsHNF, IsPrimDet, matDet, IsPrimitive, mul_one, one_mul,
      mul_zero, sub_zero, true_and]
    · exact ⟨fun k hk _ _ _ h => unit k hk h, by omega, by decide, by decide, by decide⟩
    · exact ⟨fun k hk h _ _ _ => unit k hk h, by decide, by omega, by omega, by omega⟩
  · intro i j h
    apply Fin.ext
    dsimp only at h
    split at h <;> split at h <;> simp only [Mat2Z.mk.injEq] at h <;> omega
  · rintro ⟨a,b,c,d⟩ ⟨⟨he,_⟩,hc,ha,hd,hb,hl⟩
    simp only [matDet] at *
    subst c
    simp only [mul_zero,sub_zero] at he
    have dv : a.toNat ∣ p := ⟨d.toNat, by rw [← Int.toNat_mul ha.le hd.le, he, Int.toNat_natCast]⟩
    rcases hp.2 _ dv with h|h
    · have ea : a = 1 := by omega
      subst a
      rw [one_mul] at he
      refine ⟨⟨b.toNat,by omega⟩,?_⟩
      simp only [if_neg (show b.toNat ≠ p by omega),Mat2Z.mk.injEq]
      exact ⟨trivial,by omega,trivial,he.symm⟩
    · have ea : a = p := by omega
      have ed : d = 1 := mul_left_cancel₀ ha.ne' (by rw [mul_one,he,ea])
      refine ⟨⟨p,by omega⟩,?_⟩
      simp [ea,ed,show b = 0 by omega]

lemma invlaws (C : AbGroup) :
    (∀ a, C.inv (C.inv a) = a) ∧
    (∀ a b, C.inv (C.mul a b) = C.mul (C.inv a) (C.inv b)) := by
  have unique (x y : C.G) (h : C.mul y x = C.one) : C.inv x = y := by
    calc
      _ = C.mul (C.inv x) (C.mul x y) := by rw [C.mul_comm x y,h,C.mul_comm,C.one_mul]
      _ = y := by rw [← C.mul_assoc,C.inv_mul,C.one_mul]
  constructor
  · intro a
    apply unique
    rw [C.mul_comm,C.inv_mul]
  · intro a b
    apply unique
    rw [C.mul_assoc,C.mul_comm a b,← C.mul_assoc (C.inv b),C.inv_mul,C.one_mul,C.inv_mul]

lemma bit (C : AbGroup) (x y : GenDih C) : (gdComm C x y).2 = false := by
  rcases x with ⟨x,xx⟩
  rcases y with ⟨y,yy⟩
  cases xx <;> cases yy <;> rfl

lemma comm (C : AbGroup) (x y : GenDih C) (hx : x.2 = false) (hy : y.2 = false) :
    gdComm C x y = gdOne C := by
  simp only [gdComm,gdMul,gdInv,gdOne,hx,hy,Bool.false_eq_true,↓reduceIte,
    Bool.false_xor,Prod.mk.injEq,and_true]
  rw [← (invlaws C).2,C.mul_comm,C.inv_mul]

lemma quadratic (p q : ℤ) (hq : q ≠ 0) :
    p*p - 1264000*p*q - 681472000*q*q ≠ 0 := by
  intro h
  have sq : IsSquare ((400105472000 : ℤ) : ℚ) := by
    refine ⟨((p:ℚ) - 632000*q)/q,?_⟩
    have hh : (p:ℚ)*p - 1264000*p*q - 681472000*q*q = 0 := by exact_mod_cast h
    have hn : (q:ℚ) ≠ 0 := by exact_mod_cast hq
    field_simp
    linear_combination -hh
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp sq
  have lo : -632538 ≤ z := by by_contra! h'; nlinarith
  have hi : z ≤ 632538 := by by_contra! h'; nlinarith
  nlinarith

end OMA.Aux_mo_340007

open OMA.S_mo_340007 OMA.Aux_mo_340007

theorem OMA.solution : type_of% @OMA.S_mo_340007.main := by
  refine ⟨fun n hn => ⟨existH n hn,uniq n⟩,enumH,⟨?_,?_,?_,?_,?_,?_⟩,
    ⟨?_,fun _ Cs _ _ _ _ i => comm (Cs i) _ _ (bit ..) (bit ..)⟩,
    ⟨fun x => by unfold phi2; ring,quadratic⟩⟩
  · intro g M
    have d := g.det_eq_one
    have di : matDet g.invMat = 1 := by
      simp only [matDet,SL2Z.invMat] at *
      linear_combination d
    have tr : matTrace (matMul (matMul g.mat M) g.invMat) = matTrace M := by
      simp only [matTrace,matMul,SL2Z.invMat,matDet] at *
      linear_combination (M.a + M.d)*d
    unfold matDisc
    rw [tr,detmul,detmul,d,di,one_mul,mul_one]
  · intro M
    unfold matDisc
    generalize matTrace M = t
    have h := Int.emod_add_mul_ediv t 2
    rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with e|e
    · left
      rw [show t*t - 4*matDet M = 4*((t/2)^2-matDet M) by
        linear_combination (t+2*(t/2))*(e-h)]
      simp
    · right
      rw [show t*t - 4*matDet M = 1 + 4*((t/2)^2+t/2-matDet M) by
        linear_combination (t+1+2*(t/2))*(e-h)]
      omega
  · intro n M h
    unfold matDisc
    rw [h,sub_neg]
  · intro M h
    unfold matDisc
    rw [h]
    generalize matTrace M = t
    intro ht
    have l : -2 ≤ t := by by_contra! he; nlinarith
    have u : t ≤ 2 := by by_contra! he; nlinarith
    interval_cases t <;> norm_num
  · intro M h
    unfold matDisc
    rw [h]
    generalize matTrace M = t
    intro ht
    have l : -3 ≤ t := by by_contra! he; nlinarith
    have u : t ≤ 3 := by by_contra! he; nlinarith
    interval_cases t <;> norm_num
  · intro M h
    unfold matDisc
    rw [h]
    generalize matTrace M = t
    intro ht
    have l : -4 ≤ t := by by_contra! he; nlinarith
    have u : t ≤ 4 := by by_contra! he; nlinarith
    interval_cases t <;> norm_num
  · intro C
    obtain ⟨ii,im⟩ := invlaws C
    refine ⟨?_,?_,?_,bit C⟩
    · rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩
      cases a <;> cases b <;> cases c <;> simp [gdMul,C.mul_assoc,ii,im]
    · rintro ⟨x,a⟩
      cases a <;> simp [gdMul,gdOne,C.one_mul]
    · rintro ⟨x,a⟩
      cases a <;> simp [gdMul,gdInv,gdOne,C.inv_mul]
      rw [C.mul_comm,C.inv_mul]
