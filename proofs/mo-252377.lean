import OMAStatements.S_mo_252377
import Mathlib

-- Problem: mo-252377
-- Upstream: https://mathoverflow.net/questions/252377
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_252377
open OMA.S_mo_252377

lemma glue (x : ℚ) (a b m : ℤ) (k : ℕ) (hm : Odd m)
    (ha : x = a / (2 : ℚ)^k) (hb : x = (b : ℚ) / m) :
    ∃ z : ℤ, x = z := by
  obtain ⟨t, ht⟩ := hm
  have hc : IsCoprime (2 : ℤ) m := ⟨-t, 1, by omega⟩
  obtain ⟨u,v,h⟩ := hc.pow_left (m := k)
  have he : (u : ℚ) * 2^k + v * (m : ℚ) = 1 := by exact_mod_cast h
  have hn : m ≠ 0 := by omega
  have e := (eq_div_iff (by positivity : (2 : ℚ)^k ≠ 0)).mp ha
  have g := (eq_div_iff (by exact_mod_cast hn : (m : ℚ) ≠ 0)).mp hb
  refine ⟨u*a+v*b, ?_⟩
  push_cast
  linear_combination (u : ℚ) * e + (v : ℚ) * g - x * he

lemma pair (v x y : Fin 2 → ℚ) :
    v ∈ Submodule.span ℤ ({x,y} : Set (Fin 2 → ℚ)) ↔
    ∃ a b : ℤ, v 0 = a * x 0 + b * y 0 ∧ v 1 = a * x 1 + b * y 1 := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨a,z,h,rfl⟩
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨a,b,by simp [zsmul_eq_mul]⟩
  · rintro ⟨a,b,h,g⟩
    refine ⟨a,b • y,Submodule.mem_span_singleton.mpr ⟨b,rfl⟩,?_⟩
    ext i
    fin_cases i <;> simp [zsmul_eq_mul,h,g]

lemma triple (v x y z : Fin 2 → ℚ) :
    v ∈ Submodule.span ℤ ({x,y,z} : Set (Fin 2 → ℚ)) ↔
    ∃ a b c : ℤ, v 0 = a*x 0 + (b*y 0 + c*z 0) ∧
      v 1 = a*x 1 + (b*y 1 + c*z 1) := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨a,w,h,rfl⟩
    obtain ⟨b,c,h,g⟩ := (pair w y z).mp h
    exact ⟨a,b,c,by simp [zsmul_eq_mul,h,g]⟩
  · rintro ⟨a,b,c,h,g⟩
    refine ⟨a,b • y + c • z,(pair _ y z).mpr ⟨b,c,by simp [zsmul_eq_mul]⟩,?_⟩
    ext i
    fin_cases i <;> simp [zsmul_eq_mul,h,g]

lemma sm (v : Fin 2 → ℚ) : v ∈ smoothLattice8 ↔
    ∃ b s : ℤ, v 0 = 7*b - 45*s ∧ v 1 = (b : ℚ) := by
  unfold smoothLattice8
  rw [SetLike.mem_coe, pair]
  simp only [cp2SqVec,cp4Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨a,b,h,g⟩
    refine ⟨9*a+10*b,a+b,?_⟩
    rw [h,g]
    push_cast
    constructor <;> ring
  · rintro ⟨b,s,h,g⟩
    refine ⟨10*s-b,b-9*s,?_⟩
    rw [h,g]
    push_cast
    constructor <;> ring

lemma pl (v : Fin 2 → ℚ) : v ∈ plLattice8 ↔
    ∃ a s : ℤ, v 0 = (a : ℚ) ∧ v 1 = (a + 45*(s : ℚ))/7 := by
  unfold plLattice8
  rw [SetLike.mem_coe, triple]
  simp only [cp2SqVec,cp4Vec,milnorPL8Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨a,b,c,h,g⟩
    refine ⟨18*a+25*b,a+b+8*c,?_⟩
    rw [h,g]
    push_cast
    constructor <;> ring
  · rintro ⟨a,s,h,g⟩
    let t := a-18*s
    refine ⟨s+57*t,-41*t,-2*t,?_⟩
    rw [h,g]
    unfold t
    push_cast
    constructor <;> ring

lemma ds (f : Fin 2 → ℚ) : f ∈ dualLattice smoothLattice8 ↔
    ∃ a b : ℤ, 7*f 0 + f 1 = a ∧ -45*f 0 = b := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h ![7,1] ((sm _).mpr ⟨1,0,by norm_num⟩)
    obtain ⟨b,hb⟩ := h ![-45,0] ((sm _).mpr ⟨0,1,by norm_num⟩)
    norm_num [Fin.sum_univ_two] at ha hb
    exact ⟨a,b,by linarith,by linarith⟩
  · rintro ⟨a,b,h,g⟩ v hv
    obtain ⟨x,y,hx,hy⟩ := (sm v).mp hv
    refine ⟨a*x+b*y,?_⟩
    rw [Fin.sum_univ_two,hx,hy]
    push_cast
    linear_combination (x : ℚ)*h + (y : ℚ)*g

lemma dp (f : Fin 2 → ℚ) : f ∈ dualLattice plLattice8 ↔
    ∃ a b : ℤ, 7*f 0 + f 1 = 7*(a : ℚ) ∧ -45*f 0 = b := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h ![1,1/7] ((pl _).mpr ⟨1,0,by norm_num⟩)
    obtain ⟨b,hb⟩ := h ![-45,0] ((pl _).mpr ⟨-45,1,by norm_num⟩)
    norm_num [Fin.sum_univ_two] at ha hb
    exact ⟨a,b,by linarith,by linarith⟩
  · rintro ⟨a,b,h,g⟩ v hv
    obtain ⟨x,y,hx,hy⟩ := (pl v).mp hv
    refine ⟨a*x+(45*a+b)*y,?_⟩
    rw [Fin.sum_univ_two,hx,hy]
    push_cast
    linear_combination (((x : ℚ)+45*y)/7)*h + (y : ℚ)*g

lemma shift (f : Fin 2 → ℚ) (a b : ℤ) (h : 7*f 0 + f 1 = a)
    (g : -45*f 0 = b) (r : ℕ) :
    f - (r : ℚ) • p2Dual ∈ dualLattice plLattice8 ↔ ∃ z : ℤ, a - r = 7*z := by
  rw [dp]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,p2Dual,Matrix.cons_val_zero,
    Matrix.cons_val_one,mul_zero,sub_zero,mul_one]
  constructor
  · rintro ⟨z,_,e,_⟩
    refine ⟨z,?_⟩
    have : (a : ℚ) - r = 7*z := by linarith
    exact_mod_cast this
  · rintro ⟨z,e⟩
    have : (a : ℚ) - r = 7*z := by exact_mod_cast e
    exact ⟨z,b,by linarith,g⟩

end OMA.Aux_mo_252377
open OMA.S_mo_252377 OMA.Aux_mo_252377

theorem OMA.solution : type_of% @OMA.S_mo_252377.main := by
  have globalEq : ∀ (d : ℕ) (C : Set (Fin d → ℚ)),
      dualLattice C = dualLatticeInv2 C ∩ dualLatticeLoc2 C := by
    intro d C
    ext f
    constructor
    · intro h
      constructor
      · intro v hv
        obtain ⟨z,hz⟩ := h v hv
        exact ⟨z,0,by simpa using hz⟩
      · intro v hv
        obtain ⟨z,hz⟩ := h v hv
        exact ⟨z,1,odd_one,by simpa using hz⟩
    · rintro ⟨h,g⟩ v hv
      obtain ⟨a,k,ha⟩ := h v hv
      obtain ⟨b,m,hm,hb⟩ := g v hv
      exact glue _ a b m k hm ha hb
  have ps : p2Dual ∈ dualLattice smoothLattice8 :=
    (ds _).mpr ⟨1,0,by norm_num [p2Dual]⟩
  have pn : p2Dual ∉ dualLattice plLattice8 := by
    intro h
    obtain ⟨a,_,e,_⟩ := (dp _).mp h
    norm_num [p2Dual] at e
    have : (1 : ℤ) = 7*a := by exact_mod_cast e
    omega
  refine ⟨globalEq, fun _ _ _ h _ g v hv => g v (h hv), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ⟨ps,pn⟩, ?_, ?_, ?_⟩
  · intros
    unfold hirzebruchL1
    ring
  · intros
    unfold hirzebruchL2 hirzebruchL1
    ring
  · intros
    unfold hirzebruchL3 hirzebruchL2 hirzebruchL1
    ring
  · norm_num [hirzebruchL1,hirzebruchL2,hirzebruchL3]
  · have eq : smoothLattice4 = plLattice4 := by
      ext v
      simp only [smoothLattice4,plLattice4,Set.mem_ofPred_eq,hirzebruchL1]
      exact exists_congr fun z => by constructor <;> intro h <;> linarith
    refine ⟨eq,?_⟩
    rw [← eq]
    ext f
    constructor
    · intro h
      obtain ⟨z,hz⟩ := h ![3] ⟨1,by norm_num⟩
      norm_num at hz
      exact ⟨z,by linarith⟩
    · rintro ⟨z,h⟩ v ⟨n,g⟩
      refine ⟨z*n,?_⟩
      simp [h,g]
      ring
  · intro v
    rw [sm]
    unfold hirzebruchL2
    constructor
    · rintro ⟨b,s,h,g⟩
      exact ⟨⟨7*b-45*s,by push_cast; exact h⟩,⟨b,g⟩,s,by linarith⟩
    · rintro ⟨_,⟨b,g⟩,s,h⟩
      exact ⟨b,s,by linarith,g⟩
  · intro v
    rw [pl]
    unfold hirzebruchL2
    constructor
    · rintro ⟨a,s,h,g⟩
      exact ⟨⟨a,h⟩,s,by linarith⟩
    · rintro ⟨⟨a,h⟩,s,g⟩
      exact ⟨a,s,h,by linarith⟩
  · ext f
    rw [ds,SetLike.mem_coe,triple]
    simp only [p1SqDual,p2Dual,l2Dual,Matrix.cons_val_zero,Matrix.cons_val_one]
    constructor
    · rintro ⟨a,b,h,g⟩
      exact ⟨0,a,b,by push_cast; constructor <;> linarith⟩
    · rintro ⟨a,b,c,h,g⟩
      exact ⟨7*a+b,c-45*a,by push_cast; constructor <;> linarith⟩
  · ext f
    rw [dp,SetLike.mem_coe,pair]
    simp only [p1SqDual,l2Dual,Matrix.cons_val_zero,Matrix.cons_val_one]
    constructor
    · rintro ⟨a,b,h,g⟩
      exact ⟨a,45*a+b,by push_cast; constructor <;> linarith⟩
    · rintro ⟨a,b,h,g⟩
      exact ⟨a,b-45*a,by push_cast; constructor <;> linarith⟩
  · intro k
    rw [dp]
    constructor
    · rintro ⟨a,_,h,_⟩
      simp [p2Dual] at h
      have : (k : ℤ) = 7*a := by exact_mod_cast h
      exact ⟨a.toNat,by omega⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,0,by simp [p2Dual]⟩
  · intro f hf
    obtain ⟨a,b,h,g⟩ := (ds _).mp hf
    refine ⟨⟨(a%7).toNat,by omega⟩,(shift f a b h g _).mpr ⟨a/7,by dsimp; omega⟩,?_⟩
    intro r hr
    obtain ⟨z,hz⟩ := (shift f a b h g _).mp hr
    apply Fin.ext
    dsimp
    omega
  · have loc : dualLatticeLoc2 plLattice8 = dualLatticeLoc2 smoothLattice8 := by
      ext f
      constructor
      · intro h v hv
        obtain ⟨b,s,hb,hs⟩ := (sm v).mp hv
        exact h v ((pl v).mpr ⟨7*b-45*s,s,by push_cast; constructor <;> linarith⟩)
      · intro h v hv
        obtain ⟨a,s,ha,hs⟩ := (pl v).mp hv
        have hv' : (7 : ℚ) • v ∈ smoothLattice8 := by
          apply (sm _).mpr
          refine ⟨a+45*s,7*s,?_⟩
          simp only [Pi.smul_apply,smul_eq_mul]
          push_cast
          constructor <;> linarith
        obtain ⟨z,m,hm,e⟩ := h _ hv'
        refine ⟨z,m*7,hm.mul (by decide),?_⟩
        rw [Fin.sum_univ_two] at e ⊢
        simp only [Pi.smul_apply,smul_eq_mul] at e
        push_cast
        rw [div_mul_eq_div_div]
        linarith
    rw [globalEq] at ps pn
    exact ⟨loc,ps.1,fun h => pn ⟨h,loc.symm ▸ ps.2⟩⟩
