import OMAStatements.S_mo_315892
import Mathlib

-- Problem: mo-315892
-- Upstream: https://mathoverflow.net/questions/315892
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_315892

namespace OMA.Aux_mo_315892

variable {ℓ g : ℕ} [Fact (Nat.Prime ℓ)]
abbrev V (g ℓ : ℕ) := Fin (2*g) → ZMod ℓ

lemma unitPair (P : V g ℓ) (hp : P ≠ 0) : ∃ Q, stdWeil g ℓ P Q = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  change P i ≠ 0 at hi
  let k : Fin g := ⟨i.val / 2, by omega⟩
  let e (j : Fin g) : Fin (2*g) := ⟨2*j.val, by omega⟩
  let o (j : Fin g) : Fin (2*g) := ⟨2*j.val+1, by omega⟩
  have eo (j : Fin g) : e j ≠ o k := by simp [e,o,Fin.ext_iff]; omega
  have oe (j : Fin g) : o j ≠ e k := by simp [e,o,Fin.ext_iff]; omega
  have ee (j : Fin g) : e j = e k ↔ j = k := by simp [e,Fin.ext_iff]
  have oo (j : Fin g) : o j = o k ↔ j = k := by simp [o,Fin.ext_iff]
  have h : i = e k ∨ i = o k := by simp [e,o,k,Fin.ext_iff]; omega
  rcases h with h|h
  · rw [h] at hi
    refine ⟨fun t => if t = o k then (P (e k))⁻¹ else 0, ?_⟩
    change (∑ j, (P (e j) * (if o j = o k then (P (e k))⁻¹ else 0) -
      P (o j) * (if e j = o k then (P (e k))⁻¹ else 0))) = 1
    simp [eo, oo, mul_ite, hi]
  · rw [h] at hi
    refine ⟨fun t => if t = e k then -(P (o k))⁻¹ else 0, ?_⟩
    change (∑ j, (P (e j) * (if o j = e k then -(P (o k))⁻¹ else 0) -
      P (o j) * (if e j = e k then -(P (o k))⁻¹ else 0))) = 1
    simp [oe, ee, mul_ite, hi]

lemma standard (g ℓ : ℕ) [Fact (Nat.Prime ℓ)] : IsWeilPairing g ℓ (stdWeil g ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; simp only [stdWeil,vAdd, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  · intros; simp only [stdWeil,vSmul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  · intros; simp only [stdWeil,vAdd, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  · intros; simp only [stdWeil,vSmul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  · intro u; apply Finset.sum_eq_zero; intros; ring
  · intro u hu
    obtain ⟨v,hv⟩ := unitPair u hu
    exact ⟨v, hv ▸ one_ne_zero⟩

lemma inj {P Q : V g ℓ} (h : LinIndep2 P Q) (a b c d : ZMod ℓ)
    (he : vAdd (vSmul a P) (vSmul b Q) = vAdd (vSmul c P) (vSmul d Q)) :
    a = c ∧ b = d := by
  have hh := h (a-c) (b-d) (by
    funext i
    have hi := congrFun he i
    simp only [vAdd,vSmul,Pi.zero_apply] at hi ⊢
    linear_combination hi)
  exact ⟨sub_eq_zero.mp hh.1, sub_eq_zero.mp hh.2⟩

lemma first {P Q : V g ℓ} (h : LinIndep2 P Q) : P ≠ 0 := by
  intro hp
  exact one_ne_zero (h 1 0 (by ext; simp [vAdd,vSmul,hp])).1

lemma vanish {ω : V g ℓ → V g ℓ → ZMod ℓ} (hw : IsWeilPairing g ℓ ω)
    {P Q : V g ℓ} (h : ω P Q = 0) :
    ∀ u ∈ span2 P Q, ∀ v ∈ span2 P Q, ω u v = 0 := by
  obtain ⟨a,b,c,d,e,_⟩ := hw
  have rev := e (vAdd P Q)
  simp only [a,c,e,h,zero_add,add_zero] at rev
  rintro _ ⟨x,y,rfl⟩ _ ⟨z,w,rfl⟩
  simp [a,b,c,d,e,h,rev]

lemma functional {P Q : V g ℓ} (h : LinIndep2 P Q) :
    ∃ f : Module.Dual (ZMod ℓ) (V g ℓ), f P = 0 ∧ f Q = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (first h)
  change P i ≠ 0 at hi
  have ex : ∃ j, P i * Q j - Q i * P j ≠ 0 := by
    by_contra! hn
    apply hi
    exact (h (-Q i) (P i) (by
      funext j
      simp only [vAdd,vSmul,Pi.zero_apply]
      linear_combination hn j)).2
  obtain ⟨j,hj⟩ := ex
  let f : Module.Dual (ZMod ℓ) (V g ℓ) :=
    { toFun := fun x => P i * x j - x i * P j
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp; ring }
  have fp : f P = 0 := sub_self _
  have fq : f Q ≠ 0 := hj
  exact ⟨(f Q)⁻¹ • f, by simp [fp], by simp [fq]⟩

lemma pull (E : V g ℓ ≃ₗ[ZMod ℓ] V g ℓ) (s : ZMod ℓ) (hs : s ≠ 0) :
    IsWeilPairing g ℓ (fun x y => s * stdWeil g ℓ (E x) (E y)) := by
  obtain ⟨a,b,c,d,e,n⟩ := standard g ℓ
  have A (x y) : E (vAdd x y) = vAdd (E x) (E y) := E.map_add x y
  have B (t x) : E (vSmul t x) = vSmul t (E x) := E.map_smul t x
  simp only [IsWeilPairing]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intros; rw [A,a,mul_add]
  · intros; rw [B,b,mul_left_comm]
  · intros; rw [A,c,mul_add]
  · intros; rw [B,d,mul_left_comm]
  · intros; rw [e,mul_zero]
  · intro x hx
    obtain ⟨y,hy⟩ := n (E x) (by simpa using hx)
    exact ⟨E.symm y, by rw [E.apply_symm_apply]; exact mul_ne_zero hs hy⟩

end OMA.Aux_mo_315892

open OMA.Aux_mo_315892

theorem OMA.solution : type_of% @OMA.S_mo_315892.main := by
  refine ⟨fun ℓ _ g => ⟨standard g ℓ, unitPair⟩, ?_, ?_, ?_, ?_⟩
  · intro ℓ _ g ω hw P Q h
    refine ⟨inj h, ?_, ?_⟩
    · rintro ⟨u,hu,v,hv,hn⟩ hz
      exact hn (vanish hw hz u hu v hv)
    · intro hn
      exact ⟨P, ⟨1,0,by ext; simp [vAdd,vSmul]⟩,
        Q, ⟨0,1,by ext; simp [vAdd,vSmul]⟩, hn⟩
  · intro ℓ _ ω hw P Q h hz
    let F : ZMod ℓ × ZMod ℓ → V 1 ℓ := fun x => vAdd (vSmul x.1 P) (vSmul x.2 Q)
    have hf : Function.Bijective F := by
      apply (Fintype.bijective_iff_injective_and_card F).mpr
      constructor
      · intro x y he
        exact Prod.ext (inj h _ _ _ _ he).1 (inj h _ _ _ _ he).2
      · simp [V,pow_two]
    obtain ⟨u,hu⟩ := hw.2.2.2.2.2 P (first h)
    obtain ⟨x,rfl⟩ := hf.2 u
    exact hu (vanish hw hz P ⟨1,0,by ext; simp [vAdd,vSmul]⟩ _ ⟨x.1,x.2,rfl⟩)
  · intro ℓ _ g hg
    let i : Fin (2*g) := ⟨0,by omega⟩
    let j : Fin (2*g) := ⟨2,by omega⟩
    let P : V g ℓ := fun t => if t = i then 1 else 0
    let Q : V g ℓ := fun t => if t = j then 1 else 0
    refine ⟨P,Q,?_,?_⟩
    · intro a b he
      constructor
      · simpa [vAdd,vSmul,P,Q,i,j] using congrFun he i
      · simpa [vAdd,vSmul,P,Q,i,j] using congrFun he j
    · have hz : stdWeil g ℓ P Q = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have h1 : 2*k.val+1 ≠ 2 := by omega
        simp [P,Q,i,j,Fin.ext_iff,h1]
      intro m u hu v hv
      rw [vanish (standard g ℓ) hz u hu v hv, mul_zero]
  · intro ℓ _ g _ P Q h
    by_cases hz : stdWeil g ℓ P Q = 0
    · obtain ⟨f,fp,fq⟩ := functional h
      obtain ⟨R,hr⟩ := unitPair P (first h)
      let T := R + (-f R) • Q
      have ft : f T = 0 := by simp [T,fq]
      let E := LinearEquiv.transvection ft
      have ep : E P = P := by simp [E,LinearMap.transvection.apply,fp]
      have eq : E Q = Q + T := by simp [E,LinearMap.transvection.apply,fq]
      refine ⟨_,pull E 1 one_ne_zero,?_⟩
      rw [one_mul,ep,eq]
      change stdWeil g ℓ P (vAdd Q (vAdd R (vSmul (-f R) Q))) = 1
      obtain ⟨_,_,a,b,_⟩ := standard g ℓ
      simp [a,b,hz,hr]
    · exact ⟨_,pull (LinearEquiv.refl (ZMod ℓ) (V g ℓ)) _ (inv_ne_zero hz),
        inv_mul_cancel₀ hz⟩
