import OMAStatements.S_mo_140405
import Mathlib

-- Problem: mo-140405
-- Upstream: https://mathoverflow.net/questions/140405
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_140405
open OMA.S_mo_140405
variable {p m : ℕ} {R G : Type} [CommRing R] [AddCommGroup G]

lemma domain (h : IsPadicIntRing p R) : IsDomain R := by
  have : Nontrivial R := ⟨0, 1, by simpa using h.2.2.1 0⟩
  have : NoZeroDivisors R := by
    constructor
    intro x y he
    by_cases hx : x = 0
    · exact .inl hx
    obtain ⟨k,u,v,hu,rfl⟩ := h.2.2.2.1 x hx
    have hp := h.1.1
    right
    apply h.2.1 (p^k) (Nat.one_le_pow k p (by omega))
    calc
      _ = ((p^k : ℕ) : R) * u * y * v := by rw [mul_right_comm _ y, mul_assoc _ u, hu, mul_one]
      _ = 0 := by rw [he, zero_mul]
  exact NoZeroDivisors.to_isDomain R

lemma principal (h : IsPadicIntRing p R) : IsPrincipalIdealRing R := by
  classical
  constructor
  intro I
  rw [Submodule.isPrincipal_iff]
  have decomp (x : R) (hx : x ∈ I) (hn : x ≠ 0) :
      ∃ k : ℕ, (p : R)^k ∈ I ∧ (p : R)^k ∣ x := by
    obtain ⟨k,u,v,hu,e⟩ := h.2.2.2.1 x hn
    rw [Nat.cast_pow] at e
    refine ⟨k, ?_, u, e⟩
    simpa [e, mul_assoc, hu] using I.mul_mem_right v hx
  by_cases H : ∃ k : ℕ, (p : R)^k ∈ I
  · refine ⟨(p : R)^Nat.find H, le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (Nat.find_spec H))⟩
    intro x hx
    apply Ideal.mem_span_singleton.mpr
    by_cases hn : x = 0
    · simp [hn]
    obtain ⟨k,hk,hxk⟩ := decomp x hx hn
    exact dvd_trans (pow_dvd_pow _ (Nat.find_min' H hk)) hxk
  · refine ⟨0, le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr I.zero_mem)⟩
    intro x hx
    by_cases hn : x = 0
    · rw [hn]; exact Submodule.zero_mem _
    obtain ⟨k,hk,_⟩ := decomp x hx hn
    exact (H ⟨k,hk⟩).elim

lemma reflectDvd [IsDomain R] (h : IsPadicIntRing p R) (k : ℕ) (a : ℤ)
    (ha : (p : R)^k ∣ (a : R)) : (p : ℤ)^k ∣ a := by
  have hp : Nat.Prime p := Nat.prime_def.mpr h.1
  have hn : (p : R) ≠ 0 := fun e => one_ne_zero (h.2.1 p hp.one_le 1 (by simp [e]))
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at ha ⊢
    have hd : (p : ℤ) ∣ a := by
      by_contra he
      have hc : IsCoprime (p : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
        exact hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr he)
      have hr : IsCoprime (p : R) (a : R) := by simpa using hc.map (Int.castRingHom R)
      obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp (hr.isUnit_of_dvd (dvd_trans (dvd_mul_right _ _) ha))
      exact h.2.2.1 w hw
    obtain ⟨b,rfl⟩ := hd
    rw [Int.cast_mul, Int.cast_natCast] at ha
    exact mul_dvd_mul_left _ (ih b ((mul_dvd_mul_iff_left hn).mp ha))

lemma liftOne [IsDomain R] (h : IsPadicIntRing p R) (n : ℕ) (hn : (n : R) ≠ 0)
    (F : G →+ (Fin m → R)) (f : (Fin m → R) →+ G)
    (hf : ∀ v, F (f v) = (n : R) • v) (hF : ∀ x, f (F x) = n • x)
    (x : G) : ∃ L : R →+ G, ∀ r, F (L r) = r • F x := by
  obtain ⟨k,u,v,hu,e⟩ := h.2.2.2.1 _ hn
  rw [Nat.cast_pow] at e
  obtain ⟨q,hq⟩ := reflectDvd h k (n : ℤ) (by rw [Int.cast_natCast]; exact ⟨u,e⟩)
  have eq : (n : R) = (p : R)^k * q := by exact_mod_cast congrArg (Int.cast : ℤ → R) hq
  have equ : (q : R) = u := mul_left_cancel₀ (left_ne_zero_of_mul (e ▸ hn : (p : R)^k * u ≠ 0)) (eq.symm.trans e)
  let A (a : ℤ) (s : R) := (q*a) • x + f (s • F x)
  have zero (a : ℤ) (s : R) (ha : (a : R) + (p : R)^k * s = 0) : A a s = 0 := by
    obtain ⟨b,rfl⟩ := reflectDvd h k a ⟨-s, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left ha⟩
    push_cast at ha
    rw [← mul_add] at ha
    have hs := (mul_eq_zero.mp ha).resolve_left (left_ne_zero_of_mul (show (p : R)^k * u ≠ 0 by rwa [← e]))
    have es : s = -(b : R) := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hs)
    dsimp [A]
    rw [show q * ((p : ℤ)^k * b) = b * (n : ℤ) by rw [hq]; ring,
      mul_smul, natCast_zsmul, es, neg_smul, map_neg, Int.cast_smul_eq_zsmul,
      map_zsmul, hF, add_neg_cancel]
  have same (a b : ℤ) (s t : R) (he : (a : R) + (p : R)^k * s = b + (p : R)^k * t) :
      A a s = A b t := by
    apply sub_eq_zero.mp
    have hz := zero (a-b) (s-t) (by rw [Int.cast_sub, mul_sub]; linear_combination he)
    dsimp [A] at *
    rw [mul_sub, sub_smul, sub_smul, map_sub] at hz
    rw [← hz]
    abel
  choose a s hs using fun r : R => h.2.2.2.2.1 (v*r) k
  simp only [Nat.cast_pow] at hs
  have add (r t : R) : A (a (r+t)) (s (r+t)) = A (a r) (s r) + A (a t) (s t) := by
    rw [same _ (a r + a t) _ (s r + s t) (by rw [← hs, mul_add v, hs r, hs t, Int.cast_add, mul_add]; ring)]
    dsimp [A]
    rw [mul_add, add_smul, add_smul, map_add]
    abel
  refine ⟨AddMonoidHom.mk' (fun r => A (a r) (s r)) add, fun r => ?_⟩
  change F (A _ _) = _
  dsimp [A]
  rw [map_add, map_zsmul, hf, ← Int.cast_smul_eq_zsmul R, smul_smul, ← add_smul]
  congr 1
  rw [Int.cast_mul, equ, e]
  linear_combination -u * hs r + r * hu

lemma split [IsDomain R] [IsPrincipalIdealRing R] (h : IsPadicIntRing p R)
    (n : ℕ) (hn : (n : R) ≠ 0)
    (F : G →+ (Fin m → R)) (f : (Fin m → R) →+ G)
    (hf : ∀ v, F (f v) = (n : R) • v) (hF : ∀ x, f (F x) = n • x) :
    ∃ S : (Fin m → R) →+ G, Function.Injective (F.comp S) ∧ ∀ x, ∃ v, F (S v) = F x := by
  classical
  choose L hL using liftOne h n hn F f hf hF
  let M : Submodule R (Fin m → R) :=
    { F.range with
      smul_mem' := by
        rintro r _ ⟨x,rfl⟩
        exact ⟨L x r, hL x r⟩ }
  let D : (Fin m → R) →ₗ[R] M :=
    ((n : R) • LinearMap.id).codRestrict M (fun v => ⟨f v,hf v⟩)
  have hi : Function.Injective D := by
    intro v w he
    have hh : (n : R) • v = (n : R) • w := congrArg Subtype.val he
    exact smul_right_injective _ hn hh
  have hr : Module.finrank R M = m := by
    simpa using le_antisymm M.finrank_le (LinearMap.finrank_le_finrank_of_injective hi)
  obtain ⟨l,b⟩ := M.basisOfPid (Pi.basisFun R (Fin m))
  have hl : m = l := by simpa [hr] using Module.finrank_eq_card_basis b
  subst l
  have hb (i : Fin m) : ∃ x, F x = (b i).val := (b i).property
  choose x hx using hb
  let S : (Fin m → R) →+ G := AddMonoidHom.mk' (fun v => ∑ i, L (x i) (v i))
    (by intro v w; simp [Finset.sum_add_distrib])
  have hs (v : Fin m → R) : F (S v) = M.subtype (b.equivFun.symm v) := by
    change F (∑ i, L (x i) (v i)) = _
    simp [map_sum,hL,hx,Module.Basis.equivFun_symm_apply]
  refine ⟨S, ?_, fun y => ⟨b.equivFun ⟨F y,y,rfl⟩, ?_⟩⟩
  · intro v w he
    change F (S v) = F (S w) at he
    rw [hs, hs] at he
    exact b.equivFun.symm.injective (Subtype.ext he)
  · rw [hs, LinearEquiv.symm_apply_apply]
    rfl

end OMA.Aux_mo_140405

open OMA.S_mo_140405 OMA.Aux_mo_140405

theorem OMA.solution : type_of% @OMA.S_mo_140405.main := by
  classical
  intro p g d N R G _ _ U h hU hvec hidx
  obtain ⟨_,reps,hr⟩ := hidx
  choose j hj using hr
  let H : AddSubgroup G := ⟨⟨⟨{x | U x},fun {x y} => hU.2.1 x y⟩,hU.1⟩,fun {x} => hU.2.2 x⟩
  have hs : Function.Surjective (fun i => (QuotientAddGroup.mk' H) (reps i)) := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    refine ⟨j x, QuotientAddGroup.eq.mpr ?_⟩
    rw [add_comm, ← sub_eq_add_neg]
    exact hj x
  have : Finite (G ⧸ H) := Finite.of_surjective _ hs
  let n := H.index
  have hn : 1 ≤ n := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hm (x : G) : U (n • x) := H.nsmul_index_mem x
  obtain ⟨a,b,ha,_,hadd,hab,hba⟩ := hvec
  let f : (Fin (g*d) → R) →+ G := AddMonoidHom.mk' b hadd
  let F : G →+ (Fin (g*d) → R) := AddMonoidHom.mk' (fun x => a (n • x))
    (by intro x y; rw [smul_add]; exact funext (ha _ _ (hm x) (hm y)))
  have hF (x : G) : f (F x) = n • x := hab _ (hm x)
  have hf (v) : F (f v) = (n : R) • v := by
    change a (n • f v) = _
    rw [← map_nsmul, Nat.cast_smul_eq_nsmul]
    exact hba _
  have : IsDomain R := domain h
  have : IsPrincipalIdealRing R := principal h
  have nz : (n : R) ≠ 0 := fun e => one_ne_zero (h.2.1 n hn 1 (by simp [e]))
  obtain ⟨S,hi,hsur⟩ := OMA.Aux_mo_140405.split h n nz F f hf hF
  have ker (x : G) : IsTorsion x ↔ F x = 0 := by
    constructor
    · rintro ⟨k,hk,he⟩
      have hh := congrArg F he
      rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul R] at hh
      have nk : (k : R) ≠ 0 := fun e => one_ne_zero (h.2.1 k hk 1 (by simp [e]))
      exact (smul_eq_zero.mp hh).resolve_left nk
    · intro he
      exact ⟨n,hn,by rw [← hF, he, map_zero]⟩
  have trivialU (x : G) (hx : U x) (ht : IsTorsion x) : x = 0 := by
    have he : f (a x) = x := hab x hx
    have hh := (ker x).mp ht
    rw [← he, hf] at hh
    rw [← he, (smul_eq_zero.mp hh).resolve_left nz, map_zero]
  refine ⟨⟨(ker 0).mpr (map_zero F), ?_, ?_⟩, trivialU, ⟨j, ?_⟩,
    ⟨S, fun v w => map_add S v w, fun _ _ he => hi (congrArg F he), ?_, ?_, ?_⟩⟩
  · intro x y hx hy
    rw [ker, map_add, (ker x).mp hx, (ker y).mp hy, add_zero]
  · intro x hx
    rw [ker, map_neg, (ker x).mp hx, neg_zero]
  · intro x y hx hy he
    apply sub_eq_zero.mp
    apply trivialU
    · have hh : x - reps (j y) ∈ H := he ▸ hj x
      change x - y ∈ H
      simpa using H.sub_mem hh (show y - reps (j y) ∈ H from hj y)
    · rw [ker, map_sub, (ker x).mp hx, (ker y).mp hy, sub_self]
  · intro v hv
    apply hi
    exact ((ker _).mp hv).trans (map_zero (F.comp S)).symm
  · intro x
    obtain ⟨v,hv⟩ := hsur x
    exact ⟨v, x - S v, by rw [ker, map_sub, hv, sub_self], by abel⟩
  · intro v w t u ht hu he
    have hh := congrArg F he
    rw [map_add, map_add, (ker t).mp ht, (ker u).mp hu, add_zero, add_zero] at hh
    have hv : v = w := hi hh
    subst w
    exact ⟨rfl, add_left_cancel he⟩
