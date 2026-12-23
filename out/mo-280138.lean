import OMAStatements.S_mo_280138
import Mathlib
-- ID: mo-280138
-- UTC: 2026-12-23T03:33:00Z
-- SHA: 0f7402322d43f18deb636211fcaea4f0c06639d6
-- Model: GPT-6

open OMA.S_mo_280138 Module LinearMap
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_280138.main := by
  classical
  constructor
  · rintro ⟨f⟩
    obtain ⟨z,h⟩ := f.surjective (⟨0,1,0,0⟩ : Alg 1)
    have t : ∀ a : Alg 0, a*a = 0 ∨ a*a = 1 := by decide
    rcases t z with hz | hz
    · have := congrArg f hz
      rw [map_mul,h,map_zero] at this
      exact (by decide : (⟨0,1,0,0⟩ : Alg 1)*⟨0,1,0,0⟩ ≠ 0) this
    · have := congrArg f hz
      rw [map_mul,h,map_one] at this
      exact (by decide : (⟨0,1,0,0⟩ : Alg 1)*⟨0,1,0,0⟩ ≠ 1) this
  intro e
  haveI : Nontrivial (Alg e) := ⟨0,1,fun h => (by decide : (0 : ZMod 2) ≠ 1) (congrArg Alg.a h)⟩
  have inv : ∀ a : Alg e, a.a ≠ 0 → ∃ b, a*b = 1 := by generalize e = j; revert j; decide
  haveI loc : IsLocalRing (Alg e) := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    have hu : ∀ r : Alg e, r.a ≠ 0 → IsUnit r := fun r h => isUnit_of_dvd_one (by obtain ⟨b,hb⟩ := inv r h; exact ⟨b,hb.symm⟩)
    by_cases h : a.a = 0
    · right
      apply hu
      change 1 + -a.a ≠ (0 : ZMod 2)
      simp [h]
    exact Or.inl (hu a h)
  refine ⟨loc, ?_, ?_⟩
  · refine ⟨{ toFun := Alg.d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_⟩
    exact (by decide : ∀ i : ZMod 2, ∀ a : Alg i, a ≠ 0 → ∃ b : Alg i, (a*b).d ≠ 0) e
  intro M P _ _ _ _ _ _ π seq n
  let x : Alg e := ⟨0,1,0,0⟩
  let y : Alg e := ⟨0,0,1,0⟩
  let s : Alg e := ⟨0,0,0,1⟩
  have xy : x*y = s := by unfold x y s; generalize e = j; revert j; decide
  have yy : y*y = 0 := by unfold y; generalize e = j; revert j; decide
  have xxx : x*x*x = 0 := by unfold x; generalize e = j; revert j; decide
  let Y (i : ℕ) := range (lsmul (Alg e) (M i) y)
  suffices hi : ∀ i, Nat.card (M i) = 2^(2*i+1) ∧ Nat.card (Y i) = 2^i ∧
      ∀ m : M i, ∃ t : M i, x • m = y • t by
    have h := (hi n).1
    haveI : Finite (M n) := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
    haveI : Module.Finite (ZMod 2) (M n) := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h
  intro i
  induction i with
  | zero =>
    haveI := seq.1
    haveI := IsSimpleModule.nontrivial (Alg e) (M 0)
    obtain ⟨v,hv⟩ := exists_ne (0 : M 0)
    have kill : ∀ r : Alg e, r*r*r = 0 → ∀ m : M 0, r • m = 0 := by
      intro r hr m
      by_contra hn
      obtain ⟨a,ha⟩ := IsSimpleModule.toSpanSingleton_surjective (Alg e) hn m
      change a • r • m = m at ha
      apply hn
      have hh : (a*r)^3 • m = m := by
        rw [← mul_smul] at ha
        rw [pow_succ,sq,mul_smul,ha,mul_smul,ha,ha]
      rw [mul_pow,show r^3 = 0 by rw [pow_succ,sq,hr],mul_zero,zero_smul] at hh
      rw [← hh,smul_zero]
    have kx := kill x xxx
    have ky := kill y (by rw [yy,zero_mul])
    refine ⟨?_, ?_, fun m => ⟨0,by rw [kx,smul_zero]⟩⟩
    · have sur : Function.Surjective (fun a : ZMod 2 => a • v) := by
        intro m
        obtain ⟨r,hr⟩ := IsSimpleModule.toSpanSingleton_surjective (Alg e) hv m
        refine ⟨r.a, ?_⟩
        change r • v = m at hr
        have dec : ∀ q : Alg e, q = algebraMap (ZMod 2) (Alg e) q.a + q.b • x + q.c • y + q.d • s := by
          unfold x y s; generalize e = j; revert j; decide
        rw [← hr]
        conv => rhs; rw [dec r]
        rw [add_smul,add_smul,add_smul,algebraMap_smul,smul_assoc,smul_assoc,
          smul_assoc,← xy,mul_smul,kx,ky]
        simp
      have bij : Function.Bijective (fun a : ZMod 2 => a • v) := ⟨smul_left_injective (ZMod 2) hv,sur⟩
      rw [← Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_eq_fintype_card,ZMod.card]
      decide
    · have hz : Y 0 = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨m,rfl⟩
        exact ky m
      rw [hz]; simp
  | succ i ih =>
    obtain ⟨hm,hy,hx⟩ := ih
    obtain ⟨proj,sur,small⟩ := seq.2.1 i
    obtain ⟨u⟩ := seq.2.2 i
    haveI : Finite (M i) := Nat.finite_of_card_ne_zero (by rw [hm]; positivity)
    choose l hl using sur
    haveI : Module.Finite (Alg e) (P i) := by
      constructor
      have ht : Submodule.span (Alg e) (Set.range l) = ⊤ := by
        apply small
        apply top_unique
        intro p _
        exact Submodule.mem_sup.mpr ⟨l (π i p), Submodule.subset_span (Set.mem_range_self _),
          p - l (π i p), by rw [mem_ker,map_sub,hl,sub_self], by abel⟩
      rw [← ht]
      exact Submodule.fg_span (Set.finite_range _)
    haveI : Module.Free (Alg e) (P i) := Module.free_of_flat_of_isLocalRing
    let d := Module.finrank (Alg e) (P i)
    let b : P i ≃ₗ[Alg e] (Fin d → Alg e) := (Module.finBasis (Alg e) (P i)).equivFun
    have hp : Nat.card (P i) = 2^(4*d) := by
      rw [Nat.card_congr b.toEquiv,Nat.card_fun,Nat.card_fin,pow_mul]
      have h : Nat.card (Alg e) = 2^4 := by
        rw [Nat.card_eq_fintype_card]; generalize e = j; revert j; decide
      rw [h]
    have rad : ∀ p : P i, π i p = 0 → ∀ j, (b p j).a = 0 := by
      intro p hk j
      by_contra hn
      obtain ⟨a,ha⟩ := inv _ hn
      let f := (LinearMap.proj j : (Fin d → Alg e) →ₗ[Alg e] Alg e).comp b.toLinearMap
      have hf : f p * a = 1 := ha
      have ht : ker f = ⊤ := by
        apply small
        apply top_unique
        intro q _
        refine Submodule.mem_sup.mpr ⟨q - (f q*a) • p, ?_, (f q*a) • p, ?_, sub_add_cancel _ _⟩
        · rw [mem_ker,map_sub,map_smul,smul_eq_mul,mul_assoc,mul_comm a,hf,mul_one,sub_self]
        · rw [mem_ker,map_smul,hk,smul_zero]
      have hz : f p = 0 := mem_ker.mp (by rw [ht]; trivial)
      rw [hz,zero_mul] at hf
      exact zero_ne_one hf
    let S := lsmul (Alg e) (P i) s
    let g := (Y i).mkQ.comp (π i)
    have gs : Function.Surjective g := (Y i).mkQ_surjective.comp (seq.2.1 i).2.1
    have r0 : ∀ q : Alg e, s*q = 0 ↔ q.a = 0 := by
      unfold s; generalize e = j; revert j; decide
    have decomp : ∀ q : Alg e, q.a = 0 → ∃ a c : Alg e, q = x*a + y*c := by
      unfold x y; generalize e = j; revert j; decide
    have kg : ker g = ker S := by
      ext p
      change g p = 0 ↔ s • p = 0
      change (Y i).mkQ (π i p) = 0 ↔ _
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨m,he⟩
        change y • m = π i p at he
        have h := rad (p - y • l m) (by rw [map_sub,map_smul,hl,he,sub_self])
        apply b.injective
        rw [map_smul,map_zero]
        funext j
        change s * b p j = 0
        apply (r0 _).mpr
        specialize h j
        rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
        exact (by
          have aux : ∀ a c : Alg e, (a - y*c).a = a.a := by
            unfold y; generalize e = k; revert k; decide
          rwa [aux] at h)
      · intro h
        have hh : ∀ j, (b p j).a = 0 := by
          intro j
          apply (r0 _).mp
          have h' := congrArg b h
          rw [map_smul,map_zero] at h'
          exact congrFun h' j
        choose a c hac using fun j => decomp _ (hh j)
        have eq : p = x • b.symm a + y • b.symm c := by
          apply b.injective
          rw [map_add,map_smul,map_smul,b.apply_symm_apply,b.apply_symm_apply]
          exact funext hac
        rw [eq,map_add,map_smul,map_smul]
        obtain ⟨m,hm'⟩ := hx (π i (b.symm a))
        rw [hm']
        exact ⟨m + π i (b.symm c), smul_add _ _ _⟩
    have cs : Nat.card (range S) = 2^d := by
      let F : range S → Fin d → ZMod 2 := fun w j => (b w.val j).d
      have form : ∀ a : Alg e, s*a = ⟨0,0,0,a.a⟩ := by
        unfold s; generalize e = j; revert j; decide
      have inj : Function.Injective F := by
        rintro ⟨_,p,rfl⟩ ⟨_,q,rfl⟩ h
        apply Subtype.ext
        apply b.injective
        change b (s • p) = b (s • q)
        rw [map_smul,map_smul]
        funext j
        have hj := congrFun h j
        change (b (s • p) j).d = (b (s • q) j).d at hj
        rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,form,form] at hj
        change s * b p j = s * b q j
        rw [form,form,show (b p j).a = (b q j).a from hj]
      have onto : Function.Surjective F := by
        intro a
        let z : Fin d → Alg e := fun j => ⟨a j,0,0,0⟩
        refine ⟨⟨_,b.symm z,rfl⟩,?_⟩
        funext j
        change (b (s • b.symm z) j).d = a j
        rw [map_smul,b.apply_symm_apply,Pi.smul_apply,smul_eq_mul,form]
      rw [Nat.card_congr (Equiv.ofBijective F ⟨inj,onto⟩),Nat.card_fun,Nat.card_fin,
          Nat.card_eq_fintype_card,ZMod.card]
    have cq : Nat.card (M i ⧸ Y i) = 2^d := by
      rw [← Nat.card_congr (g.quotKerEquivOfSurjective gs).toEquiv,kg,
        Nat.card_congr S.quotKerEquivRange.toEquiv,cs]
    have hd := (Y i).card_eq_card_quotient_mul_card
    rw [hm,hy,cq,← pow_add] at hd
    have ed : d = i+1 := by
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) hd
      omega
    let jn := (ker (π i)).subtype.comp u.toLinearMap
    have ji : Function.Injective jn := Subtype.val_injective.comp u.injective
    have jr : ∀ p : P i, π i p = 0 → ∃ m, jn m = p := by
      intro p h
      obtain ⟨m,he⟩ := u.surjective ⟨p,h⟩
      exact ⟨m,congrArg Subtype.val he⟩
    have jk : ∀ m, π i (jn m) = 0 := fun m => (u m).property
    have ins : ∀ r : Alg e, r.a = 0 → ∀ m, r • jn m ∈ range S := by
      intro r hr m
      have aux : ∀ a c : Alg e, a.a = 0 → c.a = 0 → a*c = s*⟨(a*c).d,0,0,0⟩ := by
        unfold s; generalize e = k; revert k; decide
      let z : Fin d → Alg e := fun j => ⟨(r*b (jn m) j).d,0,0,0⟩
      refine ⟨b.symm z,?_⟩
      change s • b.symm z = _
      apply b.injective
      rw [map_smul,map_smul,b.apply_symm_apply]
      exact funext fun j => (aux r _ hr (rad _ (jk m) j)).symm
    have reach : ∀ p : P i, ∃ m, jn (y • m) = s • p := by
      intro p
      obtain ⟨v,hv⟩ := hx (π i p)
      obtain ⟨m,he⟩ := jr (x • p - y • l v) (by rw [map_sub,map_smul,map_smul,hl,hv,sub_self])
      exact ⟨m,by rw [map_smul,he,smul_sub,← mul_smul,← mul_smul,mul_comm y x,xy,yy,zero_smul,sub_zero]⟩
    refine ⟨?_,?_,?_⟩
    · have h := (ker (π i)).card_eq_card_quotient_mul_card
      rw [hp,Nat.card_congr ((π i).quotKerEquivOfSurjective (seq.2.1 i).2.1).toEquiv,hm,
        ← Nat.card_congr u.toEquiv,ed] at h
      apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^(2*i+1))
      rw [← h,← pow_add]
      congr 1
      omega
    · have he : (Y (i+1)).map jn = range S := by
        apply le_antisymm
        · rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
          change jn (y • m) ∈ _
          rw [map_smul]
          exact ins y rfl m
        · rintro _ ⟨p,rfl⟩
          obtain ⟨m,h⟩ := reach p
          exact ⟨_,⟨m,rfl⟩,h⟩
      rw [Nat.card_congr ((Y (i+1)).equivMapOfInjective jn ji).toEquiv,he,cs,ed]
    · intro m
      obtain ⟨p,hp'⟩ := ins x rfl m
      obtain ⟨w,hw⟩ := reach p
      exact ⟨w,ji (by rw [map_smul,hw]; exact hp'.symm)⟩
