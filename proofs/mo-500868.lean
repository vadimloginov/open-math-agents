import OMAStatements.S_mo_500868
import Mathlib

-- Problem: mo-500868
-- Upstream: https://mathoverflow.net/questions/500868
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_500868

theorem OMA.solution : type_of% @OMA.S_mo_500868.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G M _ _ _ _
    apply (Subgroup.closure_le ..).mpr
    rintro _ ⟨g, x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    apply Subtype.ext
    apply Fintype.prod_equiv (Equiv.mulRight (⟨g, trivial⟩ : (⊤ : Subgroup G)))
    intro a
    exact (mul_smul (a : G) g x).symm
  · intro G _ H hn _ M _ _
    let f := (QuotientGroup.mk' (augSubgroup (G ⧸ H) (fixedSubgroup H M))).comp (normHom H M)
    have hf : augSubgroup G M ≤ f.ker := by
      apply (Subgroup.closure_le ..).mpr
      rintro _ ⟨g, x, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_inv]
      apply (QuotientGroup.eq_one_iff _).mpr
      apply Subgroup.subset_closure
      refine ⟨(g : G ⧸ H), normHom H M x, ?_⟩
      congr 1
      apply Subtype.ext
      let q := (g : G ⧸ H)
      have hh : (Quotient.out q)⁻¹ * g ∈ H :=
        QuotientGroup.eq.mp (Quotient.out_eq q)
      have he : Quotient.out q • (normHom H M x).val = g • (normHom H M x).val := by
        conv => lhs; arg 2; rw [← (normHom H M x).property _ hh]
        rw [← mul_smul, mul_inv_cancel_left]
      change (∏ h : H, (h : G) • (g • x)) = Quotient.out q • (normHom H M x).val
      rw [he]
      change _ = MulDistribMulAction.toMonoidHom M g (∏ h : H, (h : G) • x)
      rw [map_prod]
      let e : H ≃ H :=
        { toFun := fun h => ⟨g⁻¹ * h.val * g, by simpa using hn.conj_mem _ h.property g⁻¹⟩
          invFun := fun h => ⟨g * h.val * g⁻¹, hn.conj_mem _ h.property g⟩
          left_inv := fun h => Subtype.ext (by simp [mul_assoc])
          right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }
      apply Fintype.prod_equiv e
      intro h
      change _ = g • ((g⁻¹ * (h : G) * g) • x)
      simp [← mul_smul, mul_assoc]
    exact ⟨QuotientGroup.lift _ f hf, fun _ => rfl⟩
  · intro G _ H _ _ _ _ M _ _ x
    let e : ((⊤ : Subgroup (G ⧸ H)) × H) ≃ (⊤ : Subgroup G) :=
      Equiv.ofBijective (fun z => ⟨Quotient.out z.1.val * z.2.val, trivial⟩) (by
        have hq (q : G ⧸ H) (h : H) :
            ((Quotient.out q * h.val : G) : G ⧸ H) = q := by
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr h.property, mul_one]
          exact Quotient.out_eq q
        constructor
        · rintro ⟨a, h⟩ ⟨b, k⟩ he
          have he' : Quotient.out a.val * h.val = Quotient.out b.val * k.val :=
            congrArg Subtype.val he
          have hab : a = b := Subtype.ext (by rw [← hq a.val h, he', hq])
          subst b
          exact Prod.ext rfl (Subtype.ext (mul_left_cancel he'))
        · intro g
          let q : G ⧸ H := g.val
          refine ⟨(⟨q, trivial⟩, ⟨(Quotient.out q)⁻¹ * g.val,
            QuotientGroup.eq.mp (Quotient.out_eq q)⟩), Subtype.ext ?_⟩
          exact mul_inv_cancel_left _ _)
    change (fixedSubgroup H M).subtype (∏ q : (⊤ : Subgroup (G ⧸ H)), q.val • normHom H M x) = _
    rw [map_prod]
    change (∏ q : (⊤ : Subgroup (G ⧸ H)), (q.val • normHom H M x).val) =
      ∏ g : (⊤ : Subgroup G), g.val • x
    rw [← Fintype.prod_equiv e (fun z => (Quotient.out z.1.val * z.2.val) • x)
      (fun g => g.val • x) (fun _ => rfl), Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro q _
    change MulDistribMulAction.toMonoidHom M (Quotient.out q.val)
      (∏ h : H, h.val • x) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun h _ => (mul_smul _ _ _).symm
  · intro I _ A _ τ U _ π hc b hb
    refine ⟨(π b).comp ((Pi.evalMonoidHom A b).comp (invLimit I A τ).subtype), fun _ => rfl, ?_⟩
    intro hi x y h
    change π b (x.val b) = π b (y.val b) at h
    apply Subtype.ext
    funext j
    apply hi j
    rw [← hc (hb j), ← hc (hb j) (y.val j), x.property (hb j), y.property (hb j), h]
  · intro I _ A _ τ hid hc t ht
    exact ⟨{
      toFun := fun x => x.val t
      invFun := fun y => ⟨fun i => τ (ht i) y, fun {_ j} h => hc h (ht j) y⟩
      left_inv := fun x => Subtype.ext (funext fun i => x.property (ht i))
      right_inv := hid t (ht t)
      map_mul' := fun _ _ => rfl }⟩
  · intro p hp
    let B := Multiplicative (ZMod p)
    let X := invLimit ℕ (towerGroup p) (fun h => towerProj p h)
    let extend (n : ℕ) (v : towerGroup p n) (k : ℕ) : B :=
      if h : k < n then v ⟨k, h⟩ else 1
    refine ⟨?_, ?_, ?_⟩
    · intro n
      simp [towerGroup, Nat.card_eq_fintype_card, ZMod.card]
    · intro n m h v
      refine ⟨fun i => extend n v i.val, ?_⟩
      funext i
      exact dif_pos i.isLt
    · intro S
      let n := Fintype.card (↥S → B) + 1
      let π : X →* towerGroup p n := (Pi.evalMonoidHom (towerGroup p) n).comp X.subtype
      obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin n => fun s : ↥S => (π s.val k : B)) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
      refine ⟨n, π, ?_, ?_⟩
      · intro v
        refine ⟨⟨fun _ i => extend n v i.val, fun _ => rfl⟩, ?_⟩
        funext k
        exact dif_pos k.isLt
      · let ev (k : Fin n) : towerGroup p n →* B := Pi.evalMonoidHom (fun _ => B) k
        have hle : Subgroup.closure (S : Set X) ≤ ((ev i).comp π).eqLocus ((ev j).comp π) := by
          apply (Subgroup.closure_le ..).mpr
          intro s hs
          exact congrFun he ⟨s, hs⟩
        intro ht
        obtain ⟨a, b, hab⟩ := exists_pair_ne B
        let v : towerGroup p n := fun k => if k = i then a else b
        have hv : v ∈ Subgroup.map π (Subgroup.closure (S : Set X)) := ht.symm ▸ Subgroup.mem_top v
        obtain ⟨s, hs, h⟩ := hv
        have heq : π s i = π s j := hle hs
        rw [h] at heq
        exact hab (by simpa [v, Ne.symm hij] using heq)
