import OMAStatements.S_mo_283395
import Mathlib

-- Problem: mo-283395
-- Upstream: https://mathoverflow.net/questions/283395
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_283395.main := by
  have hbij : ∀ (k G Z X Y : Type) [CommRing k] [Group G]
      (D : OMA.S_mo_283395.RegularCoverData G Z X Y) (V : OMA.S_mo_283395.VecBundle k X)
      (z : Z), Function.Bijective (OMA.S_mo_283395.pullbackComparison D V z) := by
    intro k G Z X Y _ _ D V z
    let e := Equiv.ofBijective _ (D.eval_bij z)
    let P : {x : X // D.f x = D.p z} → Type := fun x => V.fiber x.1
    have hfun : ∀ w, OMA.S_mo_283395.pullbackComparison D V z w =
        (Equiv.piCongrLeft P e).symm w := fun w => rfl
    constructor
    · intro a b hab
      exact (Equiv.piCongrLeft P e).symm.injective ((hfun a).symm.trans (hab.trans (hfun b)))
    · intro v
      obtain ⟨w, hw⟩ := (Equiv.piCongrLeft P e).symm.surjective v
      exact ⟨w, (hfun w).trans hw⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k G Z X Y _ _ D V
    have hb := hbij k G Z X Y D V
    obtain ⟨inv, hinv⟩ : ∃ inv : ∀ z : Z, (OMA.S_mo_283395.sumPullback D V).fiber z →
        (OMA.S_mo_283395.pushforward D.f V).fiber (D.p z),
        ∀ z v, OMA.S_mo_283395.pullbackComparison D V z (inv z v) = v :=
      ⟨fun z => Function.surjInv (hb z).2, fun z => Function.surjInv_eq (hb z).2⟩
    have hinv' : ∀ z w, inv z (OMA.S_mo_283395.pullbackComparison D V z w) = w :=
      fun z w => (hb z).1 (hinv z _)
    have sig : ∀ (y1 y2 : Y) (hy : y1 = y2) (w1 : (OMA.S_mo_283395.pushforward D.f V).fiber y1)
        (w2 : (OMA.S_mo_283395.pushforward D.f V).fiber y2),
        (∀ x : {x : X // D.f x = y1}, w1 x = w2 ⟨x.1, x.2.trans hy⟩) →
        (⟨y1, w1⟩ : OMA.S_mo_283395.TotalSpace (OMA.S_mo_283395.pushforward D.f V)) =
          ⟨y2, w2⟩ := by
      intro y1 y2 hy w1 w2 hw
      subst hy
      congr 1
      funext x
      exact hw x
    have wd : ∀ (g : G) (z : Z) (v : (OMA.S_mo_283395.sumPullback D V).fiber z),
        (⟨D.p z, inv z v⟩ : OMA.S_mo_283395.TotalSpace (OMA.S_mo_283395.pushforward D.f V)) =
          ⟨D.p (D.act g z), inv (D.act g z) (OMA.S_mo_283395.fiberAct D V g z v)⟩ := by
      intro g z v
      have hy : D.p z = D.p (D.act g z) := (D.p_orbit z (D.act g z)).mpr ⟨g, rfl⟩
      have key : inv (D.act g z) (OMA.S_mo_283395.fiberAct D V g z v) =
          fun x : {x : X // D.f x = D.p (D.act g z)} => inv z v ⟨x.1, x.2.trans hy.symm⟩ := by
        apply (hb (D.act g z)).1
        rw [hinv]
        funext h
        exact (congrFun (hinv z v) (OMA.S_mo_283395.deckAct D h g)).symm
      refine sig _ _ hy _ _ (fun x => ?_)
      have := congrFun key (⟨x.1, x.2.trans hy⟩ : {x : X // D.f x = D.p (D.act g z)})
      exact this.symm
    refine ⟨Quotient.lift (fun e => (⟨D.p e.1, inv e.1 e.2⟩ :
      OMA.S_mo_283395.TotalSpace (OMA.S_mo_283395.pushforward D.f V))) (by
        rintro ⟨z, v⟩ _ ⟨g, rfl⟩
        exact wd g z v), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro q1 q2 hq
      obtain ⟨⟨z1, v1⟩, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨⟨z2, v2⟩, rfl⟩ := Quotient.exists_rep q2
      have hq' : (⟨D.p z1, inv z1 v1⟩ :
          OMA.S_mo_283395.TotalSpace (OMA.S_mo_283395.pushforward D.f V)) =
          ⟨D.p z2, inv z2 v2⟩ := hq
      have hp : D.p z1 = D.p z2 := congrArg Sigma.fst hq'
      obtain ⟨g, rfl⟩ := (D.p_orbit z1 z2).mp hp
      have h2 := (wd g z1 v1).symm.trans hq'
      have h3 : inv (D.act g z1) (OMA.S_mo_283395.fiberAct D V g z1 v1) =
          inv (D.act g z1) v2 := eq_of_heq (Sigma.mk.inj h2).2
      have h4 : OMA.S_mo_283395.fiberAct D V g z1 v1 = v2 := by
        have := congrArg (OMA.S_mo_283395.pullbackComparison D V (D.act g z1)) h3
        rwa [hinv, hinv] at this
      rw [← h4]
      exact Quotient.sound (Exists.intro g rfl)
    · rintro ⟨y, w⟩
      obtain ⟨z, rfl⟩ := D.p_surj y
      refine ⟨Quotient.mk _ ⟨z, OMA.S_mo_283395.pullbackComparison D V z w⟩, ?_⟩
      show (⟨D.p z, inv z (OMA.S_mo_283395.pullbackComparison D V z w)⟩ :
        OMA.S_mo_283395.TotalSpace (OMA.S_mo_283395.pushforward D.f V)) = ⟨D.p z, w⟩
      rw [hinv']
    · intro q
      obtain ⟨e, rfl⟩ := Quotient.exists_rep q
      rfl
    · intro z v
      exact ⟨inv z v, rfl, hinv z v⟩
    · intro z w
      show (⟨D.p z, inv z (OMA.S_mo_283395.pullbackComparison D V z w)⟩ :
        OMA.S_mo_283395.TotalSpace (OMA.S_mo_283395.pushforward D.f V)) = ⟨D.p z, w⟩
      rw [hinv']
  · intro k G Z X Y _ _ D V z
    exact ⟨hbij k G Z X Y D V z, fun g w => rfl⟩
  · intro k G Z X Y _ _ D V y
    constructor
    · intro w1 w2 hw
      funext x
      obtain ⟨z, hz⟩ := D.p_surj y
      obtain ⟨h, hh⟩ := (D.eval_bij z).2 ⟨x.1, x.2.trans hz.symm⟩
      have hh' : h.1 z = x.1 := congrArg Subtype.val hh
      have H := congrFun (congrFun (congrArg Subtype.val hw) ⟨z, hz⟩) h
      have e : (⟨h.1 z, (D.hom_over h.1 h.2 z).trans hz⟩ : {x : X // D.f x = y}) = x :=
        Subtype.ext hh'
      rw [← e]
      exact H
    · rintro ⟨s, hs⟩
      obtain ⟨z0, rfl⟩ := D.p_surj y
      let e := Equiv.ofBijective _ (D.eval_bij z0)
      let P : {x : X // D.f x = D.p z0} → Type := fun x => V.fiber x.1
      refine ⟨Equiv.piCongrLeft P e (s ⟨z0, rfl⟩), ?_⟩
      apply Subtype.ext
      funext z h
      obtain ⟨z, hz⟩ := z
      obtain ⟨g, rfl⟩ := (D.p_orbit z0 z).mp hz.symm
      have hs' := congrFun (hs g ⟨z0, rfl⟩) h
      exact (Equiv.piCongrLeft_apply_apply P e (s ⟨z0, rfl⟩)
        (OMA.S_mo_283395.deckAct D h g)).trans hs'.symm
  · intro G Z _ act act_one act_mul hfree H
    have hinvact : ∀ (g : G) (z : Z), act g⁻¹ (act g z) = z := fun g z => by
      rw [← act_mul, inv_mul_cancel, act_one]
    let SH := OMA.S_mo_283395.subgroupOrbitSetoid act act_one act_mul H
    let SG := OMA.S_mo_283395.groupOrbitSetoid act act_one act_mul
    let fq : Quotient SH → Quotient SG := Quotient.lift (fun z => Quotient.mk SG z)
      (fun a b hab => by
        obtain ⟨η, hη⟩ := hab
        exact Quotient.sound (Exists.intro η.1 hη))
    have hover : ∀ h ∈ Set.range (fun g : G => fun z : Z => Quotient.mk SH (act g z)),
        ∀ z : Z, fq (h z) = Quotient.mk SG z := by
      rintro h ⟨g, rfl⟩ z
      show Quotient.mk SG (act g z) = Quotient.mk SG z
      exact Quotient.sound (Exists.intro g⁻¹ (hinvact g z))
    refine ⟨{ act := act, act_one := act_one, act_mul := act_mul,
              p := Quotient.mk SG, f := fq,
              p_surj := fun q => Quotient.exists_rep q,
              p_orbit := fun z1 z2 => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩,
              HomSet := Set.range (fun g : G => fun z : Z => Quotient.mk SH (act g z)),
              hom_over := hover,
              hom_act_mem := fun h hh g' => by
                obtain ⟨g, rfl⟩ := hh
                exact Set.mem_range.mpr
                  ⟨g * g', funext fun z => congrArg (Quotient.mk SH) (act_mul g g' z)⟩,
              eval_bij := fun z => ⟨?_, ?_⟩ }, rfl, fun z => rfl, fun z => rfl⟩
    · rintro ⟨h1, g1, rfl⟩ ⟨h2, g2, rfl⟩ heq
      have h12 : Quotient.mk SH (act g1 z) = Quotient.mk SH (act g2 z) :=
        congrArg Subtype.val heq
      obtain ⟨η, hη⟩ := Quotient.exact h12
      have hg : g2⁻¹ * (η.1 * g1) = 1 := hfree _ z (by
        rw [act_mul, act_mul, hη, ← act_mul, inv_mul_cancel, act_one])
      have hg2 : η.1 * g1 = g2 := (inv_mul_eq_one.mp hg).symm
      apply Subtype.ext
      funext z'
      show Quotient.mk SH (act g1 z') = Quotient.mk SH (act g2 z')
      exact Quotient.sound (Exists.intro η (by
        show act η.1 (act g1 z') = act g2 z'
        rw [← act_mul, hg2]))
    · rintro ⟨x, hx⟩
      obtain ⟨z', rfl⟩ := Quotient.exists_rep x
      have hx' : Quotient.mk SG z' = Quotient.mk SG z := hx
      obtain ⟨g, hg⟩ := Quotient.exact hx'
      refine ⟨⟨fun w => Quotient.mk SH (act g⁻¹ w), Set.mem_range.mpr ⟨g⁻¹, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      show Quotient.mk SH (act g⁻¹ z) = Quotient.mk SH z'
      rw [← hg, hinvact]
