import OMAStatements.S_mo_247557
import Mathlib

-- Problem: mo-247557
-- Upstream: https://mathoverflow.net/questions/247557
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_247557
open OMA.S_mo_247557 Function Topology
variable {X Y Z B F G K : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

lemma descend {q : X → Y} (hq : IsQuotientMap q) (f : X → Z) (hf : Continuous f)
    (he : ∀ x y, q x = q y → f x = f y) :
    ∃ d : Y → Z, Continuous d ∧ ∀ x, d (q x) = f x := by
  let d := f ∘ surjInv hq.surjective
  have hd : ∀ x, d (q x) = f x := fun x => he _ _ (surjInv_eq _ _)
  exact ⟨d, hq.continuous_iff.mpr (by rw [show d ∘ q = f from funext hd]; exact hf), hd⟩

structure Action (a : X → G → X) : Prop where
  cont : Continuous (fun z : X × G => a z.1 z.2)
  unit : ∀ x, a x 1 = x
  mul : ∀ x g h, a (a x g) h = a x (g * h)

omit [IsTopologicalGroup G] in
lemma orbitOpen {a : X → G → X} (A : Action a) {q : X → Y} (hq : IsQuotientMap q)
    (rel : ∀ x y, q x = q y ↔ ∃ g, a x g = y) : IsOpenMap q := by
  intro s hs
  rw [← hq.isOpen_preimage]
  have e : q ⁻¹' (q '' s) = ⋃ g, (fun x => a x g) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨g, hg⟩ := (rel x y).mp h.symm
      exact ⟨g, hg.symm ▸ hy⟩
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, ((rel _ _).mpr ⟨g, rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun g => hs.preimage (A.cont.comp (continuous_id.prodMk continuous_const))

lemma principal {a : X → G → X} (A : Action a) {q : X → Y} (hq : IsQuotientMap q)
    (rel : ∀ x y, q x = q y ↔ ∃ g, a x g = y)
    (loc : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, ∀ g, a y g ∈ V) ∧
      ∃ c : V → G, Continuous c ∧ ∀ y : V, ∀ g (h : a y g ∈ V), c ⟨a y g,h⟩ = c y * g) :
    IsPrincipalBundle a q := by
  have inv : ∀ x g, q (a x g) = q x := fun x g => ((rel _ _).mpr ⟨g,rfl⟩).symm
  refine ⟨A.cont,A.unit,A.mul,hq.continuous,inv,?_⟩
  intro b
  obtain ⟨x,rfl⟩ := hq.surjective b
  obtain ⟨V,hV,hx,stable,c,hc,ec⟩ := loc x
  let U := q '' V
  have ho := orbitOpen A hq rel
  refine ⟨U,ho V hV,⟨x,hx,rfl⟩,?_⟩
  have sub : q ⁻¹' U ⊆ V := by
    rintro y ⟨z,hz,e⟩
    obtain ⟨g,rfl⟩ := (rel z y).mp e
    exact stable z hz g
  let W := q ⁻¹' U
  let k : W → G := fun y => c ⟨y,sub y.property⟩
  have ck : Continuous k := hc.comp (continuous_subtype_val.subtype_mk _)
  let r := U.restrictPreimage q
  have hr : IsQuotientMap r := (ho.restrictPreimage U).isQuotientMap
    hq.continuous.restrictPreimage (hq.surjective.restrictPreimage U)
  obtain ⟨s,cs,es⟩ := descend hr (fun y : W => a y (k y)⁻¹)
    (A.cont.comp (continuous_subtype_val.prodMk ck.inv)) (by
      rintro ⟨y,hy⟩ ⟨z,hz⟩ e
      obtain ⟨g,rfl⟩ := (rel y z).mp (congrArg Subtype.val e)
      change a y (k ⟨y,hy⟩)⁻¹ = a (a y g) (c ⟨a y g,sub hz⟩)⁻¹
      rw [ec ⟨y,sub hy⟩ g (sub hz), A.mul, mul_inv_rev, mul_inv_cancel_left]
      )
  have qs : ∀ u : U, q (s u) = u.val := by
    intro u
    obtain ⟨y,rfl⟩ := hr.surjective u
    rw [es, inv]
    rfl
  let j : U × G → W := fun z => ⟨a (s z.1) z.2, by
    change q _ ∈ U
    rw [inv, qs]
    exact z.1.property⟩
  have ej (y : W) (g : G) : (j (r y,g)).val = a y ((k y)⁻¹ * g) := by
    change a (s (r y)) g = _
    rw [es,A.mul]
  refine ⟨{ toFun := fun y => (r y,k y)
            invFun := j
            left_inv := fun y => Subtype.ext (by rw [ej,inv_mul_cancel,A.unit])
            right_inv := ?_
            continuous_toFun := hr.continuous.prodMk ck
            continuous_invFun := (A.cont.comp ((cs.comp continuous_fst).prodMk continuous_snd)).subtype_mk _ },
          fun _ => rfl, ?_⟩
  · rintro ⟨u,g⟩
    obtain ⟨y,rfl⟩ := hr.surjective u
    apply Prod.ext
    · apply Subtype.ext
      change q (j (r y,g)).val = q y
      rw [ej,inv]
    · change k (j (r y,g)) = g
      have e : j (r y,g) = (⟨a y ((k y)⁻¹ * g),by
        change q _ ∈ U
        rw [inv]
        exact y.property⟩ : W) := Subtype.ext (ej y g)
      rw [e]
      exact (ec ⟨y,sub y.property⟩ _ _).trans (mul_inv_cancel_left (k y) g)
  · intro y g h
    exact Prod.ext (Subtype.ext (inv y g)) (ec ⟨y,sub y.property⟩ g (sub h))

omit [IsTopologicalGroup G] in
lemma fiberChart {a : X → K → X} {p : X → B} (P : IsPrincipalBundle a p)
    {d : Y → G → Y} (D : Action d)
    (ρ : G →* K) (cr : Continuous ρ) (op : IsOpenMap ρ) (sr : Surjective ρ)
    (r : Y → F) (hr : IsQuotientMap r) (ro : IsOpenMap r)
    (rr : ∀ y z, r y = r z ↔ ∃ g, ρ g = 1 ∧ d y g = z)
    (q : X × Y → Z) (cq : Continuous q) (oq : IsOpenMap q) (sq : Surjective q)
    (rel : ∀ x y z, q (x,y) = q (x,z) → ∃ g, a x (ρ g) = x ∧ d y g = z)
    (eq : ∀ x y g, q (a x (ρ g),d y g) = q (x,y))
    (p' : Z → B) (ep : ∀ x y, p' (q (x,y)) = p x)
    (U : Set B) (t : U → X) (ct : Continuous t) (et : ∀ u, p (t u) = u.val)
    (c : (p ⁻¹' U) → K) (cc : Continuous c)
    (ec : ∀ x : p ⁻¹' U, a (t ⟨p x,x.property⟩) (c x) = x.val)
    (eu : ∀ u k l, a (t u) k = a (t u) l → k = l) :
    ∃ φ : (p' ⁻¹' U) ≃ₜ U × F, (∀ z, (φ z).1.val = p' z) ∧
      ∀ u y, (φ.symm (u,r y)).val = q (t u,y) := by
  have oi : IsOpenMap (@id Y) := by intro s hs; simpa using hs
  have ou : IsOpenMap (@id U) := by intro s hs; simpa using hs
  obtain ⟨n,cn,en⟩ := descend ((oi.prodMap op).isQuotientMap (continuous_id.prodMap cr)
    (surjective_id.prodMap sr)) (fun w : Y × G => r (d w.1 w.2))
    (hr.continuous.comp D.cont) (by
      rintro ⟨y,g⟩ ⟨z,h⟩ e
      change (y,ρ g) = (z,ρ h) at e
      obtain ⟨rfl,e'⟩ := Prod.mk.inj e
      exact (rr _ _).mpr ⟨g⁻¹ * h,by simp [e'],by simp [D.mul]⟩)
  have nn (y : Y) (g : G) : n (y,ρ g) = r (d y g) := en (y,g)
  obtain ⟨j,cj,ej⟩ := descend ((ou.prodMap ro).isQuotientMap
    (continuous_id.prodMap hr.continuous) (surjective_id.prodMap hr.surjective))
    (fun w : U × Y => q (t w.1,w.2))
    (cq.comp ((ct.comp continuous_fst).prodMk continuous_snd)) (by
      rintro ⟨u,y⟩ ⟨v,z⟩ e
      change (u,r y) = (v,r z) at e
      obtain ⟨rfl,e'⟩ := Prod.mk.inj e
      obtain ⟨g,hg,rfl⟩ := (rr _ _).mp e'
      simpa only [hg,P.2.1] using (eq (t u) y g).symm)
  have jj (u : U) (y : Y) : j (u,r y) = q (t u,y) := ej (u,y)
  have pj (w : U × F) : p' (j w) = w.1.val := by
    obtain ⟨u,f⟩ := w
    obtain ⟨y,rfl⟩ := hr.surjective f
    rw [jj,ep,et]
  let W := p' ⁻¹' U
  let J : U × F → W := fun w => ⟨j w,show p' _ ∈ U from (pj w).symm ▸ w.1.property⟩
  have inj : Injective J := by
    rintro ⟨u,f⟩ ⟨v,l⟩ e
    have e' : j (u,f) = j (v,l) := congrArg Subtype.val e
    have uv : u = v := Subtype.ext ((pj _).symm.trans ((congrArg p' e').trans (pj _)))
    subst v
    obtain ⟨y,rfl⟩ := hr.surjective f
    obtain ⟨z,rfl⟩ := hr.surjective l
    rw [jj,jj] at e'
    obtain ⟨g,hg,eg⟩ := rel _ _ _ e'
    exact Prod.ext rfl ((rr _ _).mpr ⟨g,eu u _ _ (hg.trans (P.2.1 _).symm),eg⟩)
  let L := q ⁻¹' W
  let b : L → U := fun w => ⟨p w.val.1,by
    rw [← ep w.val.1 w.val.2]
    exact w.property⟩
  let k : L → K := fun w => c ⟨w.val.1,(b w).property⟩
  have ck : Continuous k := cc.comp (continuous_subtype_val.fst.subtype_mk _)
  let m : L → U × F := fun w => (b w,n (w.val.2,(k w)⁻¹))
  have cm : Continuous m := ((P.2.2.2.1.comp continuous_subtype_val.fst).subtype_mk _).prodMk
    (cn.comp (continuous_subtype_val.snd.prodMk ck.inv))
  have jm (w : L) : J (m w) = W.restrictPreimage q w := by
    apply Subtype.ext
    change j (b w,n (w.val.2,(k w)⁻¹)) = q w.val
    obtain ⟨g,hg⟩ := sr (k w)
    have h : a (t (b w)) (ρ g) = w.val.1 := by rw [hg]; exact ec ⟨w.val.1,(b w).property⟩
    rw [← hg,← map_inv,nn,jj,← eq _ _ g,h,D.mul,inv_mul_cancel,D.unit]
  have hw := (oq.restrictPreimage W).isQuotientMap cq.restrictPreimage (sq.restrictPreimage W)
  obtain ⟨i,ci,ei⟩ := descend hw m cm (fun x y e => inj ((jm x).trans (e.trans (jm y).symm)))
  have ji (z : W) : J (i z) = z := by
    obtain ⟨w,rfl⟩ := hw.surjective z
    rw [ei,jm]
  refine ⟨{ toFun := i
            invFun := J
            left_inv := ji
            right_inv := fun w => inj (ji (J w))
            continuous_toFun := ci
            continuous_invFun := cj.subtype_mk _ },?_,jj⟩
  intro z
  exact (pj (i z)).symm.trans (congrArg (fun w : W => p' w.val) (ji z))

omit [IsTopologicalGroup K] in
lemma charts {a : X → K → X} {p : X → B} (P : IsPrincipalBundle a p) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ c : (p ⁻¹' U) → K, Continuous c ∧
      (∀ x : p ⁻¹' U, ∀ g (h : p (a x g) ∈ U), c ⟨a x g,h⟩ = c x * g) ∧
      ∃ t : U × K → X, Continuous t ∧ (∀ u k, p (t (u,k)) = u.val) ∧
      (∀ u k g, a (t (u,k)) g = t (u,k*g)) ∧
      (∀ x : p ⁻¹' U, t (⟨p x,x.property⟩,c x) = x.val) ∧
      ∀ u k l, t (u,k) = t (u,l) → k = l := by
  obtain ⟨U,ho,hb,φ,hφ,eφ⟩ := P.2.2.2.2.2 b
  refine ⟨U,ho,hb,fun x => (φ x).2,φ.continuous.snd,
    fun x g h => congrArg Prod.snd (eφ x g h),fun z => (φ.symm z).val,
    continuous_subtype_val.comp φ.symm.continuous,?_,?_,?_,?_⟩
  · intro u k
    rw [← hφ,φ.apply_symm_apply]
  · intro u k g
    have h : p (a (φ.symm (u,k)) g) ∈ U := by
      rw [P.2.2.2.2.1]
      exact (φ.symm (u,k)).property
    have e := eφ (φ.symm (u,k)) g h
    rw [φ.apply_symm_apply] at e
    exact congrArg Subtype.val (φ.injective (e.trans (φ.apply_symm_apply _).symm))
  · intro x
    have e : (⟨p x,x.property⟩, (φ x).2) = φ x := Prod.ext (Subtype.ext (hφ x).symm) rfl
    rw [e]
    exact congrArg Subtype.val (φ.symm_apply_apply x)
  · intro u k l e
    exact congrArg Prod.snd (φ.symm.injective (Subtype.ext e))

omit [IsTopologicalGroup G] in
lemma bundles {a : X → K → X} {p : X → B} (P : IsPrincipalBundle a p)
    {d : Y → G → Y} (D : Action d)
    (ρ : G →* K) (cr : Continuous ρ) (op : IsOpenMap ρ) (sr : Surjective ρ)
    (r : Y → F) (hr : IsQuotientMap r) (ro : IsOpenMap r)
    (rr : ∀ y z, r y = r z ↔ ∃ g, ρ g = 1 ∧ d y g = z)
    (q : X × Y → Z) (cq : Continuous q) (oq : IsOpenMap q) (sq : Surjective q)
    (rel : ∀ x y z, q (x,y) = q (x,z) → ∃ g, a x (ρ g) = x ∧ d y g = z)
    (eq : ∀ x y g, q (a x (ρ g),d y g) = q (x,y))
    (p' : Z → B) (ep : ∀ x y, p' (q (x,y)) = p x)
    : IsFiberBundle (F := F) p' ∧ ∀ x : X,
      ∃ φ : F ≃ₜ {z // p' z = p x}, ∀ y, (φ (r y)).val = q (x,y) := by
  have build := fiberChart P D ρ cr op sr r hr ro rr q cq oq sq rel eq p' ep
  have localChart (b : B) : ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∀ x : X, p x ∈ U → ∃ φ : (p' ⁻¹' U) ≃ₜ U × F,
        (∀ z, (φ z).1.val = p' z) ∧
        ∀ (h : p x ∈ U) y, (φ.symm (⟨p x,h⟩,r y)).val = q (x,y) := by
    obtain ⟨U,ho,hb,c,cc,_,t,ct,pt,at',tc,_inj⟩ := charts P b
    refine ⟨U,ho,hb,?_⟩
    intro x hx
    let k := c ⟨x,hx⟩
    obtain ⟨φ,hφ,eφ⟩ := build U (fun u => t (u,k))
      (ct.comp (continuous_id.prodMk continuous_const)) (fun u => pt u k)
      (fun z => k⁻¹ * c z) (continuous_const.mul cc)
      (by intro z; rw [at',mul_inv_cancel_left,tc])
      (by intro u g l e; rw [at',at'] at e; exact mul_left_cancel (_inj _ _ _ e))
    refine ⟨φ,hφ,fun h y => ?_⟩
    rw [eφ]
    exact congrArg (fun w => q (w,y)) (tc ⟨x,hx⟩)
  constructor
  · refine ⟨(oq.isQuotientMap cq sq).continuous_iff.mpr ?_,?_⟩
    · have e : p' ∘ q = p ∘ Prod.fst := funext fun w => ep w.1 w.2
      rw [e]
      exact P.2.2.2.1.comp continuous_fst
    intro b
    obtain ⟨U,ho,hb,h⟩ := localChart b
    obtain ⟨V,_,hv,_,_,_,t,_,pt,_⟩ := charts P b
    let x := t (⟨b,hv⟩,1)
    have px : p x = b := pt _ _
    obtain ⟨φ,hφ,_⟩ := h x (px.symm ▸ hb)
    exact ⟨U,ho,hb,φ,hφ⟩
  · intro x
    obtain ⟨U,_,hx,h⟩ := localChart (p x)
    obtain ⟨φ,hφ,eφ⟩ := h x hx
    let u : U := ⟨p x,hx⟩
    let W := {z // p' z = p x}
    let i : W → (p' ⁻¹' U) := fun z => ⟨z.val,show p' z.val ∈ U by rw [z.property]; exact hx⟩
    let j : F → W := fun f => ⟨(φ.symm (u,f)).val,by
      rw [← hφ,φ.apply_symm_apply]⟩
    refine ⟨{ toFun := j
              invFun := fun z => (φ (i z)).2
              left_inv := fun f => congrArg Prod.snd (φ.apply_symm_apply (u,f))
              right_inv := ?_
              continuous_toFun := (continuous_subtype_val.comp (φ.symm.continuous.comp
                (continuous_const.prodMk continuous_id))).subtype_mk _
              continuous_invFun := (φ.continuous.comp (continuous_subtype_val.subtype_mk _)).snd },
            eφ hx⟩
    intro z
    have e : (u,(φ (i z)).2) = φ (i z) :=
      Prod.ext (Subtype.ext ((hφ (i z)).trans z.property).symm) rfl
    apply Subtype.ext
    change (φ.symm (u,(φ (i z)).2)).val = z.val
    rw [e,φ.symm_apply_apply]

end OMA.Aux_mo_247557

open OMA.S_mo_247557 OMA.Aux_mo_247557 Function Topology

theorem OMA.solution : type_of% @OMA.S_mo_247557.main := by
  intro G E B X C _ _ _ H _ _ _ _ _ a p d f x₀ R hE P hX Q
  let ρ := QuotientGroup.mk' H
  let r := Quotient.mk (subOrbitSetoid P H)
  let q := Quotient.mk (diagOrbitSetoid P Q)
  have hr : IsQuotientMap r := isQuotientMap_quotient_mk'
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have A : Action a := ⟨P.1,P.2.1,P.2.2.1⟩
  have cr : Continuous ρ := R.2.2.2.1
  have AH : Action (fun e (h : H) => a e h) :=
    ⟨A.cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
     A.unit,fun e g h => A.mul e g h⟩
  have rh (e z : E) : r e = r z ↔ ∃ h : H, a e h = z := Quotient.eq
  have ro := orbitOpen AH hr rh
  have ph : IsPrincipalBundle (fun e (h : H) => a e h) r := by
    apply principal AH hr rh
    intro e
    obtain ⟨U,ho,he,c,cc,ec,_⟩ := charts P (p e)
    obtain ⟨T,ht,hm,k,ck,ek,_⟩ := charts R (ρ (c ⟨e,he⟩))
    let S : Set (p ⁻¹' U) := (ρ ∘ c) ⁻¹' T
    let V := Subtype.val '' S
    have sub : ∀ y ∈ V, p y ∈ U := by
      rintro _ ⟨z,_,rfl⟩
      exact z.property
    let i : V → (p ⁻¹' U) := fun y => ⟨y,sub y y.property⟩
    have hi (y : V) : ρ (c (i y)) ∈ T := by
      rcases y with ⟨_,z,hz,rfl⟩
      exact hz
    refine ⟨V,(ho.preimage P.2.2.2.1).isOpenMap_subtype_val S
      (ht.preimage (cr.comp cc)),⟨⟨e,he⟩,hm,rfl⟩,?_,
      fun y => k ⟨c (i y),hi y⟩,
      ck.comp ((cc.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _),?_⟩
    · intro y hy g
      have hy' : p (a y g) ∈ U := by rw [P.2.2.2.2.1]; exact sub y hy
      refine ⟨⟨a y g,hy'⟩,?_,rfl⟩
      change ρ (c ⟨a y g,hy'⟩) ∈ T
      rw [ec (i ⟨y,hy⟩) g hy',map_mul,show ρ g = 1 from (QuotientGroup.eq_one_iff _).mpr g.property,mul_one]
      exact hi ⟨y,hy⟩
    · intro y g h
      have e' : c (i ⟨a y g,h⟩) = c (i y) * g := ec (i y) g _
      have ht' : ρ (c (i y) * g) ∈ T := by rw [← e']; exact hi _
      exact (congrArg k (Subtype.ext e')).trans (ek ⟨_,hi y⟩ g ht')
  have AD : Action (diagAct a d) := by
    refine ⟨(A.cont.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      (Q.1.comp (continuous_fst.snd.prodMk (cr.comp continuous_snd))),?_,?_⟩
    · intro w
      exact Prod.ext (A.unit _) (by change d w.2 (ρ 1) = _; rw [map_one,Q.2.1])
    · intro w g l
      exact Prod.ext (A.mul _ _ _) (by
        change d (d w.2 (ρ g)) (ρ l) = d w.2 (ρ (g*l))
        rw [Q.2.2.1,map_mul])
  have rq (w z : E × X) : q w = q z ↔ ∃ g, diagAct a d w g = z := Quotient.eq
  have qo := orbitOpen AD hq rq
  have pd : IsPrincipalBundle (diagAct a d) q := by
    apply principal AD hq rq
    intro w
    obtain ⟨U,ho,hw,c,cc,ec,_⟩ := charts P (p w.1)
    refine ⟨(p ∘ Prod.fst) ⁻¹' U,ho.preimage (P.2.2.2.1.comp continuous_fst),hw,?_,
      fun y => c ⟨y.val.1,y.property⟩,cc.comp (continuous_subtype_val.fst.subtype_mk _),
      fun y g h => ec ⟨y.val.1,y.property⟩ g h⟩
    intro y hy g
    change p (a y.1 g) ∈ U
    rw [P.2.2.2.2.1]
    exact hy
  have D : Action (fun x g => d x (ρ g)) :=
    ⟨Q.1.comp (continuous_fst.prodMk (cr.comp continuous_snd)),
     fun x => by rw [map_one,Q.2.1],fun x g h => by rw [Q.2.2.1,map_mul]⟩
  have oi : IsOpenMap (@id X) := by intro s hs; simpa using hs
  have bg := bundles P D (MonoidHom.id G) continuous_id
    (by intro s hs; change IsOpen (id '' s); simpa using hs) surjective_id
    id (oi.isQuotientMap continuous_id surjective_id) oi
    (by
      intro y z
      change y = z ↔ ∃ g : G, g = 1 ∧ d y (ρ g) = z
      simp [Q.2.1])
    q hq.continuous qo hq.surjective
    (by
      intro x y z h
      obtain ⟨g,hg⟩ := (rq _ _).mp h
      exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩)
    (fun x y g => ((rq (x,y) _).mpr ⟨g,rfl⟩).symm)
    (projToBG P Q) (fun _ _ => rfl)
  have bq := bundles Q A ρ cr QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective
    r hr ro (by
      intro y z
      rw [rh]
      constructor
      · rintro ⟨g,hg⟩
        exact ⟨g,(QuotientGroup.eq_one_iff _).mpr g.property,hg⟩
      · rintro ⟨g,hg,e⟩
        exact ⟨⟨g,(QuotientGroup.eq_one_iff _).mp hg⟩,e⟩)
    (q ∘ Prod.swap) (hq.continuous.comp continuous_swap)
    (qo.comp (Homeomorph.prodComm X E).isOpenMap)
    (hq.surjective.comp (Homeomorph.prodComm X E).surjective)
    (by
      intro x y z h
      obtain ⟨g,hg⟩ := (rq (y,x) (z,x)).mp h
      exact ⟨g,congrArg Prod.snd hg,congrArg Prod.fst hg⟩)
    (fun x y g => ((rq (y,x) _).mpr ⟨g,rfl⟩).symm)
    (mapBProj P Q) (fun _ _ => rfl)
  obtain ⟨φ,hφ⟩ := bq.2 x₀
  refine ⟨⟨hE,ph⟩,⟨by infer_instance,pd,bg.1⟩,bq.1,hr.continuous_iff.mpr ?_,?_,
    fun _ => rfl,φ,?_⟩
  · exact hq.continuous.comp (continuous_id.prodMk continuous_const)
  · intro y
    obtain ⟨e,rfl⟩ := hr.surjective y
    rfl
  · intro y
    obtain ⟨e,rfl⟩ := hr.surjective y
    exact hφ e
