import OMAStatements.S_mo_256445
import Mathlib

-- Problem: mo-256445
-- Upstream: https://mathoverflow.net/questions/256445
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_256445
namespace OMA.Aux_mo_256445

section
variable {A B C D E F : Type} {a : A → B} {b : B → C} {c : D → E} {d : E → F}
  {u : A → D} {v : B → E} {w : C → F}

lemma flipPB (p : IsPullbackSquare a u v c) : IsPullbackSquare u a c v := by
  refine ⟨fun x => (p.1 x).symm, fun y z h => ?_⟩
  obtain ⟨x, hx, hu⟩ := p.2 z y h.symm
  exact ⟨x, hx.symm, fun t ht => hu t ht.symm⟩

lemma paste (p : IsPullbackSquare a u v c) (q : IsPullbackSquare b v w d) :
    IsPullbackSquare (b ∘ a) u w (d ∘ c) := by
  refine ⟨fun x => (q.1 _).trans (congrArg d (p.1 x)), fun y z h => ?_⟩
  obtain ⟨t, ⟨ht, ht'⟩, ut⟩ := q.2 y (c z) h
  obtain ⟨x, ⟨hx, hx'⟩, ux⟩ := p.2 t z ht'
  exact ⟨x, ⟨(congrArg b hx).trans ht, hx'⟩, fun s hs =>
    ux s ⟨ut _ ⟨hs.1, (p.1 s).trans (congrArg c hs.2)⟩, hs.2⟩⟩

lemma cancel (h : ∀ x, v (a x) = c (u x)) (q : IsPullbackSquare b v w d)
    (p : IsPullbackSquare (b ∘ a) u w (d ∘ c)) : IsPullbackSquare a u v c := by
  refine ⟨h, fun y z e => ?_⟩
  obtain ⟨x, ⟨hx, hx'⟩, ux⟩ := p.2 (b y) z ((q.1 y).trans (congrArg d e))
  exact ⟨x, ⟨(q.2 (b y) (c z) ((q.1 y).trans (congrArg d e))).unique
    ⟨hx, (h x).trans (congrArg c hx')⟩ ⟨rfl, e⟩, hx'⟩,
    fun s hs => ux s ⟨congrArg b hs.1, hs.2⟩⟩
end

variable {R S T : NilCommRing} {X Y : AlgPresheaf}

def lifts (f : AlgNatTrans X Y) (p : R.carrier →+* S.carrier) :=
  IsPullbackSquare (X.map p) (f.app R) (f.app S) (Y.map p)

lemma chain {f : AlgNatTrans X Y} {p : R.carrier →+* S.carrier}
    {q : S.carrier →+* T.carrier} (hp : lifts f p) (hq : lifts f q) :
    lifts f (q.comp p) := by
  unfold lifts
  rw [show X.map (q.comp p) = X.map q ∘ X.map p from funext (X.map_comp q p),
      show Y.map (q.comp p) = Y.map q ∘ Y.map p from funext (Y.map_comp q p)]
  exact paste hp hq

lemma bijMap (X : AlgPresheaf) {p : R.carrier →+* S.carrier}
    (h : Function.Bijective p) : Function.Bijective (X.map p) := by
  let e := RingEquiv.ofBijective p h
  let q : S.carrier →+* R.carrier := e.symm.toRingHom
  have l : q.comp p = RingHom.id _ := RingHom.ext fun x => e.symm_apply_apply x
  have r : p.comp q = RingHom.id _ := RingHom.ext fun x => e.apply_symm_apply x
  exact ⟨Function.LeftInverse.injective (g := X.map q) (fun x => by
    rw [← X.map_comp, l, X.map_id]), Function.RightInverse.surjective (g := X.map q)
      (fun x => by rw [← X.map_comp, r, X.map_id])⟩

lemma isoLift (f : AlgNatTrans X Y) {p : R.carrier →+* S.carrier}
    (h : Function.Bijective p) : lifts f p := by
  refine ⟨f.naturality p, fun y z e => ?_⟩
  obtain ⟨x, hx⟩ := (bijMap X h).2 y
  exact ⟨x, ⟨hx, (bijMap Y h).1 (by rw [← f.naturality, hx, e])⟩,
    fun t ht => (bijMap X h).1 (ht.1.trans hx.symm)⟩

lemma sqLift {f : AlgNatTrans X Y} (hf : IsSquareZeroFormallyEtale f)
    (p : R.carrier →+* S.carrier) (hs : Function.Surjective p)
    (hk : RingHom.ker p ^ 2 = ⊥) : lifts f p := by
  let Q := quotNilCommRing R (RingHom.ker p) ⟨2, hk⟩
  let m : R.carrier →+* Q.carrier := Ideal.Quotient.mk _
  let e := RingHom.quotientKerEquivOfSurjective hs
  let q : Q.carrier →+* S.carrier := e.toRingHom
  have h : lifts f m := flipPB (hf R _ hk)
  have he : q.comp m = p := RingHom.ext fun _ => rfl
  rw [← he]
  exact chain h (isoLift f (p := q) e.bijective)

lemma nilLift {f : AlgNatTrans X Y} (hf : IsSquareZeroFormallyEtale f)
    (n : ℕ) (p : R.carrier →+* S.carrier) (hs : Function.Surjective p)
    (hk : RingHom.ker p ^ (n + 2) = ⊥) : lifts f p := by
  induction n generalizing R with
  | zero => exact sqLift hf p hs hk
  | succ n ih =>
    let K := RingHom.ker p
    let J := K ^ (n + 2)
    have hj : J ^ 2 = ⊥ := by
      rw [← pow_mul, eq_bot_iff]
      exact (Ideal.pow_le_pow_right (show n + 1 + 2 ≤ (n + 2) * 2 by omega)).trans hk.le
    let Q := quotNilCommRing R J ⟨2, hj⟩
    let m : R.carrier →+* Q.carrier := Ideal.Quotient.mk J
    have le : J ≤ K := (Ideal.pow_le_pow_right (show 1 ≤ n + 2 by omega)).trans (pow_one K).le
    let q : Q.carrier →+* S.carrier := Ideal.Quotient.lift J p (fun _ hx => le hx)
    have he : q.comp m = p := RingHom.ext fun _ => rfl
    have hq : Function.Surjective q := by
      intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨m x, rfl⟩
    have hm : RingHom.ker m = J := Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem
    have sub : RingHom.ker q ≤ Ideal.map m K := by
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
      exact Ideal.mem_map_of_mem m (show r ∈ K from hx)
    have hpow : RingHom.ker q ^ (n + 2) = ⊥ := by
      apply eq_bot_iff.mpr
      refine (Ideal.pow_right_mono sub _).trans ?_
      rw [← Ideal.map_pow]
      exact (Ideal.map_quotient_self J).le
    rw [← he]
    exact chain (sqLift hf m Ideal.Quotient.mk_surjective (by rw [hm, hj])) (ih q hq hpow)

lemma nilSq (f : AlgNatTrans X Y) :
    IsNilpotentFormallyEtale f ↔ IsSquareZeroFormallyEtale f := by
  refine ⟨fun h R I hi => h R I ⟨2, hi⟩, ?_⟩
  intro h R I hi
  let Q := quotNilCommRing R I hi
  let m : R.carrier →+* Q.carrier := Ideal.Quotient.mk I
  have hm : RingHom.ker m = I := Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨n, hn⟩ := hi
  exact flipPB (nilLift h n m Ideal.Quotient.mk_surjective (by rw [hm, pow_add, hn, Ideal.bot_mul]))

lemma redNil (f : AlgNatTrans X Y) :
    IsDeRhamEtale f ↔ IsNilpotentFormallyEtale f := by
  refine ⟨?_, fun h R => h R _ R.nilpotent_nilradicalIdeal⟩
  intro h R I hi
  let Q := quotNilCommRing R I hi
  let m : R.carrier →+* Q.carrier := Ideal.Quotient.mk I
  let q := NilCommRing.mapRed m
  have bij : Function.Bijective q := by
    constructor
    · apply (RingHom.injective_iff_ker_eq_bot q).2
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := nilradicalIdeal R.carrier) x
      have hr : m r ∈ nilradicalIdeal Q.carrier :=
        Ideal.Quotient.eq_zero_iff_mem.mp (show Q.redMap (m r) = 0 from hx)
      obtain ⟨k, hk⟩ := hr
      have hp : r ^ k ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
        (show m (r ^ k) = 0 by rw [map_pow, hk])
      obtain ⟨n, hn⟩ := hi
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact ⟨k * n, by rw [pow_mul]; have hh := Ideal.pow_mem_pow hp n; rw [hn] at hh; exact hh⟩
    · intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := nilradicalIdeal Q.carrier) y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) s
      exact ⟨R.redMap r, rfl⟩
  have a : lifts f R.redMap := flipPB (h R)
  have b : lifts f Q.redMap := flipPB (h Q)
  have c : lifts f (Q.redMap.comp m) := by
    rw [show Q.redMap.comp m = q.comp R.redMap from RingHom.ext fun _ => rfl]
    exact chain a (isoLift f (p := q) bij)
  unfold lifts at c
  rw [show X.map (Q.redMap.comp m) = X.map Q.redMap ∘ X.map m from funext (X.map_comp _ _),
      show Y.map (Q.redMap.comp m) = Y.map Q.redMap ∘ Y.map m from funext (Y.map_comp _ _)] at c
  exact flipPB (cancel (f.naturality m) b c)

lemma redEq (R : NilCommRing) :
    NilCommRing.mapRed R.redMap = R.red.toNil.redMap := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun _ => rfl

lemma localD (X : AlgPresheaf) : IsDeRhamLocal (deRham X) := by
  intro R
  change Function.Bijective (X.map (NilCommRing.mapRed R.redMap))
  rw [redEq]
  apply bijMap
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).2 ?_, Ideal.Quotient.mk_surjective⟩
  rw [eq_bot_iff]
  intro x hx
  exact R.red.isReduced x (Ideal.Quotient.eq_zero_iff_mem.mp hx)

lemma ntExt {g h : AlgNatTrans X Y} (e : ∀ R x, g.app R x = h.app R x) : g = h := by
  have he : g.app = h.app := funext fun R => funext (e R)
  cases g
  cases h
  congr

lemma adj (X Y : AlgPresheaf) (hy : IsDeRhamLocal Y) :
    Function.Bijective (fun (g : AlgNatTrans (deRham X) Y) => g.comp (deRhamUnit X)) := by
  have hb (R : NilCommRing) : Function.Bijective (Y.map R.redMap) := hy R
  constructor
  · intro g h e
    apply ntExt
    intro R x
    apply (hb R).1
    rw [← g.naturality, ← h.naturality]
    change g.app _ (X.map (NilCommRing.mapRed R.redMap) x) =
      h.app _ (X.map (NilCommRing.mapRed R.redMap) x)
    rw [redEq]
    exact congrArg (fun t : AlgNatTrans X Y => t.app R.red.toNil x) e
  · intro f
    choose g hg using fun (R : NilCommRing) (x : X.obj R.red.toNil) =>
      (hb R).2 (f.app R.red.toNil x)
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro R S p x
      change X.obj R.red.toNil at x
      apply (hb S).1
      change Y.map S.redMap (g S (X.map (NilCommRing.mapRed p) x)) = _
      rw [hg, f.naturality, ← hg R x, ← Y.map_comp, ← Y.map_comp]
      congr 1
    · apply ntExt
      intro R x
      apply (hb R).1
      exact (hg R (X.map R.redMap x)).trans (f.naturality R.redMap x)

lemma invUnique {A : Type} [CommRing A] (x y : {u : A // 2 * u = 1}) : x = y :=
  Subtype.ext (left_inv_eq_right_inv ((mul_comm _ _).trans x.property) y.property)

lemma invEtale : IsDeRhamEtale invertTwoToTerminal := by
  intro R
  refine ⟨fun _ => rfl, ?_⟩
  intro b c _
  change {u : R.red.toNil.carrier // 2 * u = 1} at c
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := nilradicalIdeal R.carrier) c.val
  have hn : IsNilpotent (1 - 2 * r) := by
    apply (Ideal.Quotient.eq_zero_iff_mem (I := nilradicalIdeal R.carrier)).mp
    rw [map_sub, map_one, map_mul, map_ofNat, hr, sub_eq_zero]
    exact c.property.symm
  have hu := hn.isUnit_one_sub
  rw [sub_sub_cancel] at hu
  obtain ⟨u, h⟩ := (isUnit_of_mul_isUnit_left hu).exists_right_inv
  exact ⟨⟨u, h⟩, ⟨by cases b; rfl, invUnique _ _⟩, fun _ _ => invUnique _ _⟩

lemma lineFail : ¬ IsDeRhamEtale affineLineToTerminal := by
  let R : NilCommRing := ⟨ZMod 4, inferInstance, by
    rw [show nilradicalIdeal (ZMod 4) = nilradical (ZMod 4) from
      Ideal.ext fun _ => mem_nilradical.symm]
    exact IsNoetherianRing.isNilpotent_nilradical _⟩
  intro h
  have e : R.redMap 2 = R.redMap 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨2, by change (2 : ZMod 4) ^ 2 = 0; decide⟩
  have bad : (2 : ZMod 4) = 0 :=
    ((h R).2 PUnit.unit (R.redMap 0) rfl).unique (y₁ := (2 : R.carrier))
      (y₂ := (0 : R.carrier)) ⟨rfl, e⟩ ⟨rfl, rfl⟩
  exact (by decide : (2 : ZMod 4) ≠ 0) bad

end OMA.Aux_mo_256445

open OMA.Aux_mo_256445

theorem OMA.solution : type_of% @OMA.S_mo_256445.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, localD, adj⟩, ⟨fun _ _ f => ⟨redNil f, nilSq f⟩, ?_, ?_⟩,
    ⟨?_, invEtale, lineFail⟩⟩
  · intro X S
    constructor
    · intro g h e
      funext t
      obtain ⟨x, rfl⟩ := Quotient.exists_rep t
      exact congrArg (fun k : SetoidHom X (discObj S) => k.toFun x) e
    · intro f
      exact ⟨Quotient.lift f.toFun (fun _ _ h => f.map_rel h), rfl⟩
  · intro X Y f
    constructor
    · intro p x y h
      have e : (pi0Unit Y).toFun y = pi0Map f ((pi0Unit X).toFun x) :=
        (Quotient.sound (s := Y.rel) h).symm
      obtain ⟨t, ⟨ht, he⟩, hu⟩ := p.2 y _ e
      exact ⟨t, ⟨Quotient.exact he.symm, ht⟩, fun s hs =>
        hu s ⟨hs.2, (Quotient.sound (s := X.rel) hs.1).symm⟩⟩
    · intro h
      refine ⟨fun _ => rfl, fun y z e => ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      obtain ⟨t, ⟨ht, he⟩, hu⟩ := h x y (Quotient.exact e.symm)
      exact ⟨t, ⟨he, (Quotient.sound (s := X.rel) ht).symm⟩, fun s hs =>
        hu s ⟨Quotient.exact hs.2.symm, hs.1⟩⟩
  · intro R S
    constructor
    · intro g h e
      exact Ideal.Quotient.ringHom_ext e
    · intro f
      exact ⟨Ideal.Quotient.lift _ f (fun x hx =>
        S.isReduced _ (IsNilpotent.map (show IsNilpotent x from hx) f)), RingHom.ext fun _ => rfl⟩
  · intro X Y Z f g hf hg R
    have hp := paste (hf R) (hg R)
    exact hp
  · intro X Y Z f g hg h R
    exact cancel (fun x => (f.naturality R.redMap x).symm) (hg R) (h R)
  · intro A B _ _ φ
    rw [redNil, nilSq]
    exact ⟨fun h R I hi g b e => (h R I hi).2 g b e.symm,
      fun h R I hi => ⟨fun _ => rfl, fun g b e => h R I hi g b e.symm⟩⟩
