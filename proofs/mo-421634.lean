import OMAStatements.S_mo_421634
import Mathlib

-- Problem: mo-421634
-- Upstream: https://mathoverflow.net/questions/421634
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_421634
open OMA.S_mo_421634

instance grp (A : AbGrp) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel := A.add_left_neg
  nsmul := nsmul A
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (nsmul A)

def hom {A B : AbGrp} (f : AbHom A B) : A.carrier →+ B.carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

lemma fin {X : Type} : IsFiniteType X ↔ Finite X := by
  constructor
  · rintro ⟨_, f, h⟩
    exact Finite.of_surjective f h
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
    exact ⟨n, e.symm, e.symm.surjective⟩

variable {p : ℕ}

def frac (p : ℕ) (a : ℤ) (k : ℕ) : (pruferGrp p).carrier :=
  Quot.mk (PruferRel p) (a,k)

lemma feq {a b : ℤ} {k l : ℕ} (q : ℤ)
    (h : a * (p : ℤ)^l - b * (p : ℤ)^k = q * ((p : ℤ)^k * (p : ℤ)^l)) :
    frac p a k = frac p b l := by
  apply Quot.sound
  exact ⟨q, by simpa only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow, pow_add] using h⟩

lemma fmul (p n : ℕ) (a : ℤ) (k : ℕ) :
    n • frac p a k = frac p (n*a) k := by
  induction n with
  | zero =>
    change frac p 0 0 = _
    apply feq 0
    simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    change frac p ((n*a)*↑(p^k : ℕ) + a*↑(p^k : ℕ)) (k+k) = _
    apply feq 0
    push_cast
    rw [pow_add]
    ring

lemma pdiv (p : ℕ) (x : (pruferGrp p).carrier) : ∃ y : (pruferGrp p).carrier, p • y = x := by
  obtain ⟨⟨a,k⟩, rfl⟩ := Quot.exists_rep x
  refine ⟨frac p a (k+1), ?_⟩
  rw [fmul]
  apply feq 0
  rw [pow_succ]
  ring

lemma divNat (hp : p.Prime) (n : ℕ) : n ≠ 0 →
    Function.Surjective (fun x : (pruferGrp p).carrier => n • x) := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => exact fun _ x => ⟨x, one_smul ℕ x⟩
  | mul a b ha hb =>
    intro h x
    obtain ⟨y, rfl⟩ := ha (left_ne_zero_of_mul h) x
    obtain ⟨z, rfl⟩ := hb (right_ne_zero_of_mul h) y
    exact ⟨z, mul_smul a b z⟩
  | prime n hn =>
    intro _ x
    by_cases h : n = p
    · subst n
      exact pdiv p x
    obtain ⟨⟨a,k⟩, rfl⟩ := Quot.exists_rep x
    obtain ⟨u,v,e⟩ := ((Nat.coprime_primes hn hp).mpr h).pow_right k |>.isCoprime
    push_cast at e
    refine ⟨frac p (u*a) k, ?_⟩
    dsimp only
    rw [fmul]
    apply feq (-v*a)
    linear_combination a * (p : ℤ)^k * e

lemma pfin (hp : p.Prime) : Finite (PTorsion p (pruferGrp p)) := by
  let F : Fin p → (pruferGrp p).carrier := fun i => frac p i.val 1
  suffices h : ∀ x : PTorsion p (pruferGrp p), x.val ∈ Set.range F from
    Finite.of_injective (fun x => (⟨x.val, h x⟩ : Set.range F))
      (fun _ _ he => Subtype.ext (congrArg (fun t : Set.range F => t.val) he))
  rintro ⟨x,hx⟩
  change p • x = (0 : (pruferGrp p).carrier) at hx
  obtain ⟨⟨a,k⟩, rfl⟩ := Quot.exists_rep x
  change p • frac p a k = frac p 0 0 at hx
  rw [fmul] at hx
  have pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  let test : PruferCarrier p → Prop := Quot.lift
    (fun x : ℤ × ℕ => ∃ q : ℤ, x.1 = q * (p : ℤ)^x.2) (by
      intro x y h
      obtain ⟨q,hq⟩ := h
      simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow, pow_add] at hq
      apply propext
      constructor
      · rintro ⟨t,ht⟩
        refine ⟨t-q, mul_left_cancel₀ (pow_ne_zero x.2 pos.ne') ?_⟩
        linear_combination (p : ℤ)^y.2 * ht - hq
      · rintro ⟨t,ht⟩
        refine ⟨t+q, mul_left_cancel₀ (pow_ne_zero y.2 pos.ne') ?_⟩
        linear_combination (p : ℤ)^x.2 * ht + hq)
  have ht : test (frac p (p*a) k) := by
    rw [hx]
    exact ⟨0, by simp⟩
  obtain ⟨q,hq⟩ : ∃ q : ℤ, (p : ℤ)*a = q * (p : ℤ)^k := ht
  have hn := Int.emod_nonneg q pos.ne'
  have hl := Int.emod_lt_of_pos q pos
  refine ⟨⟨(q % p).toNat, by omega⟩, ?_⟩
  change frac p ↑(q % p : ℤ).toNat 1 = frac p a k
  apply feq (-(q / p))
  rw [Int.toNat_of_nonneg hn, pow_one]
  linear_combination (p : ℤ)^k * Int.emod_add_mul_ediv q p - hq

lemma factor {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [DivisibleBy Y ℤ]
    (f : X →+ Y) (h : ∀ x : X, p • x = 0 → f x = 0) :
    ∃ g : X →+ Y, ∀ x, p • g x = f x := by
  let m : X →+ X := nsmulAddMonoidHom p
  let e := AddMonoidHom.liftOfSurjective (G₃ := Y) m.rangeRestrict m.rangeRestrict_surjective
  let t : {g : X →+ Y // m.rangeRestrict.ker ≤ g.ker} :=
    ⟨f, fun x hx => h x (congrArg (fun z : m.range => z.val)
      (show m.rangeRestrict x = 0 from hx))⟩
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible Y).extension_property_addMonoidHom
    m.range.subtype Subtype.val_injective (e t)
  refine ⟨g, fun x => ?_⟩
  rw [← map_nsmul]
  exact (DFunLike.congr_fun hg (m.rangeRestrict x)).trans
    (DFunLike.congr_fun (congrArg (fun z => z.val) (e.symm_apply_apply t)) x)

lemma dualmul (D : LambdaMod) (n : ℕ) (f : AbHom D.toAbGrp (pruferGrp p)) (x : D.carrier) :
    (nsmul (pontryaginDual p D).toAbGrp n f).toFun x = n • hom f x := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih =>
    rw [succ_nsmul]
    exact congrArg (fun z => z + hom f x) ih

lemma dual (hp : p.Prime) (D : LambdaMod) (hd : IsFiniteType (PTorsion p D.toAbGrp)) :
    HasMuZero p (pontryaginDual p D) := by
  let A := pruferGrp p
  let B := (pontryaginDual p D).toAbGrp
  let : DivisibleBy A.carrier ℕ := divisibleByOfSMulRightSurj _ _ (fun {_} => divNat hp _)
  let : DivisibleBy A.carrier ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have := fin.mp hd
  have := pfin hp
  let r (f : AbHom D.toAbGrp A) (x : PTorsion p D.toAbGrp) : PTorsion p A :=
    ⟨hom f x.val, by
      change p • hom f x.val = 0
      rw [← map_nsmul, show p • x.val = 0 from x.property, map_zero]⟩
  apply fin.mpr
  apply Finite.of_injective (fun q : Quot (ModPRel p B) => r q.out)
  intro x y he
  let f : AbHom D.toAbGrp A := x.out
  let g : AbHom D.toAbGrp A := y.out
  obtain ⟨u,hu⟩ := factor (p := p) (hom f - hom g) (fun z hz =>
    sub_eq_zero.mpr (congrArg (fun t : PTorsion p A => t.val) (congrFun he ⟨z,hz⟩)))
  rw [← x.out_eq, ← y.out_eq]
  apply Quot.sound
  let v : AbHom D.toAbGrp A := ⟨u, map_add u⟩
  refine ⟨v, ?_⟩
  suffices hh : ∀ a b : AbHom D.toAbGrp A, a.toFun = b.toFun → a = b by
    apply hh
    funext z
    rw [dualmul]
    exact (hu z).symm
  rintro ⟨a,_⟩ ⟨b,_⟩ h
  cases h
  rfl

section Coh
variable {G : OMA.S_mo_421634.FiniteGrp} {A : AbGrp} (α : GrpAction G A)

def delta : A.carrier →+ (G.carrier → A.carrier) :=
  AddMonoidHom.mk' (fun a g => α.act g a - a) (by
    intro x y
    funext g
    change α.act g (A.add x y) - (x+y) = (α.act g x - x) + (α.act g y - y)
    rw [α.act_add]
    change (α.act g x + α.act g y) - (x+y) = _
    abel)

def cls (c : Cocycle1 G A α) : (H1 G A α).carrier :=
  Quot.mk (CoboundaryRel G A α) c

lemma clsEq (c d : Cocycle1 G A α) :
    cls α c = cls α d ↔ ∃ a, c.toFun - d.toFun = delta α a := by
  let s : Setoid (Cocycle1 G A α) :=
    { r := fun x y => ∃ a, x.toFun - y.toFun = delta α a
      iseqv := by
        constructor
        · exact fun x => ⟨0, by rw [sub_self, map_zero]⟩
        · rintro x y ⟨a,h⟩
          exact ⟨-a, by rw [map_neg, ← h, neg_sub]⟩
        · rintro x y z ⟨a,h⟩ ⟨b,k⟩
          exact ⟨a+b, by rw [map_add, ← h, ← k, sub_add_sub_cancel]⟩ }
  let f : Quot (CoboundaryRel G A α) → Quotient s :=
    Quot.lift (Quotient.mk s) (by
      rintro x y ⟨a,h⟩
      exact Quotient.sound (s := s) ⟨a, funext h⟩)
  constructor
  · intro h
    exact Quotient.exact (s := s) (a := c) (b := d) (congrArg f h)
  · rintro ⟨a,h⟩
    exact Quot.sound (r := CoboundaryRel G A α) ⟨a, congrFun h⟩

lemma clsMul (n : ℕ) (c : Cocycle1 G A α) :
    ∃ d : Cocycle1 G A α, cls α d = n • cls α c ∧ d.toFun = n • c.toFun := by
  induction n with
  | zero =>
    rw [zero_smul, zero_smul]
    exact ⟨cocycle1Zero G A α, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨d,h,k⟩ := ih
    rw [succ_nsmul, succ_nsmul, ← h, ← k]
    exact ⟨cocycle1Add G A α d c, rfl, rfl⟩

lemma coh (hf : Finite (PTorsion p A)) (hd : ∀ a : A.carrier, ∃ b : A.carrier, p • b = a) :
    Finite (PTorsion p (H1 G A α)) := by
  have := fin.mp G.finite
  have rep (x : PTorsion p (H1 G A α)) :
      ∃ (c : Cocycle1 G A α) (b : A.carrier), cls α c = x.val ∧
        ∀ g, p • (c.toFun g - delta α b g) = 0 := by
    obtain ⟨c,hc⟩ := Quot.exists_rep x.val
    change cls α c = x.val at hc
    obtain ⟨d,h,k⟩ := clsMul α p c
    have hz : cls α d = cls α (cocycle1Zero G A α) := by
      rw [h,hc]
      exact x.property
    obtain ⟨a,ha⟩ := (clsEq α _ _).mp hz
    obtain ⟨b,rfl⟩ := hd a
    change d.toFun - 0 = _ at ha
    rw [sub_zero, k, map_nsmul] at ha
    refine ⟨c,b,hc,fun g => ?_⟩
    rw [smul_sub, sub_eq_zero]
    exact congrFun ha g
  choose c b hc hb using rep
  let code (x : PTorsion p (H1 G A α)) (g : G.carrier) : PTorsion p A :=
    ⟨_, hb x g⟩
  apply Finite.of_injective code
  intro x y he
  apply Subtype.ext
  rw [← hc, ← hc, clsEq]
  refine ⟨b x - b y, ?_⟩
  rw [map_sub]
  have h : (c x).toFun - delta α (b x) = (c y).toFun - delta α (b y) :=
    funext fun g => congrArg (fun z : PTorsion p A => z.val) (congrFun he g)
  rw [sub_eq_iff_eq_add.mp h]
  abel

end Coh

lemma dualTor (hp : p.Prime) (D : LambdaMod) (h : HasMuZero p D) :
    Finite (PTorsion p (pontryaginDual p D).toAbGrp) := by
  let A := pruferGrp p
  let B := (pontryaginDual p D).toAbGrp
  have : Finite (ModPQuot p D.toAbGrp) := fin.mp h
  have := pfin hp
  let f (x : PTorsion p B) : D.carrier →+ A.carrier := hom x.val
  have kill (x : PTorsion p B) (a : D.carrier) : p • f x a = 0 := by
    exact (dualmul D p x.val a).symm.trans
      (congrArg (fun t : AbHom D.toAbGrp A => t.toFun a) x.property)
  let code (x : PTorsion p B) : ModPQuot p D.toAbGrp → PTorsion p A :=
    Quot.lift (fun a => ⟨f x a, kill x a⟩) (by
      rintro a b ⟨z,hz⟩
      change a - b = p • z at hz
      apply Subtype.ext
      change f x a = f x b
      rw [← sub_eq_zero, ← map_sub, hz, map_nsmul, kill])
  apply Finite.of_injective code
  intro x y he
  apply Subtype.ext
  have eq : (x.val : AbHom D.toAbGrp A).toFun = (y.val : AbHom D.toAbGrp A).toFun :=
    funext fun a => congrArg (fun t : PTorsion p A => t.val)
      (congrFun he (Quot.mk (ModPRel p D.toAbGrp) a))
  generalize x.val = u, y.val = v at *
  cases u
  cases v
  cases eq
  rfl

def torMap {U V : AbGrp} (f : AbHom U V) (x : PTorsion p U) : PTorsion p V :=
  ⟨hom f x.val, by
    change p • hom f x.val = 0
    rw [← map_nsmul, show p • x.val = 0 from x.property, map_zero]⟩

lemma selmer (hp : p.Prime) (S : GreenbergVatsalSetup p) (h : HasMuZero p S.X_F) :
    Finite (PTorsion p S.selmerQ.toAbGrp) := by
  have := fin.mp S.unitPart_ptorsion_finite
  have := dualTor hp S.X_F h
  have := coh S.C_act (pfin hp) (pdiv p)
  let k := torMap (p := p) S.kummerClass
  have : Finite (PTorsion p S.selmerF) := by
    let r (t : Set.range k) := Classical.choose t.property
    have hr (t : Set.range k) : k (r t) = t.val := Classical.choose_spec t.property
    let base (x : PTorsion p S.selmerF) := r ⟨k x,x,rfl⟩
    have lift (x : PTorsion p S.selmerF) :
        ∃ u : PTorsion p S.unitPart, hom S.kummerUnit u.val = x.val - (base x).val := by
      have hz : hom S.kummerClass (x.val - (base x).val) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg (fun t : PTorsion p (pontryaginDual p S.X_F).toAbGrp => t.val)
          (hr ⟨k x,x,rfl⟩).symm
      obtain ⟨u,hu⟩ := S.kummer_exact _ hz
      change hom S.kummerUnit u = _ at hu
      refine ⟨⟨u, S.kummerUnit_inj _ ?_⟩, hu⟩
      change hom S.kummerUnit (p • u) = 0
      rw [map_nsmul, hu, smul_sub, show p • x.val = 0 from x.property,
        show p • (base x).val = 0 from (base x).property, sub_zero]
    choose u hu using lift
    apply Finite.of_injective (fun x => (k x, u x))
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hb : base x = base y := congrArg r (Subtype.ext h₁)
    have hx := hu x
    rw [h₂,hu,hb] at hx
    exact Subtype.ext (sub_left_inj.mp hx.symm)
  apply Finite.of_injective (fun x : PTorsion p S.selmerQ.toAbGrp =>
    (torMap S.res x, torMap S.infMap x))
  intro x y he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.ker_res_inj
  · change hom S.res (x.val - y.val) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun t : PTorsion p S.selmerF => t.val) h₁
  · change hom S.infMap (x.val - y.val) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun t : PTorsion p (H1 S.Delta (pruferGrp p) S.C_act) => t.val) h₂

lemma nontriv (hp : 2 ≤ p) : ¬ HasMuZero p (lambdaModP p hp) := by
  let A := (lambdaModP p hp).toAbGrp
  have kill (x : A.carrier) : p • x = 0 := by
    have coeff (n i : ℕ) : ((nsmul A n x) i).val = (n * (x i).val) % p := by
      induction n with
      | zero =>
        change 0 = _
        simp
      | succ n ih =>
        change (((nsmul A n x) i).val + (x i).val) % p = _
        rw [ih, Nat.mod_add_mod, Nat.succ_mul]
    funext i
    apply Fin.ext
    change ((nsmul A p x) i).val = 0
    rw [coeff, Nat.mul_mod_right]
  let lift : ModPQuot p A → A.carrier := Quot.lift id (by
    rintro x y ⟨z,hz⟩
    change x - y = p • z at hz
    exact sub_eq_zero.mp (hz.trans (kill z)))
  let seq (i : ℕ) : A.carrier := fun j =>
    if i = j then ⟨1,by omega⟩ else ⟨0,by omega⟩
  intro h
  have : Finite (Quot (ModPRel p A)) := fin.mp h
  suffices hf : Finite ℕ from not_finite ℕ
  apply Finite.of_injective (fun i => Quot.mk (ModPRel p A) (seq i))
  intro i j he
  have e : seq i = seq j := congrArg lift he
  by_contra hn
  have bad := congrArg Fin.val (congrFun e i)
  simp [seq, Ne.symm hn] at bad

end OMA.Aux_mo_421634

open OMA.Aux_mo_421634 in
theorem OMA.solution : type_of% @OMA.S_mo_421634.main := by
  intro p hp
  have prime : p.Prime := Nat.prime_def.mpr hp
  exact ⟨fun S h => dual prime _ (fin.mpr (selmer prime S h)), dual prime,
    fun _ α => fin.mpr (coh α (pfin prime) (pdiv p)), nontriv hp.1⟩
