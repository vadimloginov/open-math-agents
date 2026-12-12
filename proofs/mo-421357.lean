import OMAStatements.S_mo_421357
import Mathlib

-- Problem: mo-421357
-- Upstream: https://mathoverflow.net/questions/421357
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_421357
namespace OMA.Aux_mo_421357

instance (X : Grp) : Group X.G where
  mul := X.mul
  one := X.one
  inv := X.inv
  mul_assoc := X.mul_assoc
  one_mul := X.one_mul
  mul_one := X.mul_one
  inv_mul_cancel := X.inv_mul_cancel

variable {G : Grp} {A B C M : GGroup G}

lemma op (X : Grp) (x y : X.G) : X.mul x y = x * y := rfl
lemma iv (X : Grp) (x : X.G) : X.inv x = x⁻¹ := rfl
lemma un (X : Grp) : X.one = 1 := rfl
lemma act (N : GGroup G) (g : G.G) (x y : N.M.G) :
    N.act g (x * y) = N.act g x * N.act g y := N.act_op g x y
lemma ai (N : GGroup G) (g : G.G) (x : N.M.G) :
    N.act g x⁻¹ = (N.act g x)⁻¹ := N.act_inv g x
lemma ao (N : GGroup G) (g : G.G) : N.act g 1 = 1 := N.act_id g
lemma am (N : GGroup G) (g h : G.G) (x : N.M.G) :
    N.act (g * h) x = N.act g (N.act h x) := N.act_mul g h x
lemma z (a : Z1 M) (g h : G.G) :
    a.val (g * h) = a.val g * M.act g (a.val h) := a.property g h

lemma rel (a b : Z1 M) :
    Quot.mk (Cohom1 M) a = Quot.mk _ b ↔ Cohom1 M a b := by
  refine ⟨?_, Quot.sound⟩
  have e : Equivalence (Cohom1 M) := by
    constructor
    · intro x
      exact ⟨1, fun g => by simp [op, iv, ao]⟩
    · rintro x y ⟨m,h⟩
      exact ⟨m⁻¹, fun g => by simp [h, op, iv, ai, mul_assoc]⟩
    · rintro x y w ⟨m,h⟩ ⟨n,k⟩
      exact ⟨m*n, fun g => by simp [k,h,op,iv,act,mul_assoc]⟩
  let s : Setoid (Z1 M) := ⟨_, e⟩
  exact fun h => @Quotient.exact _ s a b h

abbrev twist (a : Z1 M) : GGroup G where
  M := M.M
  act g x := a.val g * (M.act g x * (a.val g)⁻¹)
  act_one x := by
    have h := z a 1 1
    have t : a.val 1 = 1 := by
      have u : M.act (1 : G.G) (a.val 1) = a.val 1 := M.act_one _
      rw [one_mul, u] at h
      exact mul_left_cancel ((mul_one _).trans h).symm
    rw [un,t]
    simp only [← un G, M.act_one, inv_one, mul_one, one_mul]
  act_mul g h x := by simp [op,z,am,act,ai,mul_assoc]
  act_op g x y := by simp [op,act,mul_assoc]
  act_id g := by simp [un,ao]
  act_inv g x := by simp [iv,ai,mul_assoc]

def unt (a : Z1 M) (b : Z1 (twist a)) : Z1 M :=
  ⟨fun g => b.val g * a.val g, by
    intro g h
    simp only [op, z b, z a]
    change b.val g * (a.val g * (M.act g (b.val h) * (a.val g)⁻¹)) * _ =
      M.M.mul _ _
    simp [op,act,mul_assoc]⟩

lemma untRel (a : Z1 M) (b c : Z1 (twist a)) :
    Cohom1 M (unt a b) (unt a c) ↔ Cohom1 (twist a) b c := by
  apply exists_congr
  intro m
  apply forall_congr'
  intro g
  change c.val g * a.val g = m⁻¹ * (b.val g * a.val g * M.act g m) ↔
    c.val g = m⁻¹ * (b.val g * (a.val g * (M.act g m * (a.val g)⁻¹)))
  conv_rhs => rw [← mul_left_inj (a.val g)]
  simp [mul_assoc]

noncomputable def te (a : Z1 M) : H1 (twist a) ≃ H1 M := by
  let f : H1 (twist a) → H1 M := Quot.lift (fun b => Quot.mk _ (unt a b))
    (fun b c h => Quot.sound ((untRel a b c).mpr h))
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quot.inductionOn with
    | _ b =>
      induction y using Quot.inductionOn with
      | _ c => exact fun h => Quot.sound ((untRel a b c).mp ((rel _ _).mp h))
  · intro y
    induction y using Quot.inductionOn with
    | _ c =>
      let b : Z1 (twist a) := ⟨fun g => c.val g * (a.val g)⁻¹, by
        intro g h
        change c.val (g*h) * (a.val (g*h))⁻¹ =
          c.val g * (a.val g)⁻¹ * (a.val g *
            (M.act g (c.val h * (a.val h)⁻¹) * (a.val g)⁻¹))
        simp [z, act, ai, mul_assoc]⟩
      refine ⟨Quot.mk _ b, congrArg (Quot.mk (Cohom1 M)) ?_⟩
      show unt a b = c
      exact Subtype.ext (funext fun g => inv_mul_cancel_right (c.val g) (a.val g))

lemma fm (f : GGroupHom A B) (x y : A.M.G) :
    f.toFun (x*y) = f.toFun x * f.toFun y := f.map_mul x y
lemma fi (f : GGroupHom A B) (x : A.M.G) :
    f.toFun x⁻¹ = (f.toFun x)⁻¹ := f.map_inv x
lemma fo (f : GGroupHom A B) : f.toFun 1 = 1 := f.map_one
variable (S : ShortExactGGroup A B C)
lemma ker (x : A.M.G) : S.π.toFun (S.ι.toFun x) = 1 :=
  (S.exact _).mpr ⟨x,rfl⟩

lemma liftZ (b : Z1 B) (h : ∀ g, S.π.toFun (b.val g) = 1) :
    ∃ a : Z1 A, mapZ1 S.ι a = b := by
  choose a ha using fun g => (S.exact _).mp (h g)
  refine ⟨⟨a, ?_⟩, Subtype.ext (funext ha)⟩
  intro g k
  apply S.ι_inj
  simp only [GGroupHom.map_mul, GGroupHom.map_act, ha, b.property]

def shift (b : Z1 B) (m : B.M.G) : Z1 B :=
  ⟨fun g => m⁻¹ * (b.val g * B.act g m), by
    intro g h
    simp [op,z,am,act,ai,mul_assoc]⟩

def D (a : Z1 A) (b : B.M.G) : Prop :=
  ∀ g, S.ι.toFun (a.val g) = b⁻¹ * B.act g b

lemma dex (c : H0 C) : ∃ a : Z1 A, ∃ b, S.π.toFun b = c.val ∧ D S a b := by
  obtain ⟨b,h⟩ := S.π_surj c.val
  obtain ⟨a,ha⟩ := liftZ S (shift (trivZ1 B) b) (by
    intro g
    simp [shift,trivZ1,un,fm,fi,GGroupHom.map_act,h,c.property])
  refine ⟨a,b,h,fun g => ?_⟩
  have t := congrArg (fun x : Z1 B => x.val g) ha
  simpa [mapZ1,shift,trivZ1,un] using t

lemma fiber {a d : Z1 A} {b e : B.M.G} (h : D S a b) (k : D S d e) :
    Quot.mk (Cohom1 A) a = Quot.mk _ d ↔
      ∃ u : H0 B, S.π.toFun e = S.π.toFun u.val * S.π.toFun b := by
  unfold D at h k
  rw [rel]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨⟨e * (b * S.ι.toFun m)⁻¹, ?_⟩, ?_⟩
    · intro g
      have t := congrArg S.ι.toFun (hm g)
      simp only [k, op, iv, fm, fi, h, GGroupHom.map_act] at t
      have v : B.act g e = e * ((S.ι.toFun m)⁻¹ *
          (b⁻¹ * B.act g b * B.act g (S.ι.toFun m))) := by
        rw [← t, mul_inv_cancel_left]
      simp [act,ai,v,mul_assoc]
    · simp [fm,fi,ker]
  · rintro ⟨u,hu⟩
    obtain ⟨m,hm⟩ := (S.exact ((u.val*b)⁻¹*e)).mp (by
      simp [un,fm,fi,hu])
    refine ⟨m, fun g => S.ι_inj _ _ ?_⟩
    simp [op,iv,k,fm,fi,h,GGroupHom.map_act,hm,act,ai,u.property,mul_assoc]

lemma lastExact (y : H1 B) :
    mapH1 S.π y = baseH1 C ↔ ∃ x : H1 A, mapH1 S.ι x = y := by
  constructor
  · induction y using Quot.inductionOn with
    | _ b =>
      intro h
      obtain ⟨m,hm⟩ := (rel (mapZ1 S.π b) (trivZ1 C)).mp h
      obtain ⟨n,hn⟩ := S.π_surj m
      obtain ⟨a,ha⟩ := liftZ S (shift b n) (by
        intro g
        simpa [shift, fm, fi, hn, GGroupHom.map_act, mapZ1, trivZ1, op, iv, un]
          using (hm g).symm)
      refine ⟨Quot.mk _ a, ?_⟩
      change Quot.mk (Cohom1 B) (mapZ1 S.ι a) = _
      rw [ha]
      exact (Quot.sound (r := Cohom1 B) (a := b) (b := shift b n) ⟨n,fun _ => rfl⟩).symm
  · rintro ⟨x,rfl⟩
    induction x using Quot.inductionOn with
    | _ a =>
      have t : mapZ1 S.π (mapZ1 S.ι a) = trivZ1 C :=
        Subtype.ext (funext fun g => ker S (a.val g))
      exact congrArg (Quot.mk (Cohom1 C)) t

lemma middle (d : H0 C → Z1 A) (b : H0 C → B.M.G)
    (hb : ∀ c, S.π.toFun (b c) = c.val) (hd : ∀ c, D S (d c) (b c)) (x : H1 A) :
    mapH1 S.ι x = baseH1 B ↔ ∃ c, Quot.mk (Cohom1 A) (d c) = x := by
  constructor
  · induction x using Quot.inductionOn with
    | _ a =>
      intro h
      obtain ⟨m,hm⟩ := (rel (trivZ1 B) (mapZ1 S.ι a)).mp h.symm
      have t : D S a m := by
        intro g
        simpa [mapZ1, trivZ1, op, iv, un] using hm g
      let c : H0 C := ⟨S.π.toFun m, by
        intro g
        have v := congrArg S.π.toFun (t g)
        rw [ker, fm, fi, GGroupHom.map_act] at v
        exact (inv_mul_eq_one.mp v.symm).symm⟩
      refine ⟨c,(fiber S (hd c) t).mpr ⟨⟨1,ao B⟩,?_⟩⟩
      simp [fo]
      exact (hb c).symm
  · rintro ⟨c,rfl⟩
    symm
    apply (rel (trivZ1 B) (mapZ1 S.ι (d c))).mpr
    exact ⟨b c, fun g => by simpa [mapZ1,trivZ1,op,iv,un] using hd c g⟩

def Factor (c : Z1 C) (f : Z2 A) : Prop :=
  ∃ b : G.G → B.M.G, (∀ g, S.π.toFun (b g) = c.val g) ∧
    ∀ g h, b g * B.act g (b h) = S.ι.toFun (f.val g h) * b (g*h)

lemma slide (cen : IsCentralExt S) (x : A.M.G) (b d : B.M.G) :
    b * (S.ι.toFun x * d) = S.ι.toFun x * (b*d) := by
  rw [← mul_assoc, show b * S.ι.toFun x = S.ι.toFun x * b from (cen x b).symm, mul_assoc]

lemma factorEx (cen : IsCentralExt S) (c : Z1 C) : ∃ f, Factor S c f := by
  choose b hb using fun g => S.π_surj (c.val g)
  have ex (g h : G.G) := (S.exact (b g * B.act g (b h) * (b (g*h))⁻¹)).mp (by
    simp [fm,fi,GGroupHom.map_act,hb,z,un])
  choose f hf using ex
  have t (g h) : b g * B.act g (b h) = S.ι.toFun (f g h) * b (g*h) := by
    rw [hf,inv_mul_cancel_right]
  refine ⟨⟨f, ?_⟩, b,hb,t⟩
  intro g h k
  apply S.ι_inj
  simp only [op,fm]
  apply mul_right_cancel (b := b ((g*h)*k))
  calc
    _ = b g * B.act g (b h * B.act h (b k)) := by
      rw [mul_assoc g, mul_assoc, ← t, t h k, act, ← GGroupHom.map_act, slide S cen]
    _ = _ := by
      rw [act, ← am, ← mul_assoc, t, mul_assoc, t, ← mul_assoc,
        show S.ι.toFun (f g h) * S.ι.toFun (f (g*h) k) =
          S.ι.toFun (f (g*h) k) * S.ι.toFun (f g h) from cen _ _]

lemma factorRel (cen : IsCentralExt S) (c : Z1 C) (f d : Z2 A)
    (r : Cohom2 A f d) : Factor S c f = Factor S c d := by
  obtain ⟨u,hu⟩ := r
  let T (b : G.G → B.M.G) := fun g => S.ι.toFun (u g) * b g
  have sur : Function.Surjective T := by
    intro b
    exact ⟨fun g => (S.ι.toFun (u g))⁻¹ * b g, funext fun _ => mul_inv_cancel_left _ _⟩
  apply propext
  unfold Factor
  conv_rhs => rw [sur.exists]
  apply exists_congr
  intro b
  simp only [T, fm, ker, one_mul]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro g
  apply forall_congr'
  intro h
  simp only [hu, op, iv, fm, fi, act, ← GGroupHom.map_act, mul_assoc]
  rw [slide S cen (A.act g (u h)) (b g), slide S cen (f.val g h) (S.ι.toFun (u (g*h)))⁻¹]
  simp

lemma obstruction (cen : IsCentralExt S) (x : H1 C) :
    ∃ w : H2 A, w = baseH2 A ↔ ∃ y : H1 B, mapH1 S.π y = x := by
  by_cases h : ∃ y : H1 B, mapH1 S.π y = x
  · exact ⟨baseH2 A,iff_of_true rfl h⟩
  induction x using Quot.inductionOn with
  | _ c =>
    obtain ⟨f,hf⟩ := factorEx S cen c
    refine ⟨Quot.mk _ f, ?_, fun t => (h t).elim⟩
    intro t
    let P : H2 A → Prop := Quot.lift (Factor S c) (factorRel S cen c)
    have ht : P (baseH2 A) := (congrArg P t).mp hf
    obtain ⟨b,hb,k⟩ := show Factor S c (trivZ2 A) from ht
    let a : Z1 B := ⟨b, fun g l => by simpa [trivZ2,un,fo,op] using (k g l).symm⟩
    have e : mapZ1 S.π a = c := Subtype.ext (funext hb)
    exact ⟨Quot.mk _ a, congrArg (Quot.mk (Cohom1 C)) e⟩

def pack (X : Type) [Group X] : Grp :=
  ⟨X,(· * ·),1,Inv.inv,mul_assoc,one_mul,mul_one,inv_mul_cancel,mul_inv_cancel⟩

def two : Grp :=
  ⟨Bool, Bool.xor, false, id, by decide, by decide, by decide, by decide, by decide⟩

abbrev perms : GGroup two where
  M := pack (Equiv.Perm (Fin 3))
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_op _ _ _ := rfl
  act_id _ := rfl
  act_inv _ _ := rfl

def swapZ (i j : Fin 3) : Z1 perms :=
  ⟨fun (g : Bool) => if g then Equiv.swap i j else (1 : Equiv.Perm (Fin 3)), by
    intro g h
    change Bool at g h
    cases g <;> cases h <;> simp [perms,pack,two]⟩

end OMA.Aux_mo_421357
open OMA.Aux_mo_421357

theorem OMA.solution : type_of% @OMA.S_mo_421357.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro G M a
    refine ⟨twist a, rfl, fun _ _ => rfl,
      ⟨te a, (te a).symm, (te a).left_inv, (te a).right_inv⟩, ?_⟩
    have e : unt a (trivZ1 (twist a)) = a :=
      Subtype.ext (funext fun g => one_mul (a.val g))
    exact congrArg (Quot.mk (Cohom1 M)) e
  · intro G A B C S
    choose d b hb hd using dex S
    refine ⟨fun c => Quot.mk _ (d c), ?_, ?_, ?_, middle S d b hb hd, lastExact S⟩
    · intro y
      rw [S.exact]
      constructor
      · rintro ⟨a,ha⟩
        refine ⟨⟨a,fun g => S.ι_inj _ _ ?_⟩,ha⟩
        rw [GGroupHom.map_act, ha, y.property]
      · rintro ⟨a,ha⟩
        exact ⟨a.val,ha⟩
    · intro x y
      have q := fiber S (hd x) (hd y)
      rw [hb,hb] at q
      exact q
    · intro c
      have t : D S (trivZ1 A) 1 := fun g => by simp [trivZ1,un,fo,ao]
      have q := fiber S t (hd c)
      rw [hb,fo] at q
      exact eq_comm.trans (q.trans (exists_congr fun u => by rw [mul_one,eq_comm]))
  · intro G A B C S cen
    choose w hw using obstruction S cen
    exact ⟨w,hw⟩
  · refine ⟨two,perms,swapZ 0 1,swapZ 1 2,?_⟩
    intro h
    have t := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) (h true true)
    exact absurd t (by decide)
