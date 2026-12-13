import OMAStatements.S_mo_143226
import Mathlib

-- Problem: mo-143226
-- Upstream: https://mathoverflow.net/questions/143226
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_143226
namespace OMA.Aux_mo_143226

instance (G : AbGrp) : Zero G.carrier := ⟨G.zero⟩
instance (G : AbGrp) : Add G.carrier := ⟨G.add⟩
instance (G : AbGrp) : Neg G.carrier := ⟨G.neg⟩
instance group (G : AbGrp) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero a := (G.add_comm _ _).trans (G.zero_add a)
  neg_add_cancel := G.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma plus (G : AbGrp) (x y : G.carrier) : G.add x y = x + y := rfl
lemma minus (G : AbGrp) (x : G.carrier) : G.neg x = -x := rfl
lemma nilG (G : AbGrp) : G.zero = 0 := rfl

variable {G H : AbGrp} {A B C : CurvedDGA}

lemma mapsZero (f : G.carrier → H.carrier)
    (h : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f G.zero = H.zero := by
  have e := h G.zero G.zero
  rw [G.zero_add] at e
  exact add_left_cancel ((add_zero (f G.zero)).trans e).symm

lemma mapsNeg (f : G.carrier → H.carrier)
    (h : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (x : G.carrier) :
    f (G.neg x) = H.neg (f x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← plus, ← h, G.add_left_neg, mapsZero f h]
  rfl

lemma dneg (A : CurvedDGA) (x : A.A₁.carrier) :
    A.d₁ (A.A₁.neg x) = A.A₀.neg (A.d₁ x) := mapsNeg _ A.d₁_add x

lemma dzero (A : CurvedDGA) : A.d₁ A.A₁.zero = A.A₀.zero := mapsZero _ A.d₁_add

lemma fneg (f : CurvedMor A B) (x : A.A₁.carrier) :
    f.f₁ (A.A₁.neg x) = B.A₁.neg (f.f₁ x) := mapsNeg _ f.f₁_add x

lemma fzero (f : CurvedMor A B) : f.f₁ A.A₁.zero = B.A₁.zero := mapsZero _ f.f₁_add

lemma neg₁₀L (A : CurvedDGA) (x : A.A₀.carrier) (y : A.A₁.carrier) :
    A.mul₁₀ (A.A₁.neg y) x = A.A₁.neg (A.mul₁₀ y x) :=
  mapsNeg (fun z => A.mul₁₀ z x) (fun u v => A.mul₁₀_add_l u v x) y

lemma zero₁₀L (A : CurvedDGA) (x : A.A₀.carrier) :
    A.mul₁₀ A.A₁.zero x = A.A₁.zero :=
  mapsZero (fun z => A.mul₁₀ z x) (fun u v => A.mul₁₀_add_l u v x)

lemma neg₀₁R (A : CurvedDGA) (x : A.A₀.carrier) (y : A.A₁.carrier) :
    A.mul₀₁ x (A.A₁.neg y) = A.A₁.neg (A.mul₀₁ x y) :=
  mapsNeg (fun z => A.mul₀₁ x z) (fun u v => A.mul₀₁_add_r x u v) y

lemma zero₀₁R (A : CurvedDGA) (x : A.A₀.carrier) :
    A.mul₀₁ x A.A₁.zero = A.A₁.zero :=
  mapsZero (fun z => A.mul₀₁ x z) (fun u v => A.mul₀₁_add_r x u v)

lemma neg₁₁L (A : CurvedDGA) (x : A.A₁.carrier) (y : A.A₁.carrier) :
    A.mul₁₁ (A.A₁.neg y) x = A.A₀.neg (A.mul₁₁ y x) :=
  mapsNeg (fun z => A.mul₁₁ z x) (fun u v => A.mul₁₁_add_l u v x) y

lemma zero₁₁L (A : CurvedDGA) (x : A.A₁.carrier) :
    A.mul₁₁ A.A₁.zero x = A.A₀.zero :=
  mapsZero (fun z => A.mul₁₁ z x) (fun u v => A.mul₁₁_add_l u v x)

lemma neg₁₁R (A : CurvedDGA) (x : A.A₁.carrier) (y : A.A₁.carrier) :
    A.mul₁₁ x (A.A₁.neg y) = A.A₀.neg (A.mul₁₁ x y) :=
  mapsNeg (fun z => A.mul₁₁ x z) (fun u v => A.mul₁₁_add_r x u v) y

lemma zero₁₁R (A : CurvedDGA) (x : A.A₁.carrier) :
    A.mul₁₁ x A.A₁.zero = A.A₀.zero :=
  mapsZero (fun z => A.mul₁₁ x z) (fun u v => A.mul₁₁_add_r x u v)


lemma same {f g : CurvedMor A B} (h : ∀ a, f.f₀ a = g.f₀ a)
    (k : ∀ a, f.f₁ a = g.f₁ a) (e : f.c = g.c) : f = g := by
  cases f
  cases g
  cases funext h
  cases funext k
  cases e
  rfl

def unitMor (A : CurvedDGA) : CurvedMor A A where
  f₀ := id
  f₁ := id
  c := A.A₁.zero
  f₀_add _ _ := rfl
  f₁_add _ _ := rfl
  map_mul₀₀ _ _ := rfl
  map_mul₀₁ _ _ := rfl
  map_mul₁₀ _ _ := rfl
  map_mul₁₁ _ _ := rfl
  compat_d₀ a := by simp only [id, AbGrp.sub, zero₁₀L, zero₀₁R]; simp only [plus, minus, nilG]; abel
  compat_d₁ a := by simp only [id, zero₁₁L, zero₁₁R]; simp only [plus, nilG]; abel
  compat_m₀ := by simp only [id, dzero, zero₁₁L]; simp only [plus, nilG]; abel

def compose (g : CurvedMor B C) (f : CurvedMor A B) : CurvedMor A C where
  f₀ a := g.f₀ (f.f₀ a)
  f₁ a := g.f₁ (f.f₁ a)
  c := C.A₁.add g.c (g.f₁ f.c)
  f₀_add a b := by rw [f.f₀_add, g.f₀_add]
  f₁_add a b := by rw [f.f₁_add, g.f₁_add]
  map_mul₀₀ a b := by rw [f.map_mul₀₀, g.map_mul₀₀]
  map_mul₀₁ a b := by rw [f.map_mul₀₁, g.map_mul₀₁]
  map_mul₁₀ a b := by rw [f.map_mul₁₀, g.map_mul₁₀]
  map_mul₁₁ a b := by rw [f.map_mul₁₁, g.map_mul₁₁]
  compat_d₀ a := by
    simp only [f.compat_d₀, AbGrp.sub, g.f₁_add, fneg, g.compat_d₀, g.map_mul₁₀,
      g.map_mul₀₁, C.mul₁₀_add_l, C.mul₀₁_add_r]
    simp only [plus, minus]
    abel
  compat_d₁ a := by
    simp only [f.compat_d₁, g.f₀_add, g.compat_d₁, g.map_mul₁₁, C.mul₁₁_add_l, C.mul₁₁_add_r]
    simp only [plus]
    abel
  compat_m₀ := by
    simp only [f.compat_m₀, g.f₀_add, g.compat_m₀, g.compat_d₁, g.map_mul₁₁,
      C.d₁_add, C.mul₁₁_add_l, C.mul₁₁_add_r]
    simp only [plus]
    abel

def twist (A : CurvedDGA) (c : A.A₁.carrier) : CurvedDGA := by
  refine { A with
    m₀ := A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)
    d₀ := fun a => A.A₁.add (A.d₀ a) (A.A₁.sub (A.mul₁₀ c a) (A.mul₀₁ a c))
    d₁ := fun x => A.A₀.add (A.d₁ x) (A.A₀.add (A.mul₁₁ c x) (A.mul₁₁ x c))
    d₀_add := ?_
    d₁_add := ?_
    bianchi := ?_
    sq₀ := ?_
    sq₁ := ?_
    leib₀₀ := ?_
    leib₀₁ := ?_
    leib₁₀ := ?_
    leib₁₁ := ?_ }
  all_goals
    intros
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, A.bianchi, A.sq₀, A.sq₁,
      A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁, dneg, neg₁₀L, neg₀₁R, neg₁₁L, neg₁₁R,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀, A.assoc₁₁₁]
    simp only [plus, minus, nilG]
    abel

abbrev Iso (f : CurvedMor A B) :=
  IsCurvedIso f (unitMor A) (unitMor B) compose compose

lemma inverse (f : CurvedMor A B)
    (u : B.A₀.carrier → A.A₀.carrier) (v : B.A₁.carrier → A.A₁.carrier)
    (lu : ∀ a, u (f.f₀ a) = a) (ru : ∀ b, f.f₀ (u b) = b)
    (lv : ∀ a, v (f.f₁ a) = a) (rv : ∀ b, f.f₁ (v b) = b) : Iso f := by
  have i := Function.LeftInverse.injective (show Function.LeftInverse u f.f₀ from lu)
  have j := Function.LeftInverse.injective (show Function.LeftInverse v f.f₁ from lv)
  let g : CurvedMor B A := {
    f₀ := u
    f₁ := v
    c := v (B.A₁.neg f.c)
    f₀_add := by intros; apply i; rw [ru, f.f₀_add, ru, ru]
    f₁_add := by intros; apply j; rw [rv, f.f₁_add, rv, rv]
    map_mul₀₀ := by intros; apply i; rw [ru, f.map_mul₀₀, ru, ru]
    map_mul₀₁ := by intros; apply j; rw [rv, f.map_mul₀₁, ru, rv]
    map_mul₁₀ := by intros; apply j; rw [rv, f.map_mul₁₀, rv, ru]
    map_mul₁₁ := by intros; apply i; rw [ru, f.map_mul₁₁, rv, rv]
    compat_d₀ := by
      intro a
      apply j
      simp only [AbGrp.sub, f.f₁_add, fneg, f.compat_d₀, f.map_mul₁₀, f.map_mul₀₁,
        ru, rv, neg₁₀L, neg₀₁R]
      simp only [plus, minus]
      abel
    compat_d₁ := by
      intro a
      apply i
      simp only [f.f₀_add, f.compat_d₁, f.map_mul₁₁, ru, rv, neg₁₁L, neg₁₁R]
      simp only [plus, minus]
      abel
    compat_m₀ := by
      apply i
      simp only [f.f₀_add, f.compat_m₀, f.compat_d₁, f.map_mul₁₁, ru, rv, dneg, neg₁₁L, neg₁₁R]
      simp only [plus, minus]
      abel }
  refine ⟨g, same lu lv ?_, same ru rv ?_⟩
  · apply j
    change f.f₁ (A.A₁.add (v (B.A₁.neg f.c)) (v f.c)) = f.f₁ A.A₁.zero
    rw [f.f₁_add, rv, rv, fzero, B.A₁.add_left_neg]
  · change B.A₁.add f.c (f.f₁ (v (B.A₁.neg f.c))) = B.A₁.zero
    rw [rv, B.A₁.add_comm, B.A₁.add_left_neg]

def gauge (A : CurvedDGA) (c : A.A₁.carrier) : CurvedMor (twist A c) A where
  f₀ := id
  f₁ := id
  c := c
  f₀_add _ _ := rfl
  f₁_add _ _ := rfl
  map_mul₀₀ _ _ := rfl
  map_mul₀₁ _ _ := rfl
  map_mul₁₀ _ _ := rfl
  map_mul₁₁ _ _ := rfl
  compat_d₀ _ := rfl
  compat_d₁ _ := rfl
  compat_m₀ := rfl

lemma gaugeIso (A : CurvedDGA) (c : A.A₁.carrier) : Iso (gauge A c) :=
  inverse _ id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma components (f : CurvedMor A B) (g : CurvedMor B A)
    (e : compose g f = unitMor A) :
    (∀ a, g.f₀ (f.f₀ a) = a) ∧ (∀ x, g.f₁ (f.f₁ x) = x) :=
  ⟨fun a => congrArg (fun h => h.f₀ a) e, fun x => congrArg (fun h => h.f₁ x) e⟩

def center (f : CurvedMor A B) (g : CurvedMor B A)
    (e : compose f g = unitMor B) (x : CurvedHH0 A) : CurvedHH0 B := by
  let a := x.val
  have ha : A.d₀ a = A.A₁.zero := x.property.1
  have he : ∀ b, A.mul₀₀ a b = A.mul₀₀ b a := x.property.2.1
  have ho : ∀ y, A.mul₀₁ a y = A.mul₁₀ y a := x.property.2.2
  have r := (components g f e).1
  have s := (components g f e).2
  have odd (y : B.A₁.carrier) : B.mul₀₁ (f.f₀ a) y = B.mul₁₀ y (f.f₀ a) := by
    rw [← s y, ← f.map_mul₀₁, ← f.map_mul₁₀, ho]
  refine ⟨f.f₀ a, ?_, ?_, odd⟩
  · have h := f.compat_d₀ a
    rw [ha, fzero, odd, AbGrp.sub] at h
    simpa only [plus, minus, nilG, add_neg_cancel, add_zero] using h.symm
  · intro b
    rw [← r b, ← f.map_mul₀₀, ← f.map_mul₀₀, he]

def integers : AbGrp where
  carrier := ℤ
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := neg_add_cancel

def sample : CurvedDGA where
  A₀ := integers
  A₁ := integers
  m₀ := (0 : ℤ)
  d₀ _ := (0 : ℤ)
  d₁ := id
  mul₀₀ _ _ := (0 : ℤ)
  mul₀₁ _ _ := (0 : ℤ)
  mul₁₀ _ _ := (0 : ℤ)
  mul₁₁ _ _ := (0 : ℤ)
  d₀_add := by intros; rfl
  d₁_add := by intros; rfl
  mul₀₀_add_l := by intros; rfl
  mul₀₀_add_r := by intros; rfl
  mul₀₁_add_l := by intros; rfl
  mul₀₁_add_r := by intros; rfl
  mul₁₀_add_l := by intros; rfl
  mul₁₀_add_r := by intros; rfl
  mul₁₁_add_l := by intros; rfl
  mul₁₁_add_r := by intros; rfl
  assoc₀₀₀ := by intros; rfl
  assoc₀₀₁ := by intros; rfl
  assoc₀₁₀ := by intros; rfl
  assoc₀₁₁ := by intros; rfl
  assoc₁₀₀ := by intros; rfl
  assoc₁₀₁ := by intros; rfl
  assoc₁₁₀ := by intros; rfl
  assoc₁₁₁ := by intros; rfl
  bianchi := rfl
  sq₀ := by intros; rfl
  sq₁ := by intros; rfl
  leib₀₀ := by intros; rfl
  leib₀₁ := by intros; rfl
  leib₁₀ := by intros; rfl
  leib₁₁ := by intros; rfl

end OMA.Aux_mo_143226

open OMA.Aux_mo_143226

theorem OMA.solution : type_of% @OMA.S_mo_143226.main := by
  refine ⟨unitMor, @compose, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B f
    constructor
    · exact same (fun _ => rfl) (fun _ => rfl) (B.A₁.zero_add f.c)
    · refine same (fun _ => rfl) (fun _ => rfl) ?_
      change B.A₁.add f.c (f.f₁ A.A₁.zero) = f.c
      rw [fzero, B.A₁.add_comm, B.A₁.zero_add]
  · intro A B C D h g f
    refine same (fun _ => rfl) (fun _ => rfl) ?_
    change D.A₁.add (D.A₁.add h.c (h.f₁ g.c)) (h.f₁ (g.f₁ f.c)) =
      D.A₁.add h.c (h.f₁ (C.A₁.add g.c (g.f₁ f.c)))
    rw [h.f₁_add, D.A₁.add_assoc]
  · intro A B f
    constructor
    · rintro ⟨g, l, r⟩
      exact ⟨⟨g.f₀, (components f g l).1, (components g f r).1⟩,
        ⟨g.f₁, (components f g l).2, (components g f r).2⟩⟩
    · rintro ⟨⟨u, lu, ru⟩, ⟨v, lv, rv⟩⟩
      exact inverse f u v lu ru lv rv
  · intro A c
    exact ⟨twist A c, gauge A c, gaugeIso A c, rfl, rfl⟩
  · rintro A B f ⟨g, l, r⟩
    refine ⟨center f g r, center g f l, ?_, ?_⟩
    · intro x
      exact Subtype.ext ((components f g l).1 x.val)
    · intro y
      exact Subtype.ext ((components g f r).1 y.val)
  · obtain ⟨g, l, r⟩ := gaugeIso sample (1 : ℤ)
    exact ⟨sample, twist sample (1 : ℤ), g, ⟨gauge sample (1 : ℤ), r, l⟩,
      rfl, show (1 : ℤ) ≠ 0 from one_ne_zero⟩
