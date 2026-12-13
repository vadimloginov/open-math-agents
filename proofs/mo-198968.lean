import OMAStatements.S_mo_198968
import Mathlib

-- Problem: mo-198968
-- Upstream: https://mathoverflow.net/questions/198968
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_198968
namespace OMA.Aux_mo_198968

abbrev V := ℤ × ℤ × ℤ
def cross (x y : V) : V :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

def alg : LieAlg ℤ where
  carrier := V
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  bracket := cross
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ
  bracket_add_L := by intros; ext <;> simp [cross] <;> ring
  bracket_add_R := by intros; ext <;> simp [cross] <;> ring
  bracket_smul_L := by intros; ext <;> simp [cross] <;> ring
  bracket_smul_R := by intros; ext <;> simp [cross] <;> ring
  bracket_self := by intros; ext <;> simp [cross] <;> ring
  jacobi := by intros; ext <;> simp [cross] <;> ring

def adj : LieMod alg where
  carrier := V
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  act := cross
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ
  act_add_L := alg.bracket_add_L
  act_add_R := alg.bracket_add_R
  act_smul_L := alg.bracket_smul_L
  act_smul_R := alg.bracket_smul_R
  act_bracket := by
    change ∀ x y m : V, cross (cross x y) m = cross x (cross y m) + -cross y (cross x m)
    intros; ext <;> simp [cross] <;> ring

def a : V := (1,0,0)
def b : V := (0,1,0)
def c : V := (0,0,1)

lemma inner (d : V → V) (hd : IsCE1 adj d) : IsCE1Coboundary adj d := by
  obtain ⟨hp, hs, h⟩ := hd
  change ∀ x y : V, d (x+y) = d x + d y at hp
  change ∀ (r : ℤ) (x : V), d (r • x) = r • d x at hs
  change ∀ x y : V, d (cross x y) = cross x (d y) + -cross y (d x) at h
  have ha := h b c
  have hb := h c a
  have hc := h a b
  rw [show cross b c = a by decide] at ha
  rw [show cross c a = b by decide] at hb
  rw [show cross a b = c by decide] at hc
  let m : V := (-(d b).2.2, (d a).2.2, -(d a).2.1)
  have he : d a = cross a m ∧ d b = cross b m ∧ d c = cross c m := by
    simp [m, a,b,c,cross, Prod.ext_iff] at ha hb hc ⊢
    grind
  refine ⟨m, ?_⟩
  change ∀ x : V, d x = cross x m
  intro x
  have hx : x = x.1 • a + x.2.1 • b + x.2.2 • c := by ext <;> simp [a,b,c]
  have hl : ∀ x y, cross (x+y) m = cross x m + cross y m := fun x y => alg.bracket_add_L x y m
  have hr : ∀ (r : ℤ) x, cross (r • x) m = r • cross x m := fun r x => alg.bracket_smul_L r x m
  rw [hx, hp, hp, hs, hs, hs, he.1, he.2.1, he.2.2, hl, hl, hr, hr, hr]

variable {R : Type} [CommRing R]

abbrev group (L : LieAlg R) : AddCommGroup L.carrier  :=
  let _ : Zero L.carrier := ⟨L.zero⟩
  let _ : Add L.carrier := ⟨L.add⟩
  let _ : Neg L.carrier := ⟨L.neg⟩
  { nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := L.add_assoc
    add_comm := L.add_comm
    zero_add := L.zero_add
    add_zero := L.add_zero
    neg_add_cancel x := (L.add_comm _ _).trans (L.add_neg_cancel x) }

abbrev moduleGroup {L : LieAlg R} (M : LieMod L) : AddCommGroup M.carrier  :=
  let _ : Zero M.carrier := ⟨M.zero⟩
  let _ : Add M.carrier := ⟨M.add⟩
  let _ : Neg M.carrier := ⟨M.neg⟩
  { nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := M.add_assoc
    add_comm := M.add_comm
    zero_add := M.zero_add
    add_zero := M.add_zero
    neg_add_cancel x := (M.add_comm _ _).trans (M.add_neg_cancel x) }

lemma agree {L : LieAlg R} {S : L.carrier → Prop} (gen : LieGen L S)
    {T : Type} [AddCommGroup T] (f g : L.carrier → T)
    (hf : ∀ x y, f (L.add x y) = f x + f y)
    (hg : ∀ x y, g (L.add x y) = g x + g y)
    (hs : ∀ r x, f x = g x → f (L.smul r x) = g (L.smul r x))
    (hb : ∀ x y, f x = g x → f y = g y → f (L.bracket x y) = g (L.bracket x y))
    (he : ∀ x, S x → f x = g x) : ∀ x, f x = g x := by
  let _ := group L
  let F : L.carrier →+ T := AddMonoidHom.mk' f hf
  let G : L.carrier →+ T := AddMonoidHom.mk' g hg
  let A : LieSubalg L := {
    mem := fun x => F x = G x
    zero_mem := (map_zero F).trans (map_zero G).symm
    add_mem := fun {x y} hx hy => (map_add F x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add G x y).symm)
    neg_mem := fun {x} hx => (map_neg F x).trans ((congrArg Neg.neg hx).trans (map_neg G x).symm)
    smul_mem := fun r {x} => hs r x
    bracket_mem := fun {x y} => hb x y }
  exact gen A he

def ab (T : Type) [AddCommGroup T] : LieAlg ℤ where
  carrier := T
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  bracket := fun _ _ => 0
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ
  bracket_add_L := by simp
  bracket_add_R := by simp
  bracket_smul_L := by simp
  bracket_smul_R := by simp
  bracket_self := by simp
  jacobi := by simp

abbrev Seq := ℕ → ℤ
def filt : SeparatedFilt (ab Seq) where
  inBall k x := ∀ i : ℕ, i < k → (x : Seq) i = 0
  zero_inBall _ _ _ := rfl
  neg_inBall := by
    intro k x h i hi
    change -(x : Seq) i = 0
    rw [h i hi, neg_zero]
  add_inBall := by
    intro k x y h g i hi
    change (x : Seq) i + (y : Seq) i = 0
    rw [h i hi, g i hi, add_zero]
  mono := fun h g i hi => g i (hi.trans_le h)
  separated := fun x h => funext fun i => h (i+1) i (Nat.lt_succ_self i)

def fin : LieSubalg (ab Seq) where
  mem x := ∃ k : ℕ, ∀ i ≥ k, (x : Seq) i = 0
  zero_mem := ⟨0, fun _ _ => rfl⟩
  add_mem := by
    rintro x y ⟨j,h⟩ ⟨k,g⟩
    refine ⟨max j k, fun i hi => ?_⟩
    change (x : Seq) i + (y : Seq) i = 0
    rw [h i (le_of_max_le_left hi), g i (le_of_max_le_right hi), add_zero]
  neg_mem := by
    rintro x ⟨k,h⟩
    exact ⟨k, fun i hi => (congrArg Neg.neg (h i hi)).trans neg_zero⟩
  smul_mem := by
    rintro r x ⟨k,h⟩
    exact ⟨k, fun i hi => (congrArg (r • ·) (h i hi)).trans (smul_zero r)⟩
  bracket_mem := fun _ _ => ⟨0, fun _ _ => rfl⟩

def disc : SeparatedFilt (ab ℤ) where
  inBall _ x := x = (ab ℤ).zero
  zero_inBall _ := rfl
  neg_inBall := by intro k x h; rw [h]; rfl
  add_inBall := by intro k x y h g; rw [h,g]; rfl
  mono := fun _ g => g
  separated := fun _ h => h 0

end OMA.Aux_mo_198968
open OMA.Aux_mo_198968

theorem OMA.solution : type_of% @OMA.S_mo_198968.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ L K S gen f g hf hg he
    let _ := group K
    apply agree gen f g hf.1 hg.1 _ _ he
    · intro r x h
      rw [hf.2.1,hg.2.1,h]
    · intro x y h j
      rw [hf.2.2,hg.2.2,h,j]
  · intro R _ L M S gen
    let _ := moduleGroup M
    constructor
    · intro m he
      have az (x) : M.act x M.zero = M.zero :=
        map_zero (AddMonoidHom.mk' (M.act x) (M.act_add_R x))
      have sz (r) : M.smul r M.zero = M.zero :=
        map_zero (AddMonoidHom.mk' (M.smul r) (M.smul_add r))
      refine agree gen (fun x => M.act x m) (fun _ => M.zero)
        (fun x y => M.act_add_L x y m) (fun _ _ => (M.zero_add _).symm) ?_ ?_ he
      · intro r x h
        rw [M.act_smul_L,h,sz]
      · intro x y h j
        rw [M.act_bracket,h,j,az,az,M.zero_add]
        exact neg_zero
    · intro f g hf hg he
      refine agree gen f g hf.1 hg.1 ?_ ?_ he
      · intro r x h
        rw [hf.2.1,hg.2.1,h]
      · intro x y h j
        rw [hf.2.2,hg.2.2,h,j]
  · rintro R _ L M d ⟨m,h⟩
    exact (funext h).symm ▸ (show IsCE1 M (fun x => M.act x m) from
      ⟨fun x y => M.act_add_L x y m, fun r x => M.act_smul_L r x m,
       fun x y => M.act_bracket x y m⟩)
  · refine ⟨alg, adj, a,b,c,id,id,?_,?_,?_,?_,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,inner⟩
    · change a ≠ (0 : V)
      decide
    · change cross a b = c
      decide
    · change cross b c = a
      decide
    · change cross c a = b
      decide
  · intro R _ L K F G S dense f g hf hg cf cg he x
    let _ := group L
    let _ := group K
    let P : L.carrier →+ K.carrier := AddMonoidHom.mk' f hf
    let Q : L.carrier →+ K.carrier := AddMonoidHom.mk' g hg
    change P x = Q x
    apply sub_eq_zero.mp
    apply G.separated
    intro k
    obtain ⟨i,hi⟩ := cf k
    obtain ⟨j,hj⟩ := cg k
    obtain ⟨y,hy,h⟩ := dense x (max i j)
    have eq : P y = Q y := he y hy
    have e : P x - Q x = P (x + -y) + -Q (x + -y) := by
      rw [map_add,map_add,map_neg,map_neg,eq]
      abel
    rw [e]
    exact G.add_inBall k (hi _ (F.mono (le_max_left _ _) h))
      (G.neg_inBall k (hj _ (F.mono (le_max_right _ _) h)))
  · let e : ℕ → (ℕ → ℤ) := fun n i => if i = n then 1 else 0
    refine ⟨ab (ℕ → ℤ), ab ℤ, filt, disc, fin, e, (1 : ℤ), ?_, ?_, ?_, ?_, ?_⟩
    · intro x k
      let y : ℕ → ℤ := fun i => if i < k then (x : ℕ → ℤ) i else 0
      refine ⟨y, ⟨k, fun i h => if_neg (not_lt.mpr h)⟩, ?_⟩
      intro i hi
      change (x : ℕ → ℤ) i + -y i = 0
      simp [y,hi]
    · refine ⟨(fun _ : ℕ => (1 : ℤ)), ?_⟩
      rintro ⟨k,h⟩
      exact one_ne_zero (α := ℤ) (h k le_rfl)
    · exact one_ne_zero (α := ℤ)
    · intro n
      exact ⟨n+1, fun i hi => if_neg (show i ≠ n by omega)⟩
    · rintro ⟨ψ,h,g⟩
      obtain ⟨k,hk⟩ := h 0
      have z := hk (e k) (fun i hi => if_neg (ne_of_lt hi))
      rw [g] at z
      exact one_ne_zero (α := ℤ) z
