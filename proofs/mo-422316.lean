import OMAStatements.S_mo_422316
import Mathlib

-- Problem: mo-422316
-- Upstream: https://mathoverflow.net/questions/422316
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_422316
namespace OMA.Aux_mo_422316

variable {V U : Type} [AddCommGroup V] [CommGroup U] {B : V → V → U}
  {L : V → Prop} {q : V → U}

lemma symmL (hq : ∀ a b, L a → L b → q (a + b) = q a * q b * B b a)
    {a b} (ha : L a) (hb : L b) : B a b = B b a := by
  have e := hq b a hb ha
  rw [add_comm, hq a b ha hb, mul_comm (q b)] at e
  exact (mul_left_cancel e).symm

omit [AddCommGroup V] in
lemma ker {x : V} (h : inKernelLattice L B x) {l} (hl : L l) : B x l = B l x :=
  mul_inv_eq_one.mp (h l hl)

variable (h : IsBimult B)
include h

lemma zl (x : V) : B 0 x = 1 := by
  simpa using (h.1 0 0 x).symm

lemma zr (x : V) : B x 0 = 1 := by
  simpa using (h.2 x 0 0).symm

lemma nl (x y : V) : B (-x) y = (B x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.1, neg_add_cancel, zl h]

lemma nr (x y : V) : B x (-y) = (B x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.2, neg_add_cancel, zr h]

lemma comm (a b : U) (x y : V) :
    thetaComm B (a,x) (b,y) = (altForm B x y, 0) := by
  simp only [thetaComm, thetaMul, thetaInv, Prod.mk.injEq, altForm,
    h.1, h.2, nl h, nr h, inv_inv]
  constructor
  · apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · abel

lemma desc (x y v : V) :
    cartierDescent B (fun w => B w y) x y v = altForm B x y := by
  simp only [cartierDescent, altForm]
  rw [h.1]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

omit h

lemma std (d : ℕ) : IsBimult (stdB d) := by
  constructor <;> intros <;> simp [stdB, add_mul, mul_add]

lemma vanish (d : ℕ) (x : ℤ × ℤ) :
    (∀ y, altForm (stdB d) x y = 1) ↔ (d : ℤ) ∣ x.1 ∧ (d : ℤ) ∣ x.2 := by
  simp only [altForm, mul_inv_eq_one, stdB, EmbeddingLike.apply_eq_iff_eq,
    Int.cast_mul, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro e
    exact ⟨by simpa using e (0,1), by simpa using (e (1,0)).symm⟩
  · rintro ⟨a,b⟩ y
    simp [a,b]

end OMA.Aux_mo_422316

open OMA.Aux_mo_422316

theorem OMA.solution : type_of% @OMA.S_mo_422316.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ U _ L B q h hq
    refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b v ha hb
      simp only [ahFactor, hq a b ha hb, h.1, h.2]
      ac_rfl
    · intro a b ha hb
      exact mul_inv_eq_one.mpr (symmL hq ha hb)
    · intro l _
      simp [altForm, zl h, zr h]
    · intro x y hx hy l hl
      simp [altForm, h.1, h.2, ker hx hl, ker hy hl]
    · intro x hx l hl
      simp [altForm, nl h, nr h, ker hx hl]
    · intro x
      constructor
      · intro f l hl
        have e := f l 0 hl
        simp only [ahFactor, translateFactor, zero_add, zl h, mul_one] at e
        rw [mul_comm] at e
        exact mul_inv_eq_one.mpr (mul_left_cancel e.symm)
      · intro hx l v hl
        simp only [ahFactor, translateFactor, h.1, ker hx hl]
        ac_rfl
  · intro V _ U _ L B q h hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, comm h, ?_, ?_, ?_, ?_⟩
    · intros
      simp only [thetaMul, h.1, h.2]
      ac_rfl
    · intros
      simp only [thetaMul, h.1, h.2, add_assoc, Prod.mk.injEq, and_true]
      ac_rfl
    · intro g
      simp [thetaMul, zl h, zr h]
    · intro g
      simp [thetaMul, thetaInv, nl h, nr h, ← mul_assoc]
    · intro a b ha hb
      simp [thetaMul, hq a b ha hb, symmL hq ha hb]
    · intro l c x hl hx
      simp [thetaMul, ker hx hl, mul_comm, add_comm]
    · intro x y a b hx hy ha hb
      simp only [altForm, h.1, h.2, ker hx hb, ker hy ha, symmL hq ha hb]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    · intros
      simp [altForm]
    · intros
      simp only [altForm, h.1, h.2, mul_inv_rev]
      ac_rfl
    · intros
      simp only [altForm, h.1, h.2, mul_inv_rev]
      ac_rfl
  · intro V _ U _ L B h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      constructor
      · intro l v hl
        simp [h.1, ker hy hl, mul_comm]
      · intro c x v
        simp only [comm h, and_self, cartierDescent, altForm, h.1]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel
    · intros
      simp only [desc h, comm h]
    · intro x
      simp only [desc h, Prod.forall, comm h, Prod.mk.injEq, and_true]
      exact ⟨fun f _ => f, fun f => f 1⟩
    · intro n
      simp [IsBimult, altForm, h.1, h.2, mul_pow]
  · intro d
    dsimp only
    refine ⟨?_, std d, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨dvd_zero _, dvd_zero _⟩,
        fun _ _ a b => ⟨dvd_add a.1 b.1, dvd_add a.2 b.2⟩,
        fun _ a => ⟨dvd_neg.mpr a.1, dvd_neg.mpr a.2⟩⟩
    · intro a b _ hb
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd b.1 d).mpr hb.1
      simp [stdB, e]
    · intro x l hl
      exact mul_inv_eq_one.mpr (mul_inv_eq_one.mp ((vanish d l).mpr hl x)).symm
    · intro x
      simp only [desc (std d), vanish]
    · intro x
      simp only [comm (std d), vanish]
    · intro χ hχ
      let f : ℤ × ℤ →+ ZMod d :=
        { toFun := fun v => (χ v).toAdd
          map_zero' := by
            have e : χ 0 = 1 := by simpa using (hχ 0 0).symm
            simp [e]
          map_add' := by intros; simp [hχ] }
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (f (0,1))
      obtain ⟨b, hb⟩ := ZMod.intCast_surjective (-f (1,0))
      refine ⟨(a,b), ?_⟩
      intro y
      simp only [desc (std d), comm (std d), and_self]
      apply Multiplicative.toAdd.injective
      change (altForm (stdB d) (a,b) y).toAdd = f y
      have e : f y = y.1 • f (1,0) + y.2 • f (0,1) := by
        rw [← map_zsmul, ← map_zsmul, ← map_add]
        simp [Prod.smul_mk]
      rw [e]
      simp [altForm, stdB, ha, hb, zsmul_eq_mul]
      ring
