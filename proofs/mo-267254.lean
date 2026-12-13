import OMAStatements.S_mo_267254
import Mathlib

-- Problem: mo-267254
-- Upstream: https://mathoverflow.net/questions/267254
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_267254
open OMA.S_mo_267254

variable {n : Nat} {A M : Type} [CommRing A] [CommRing M]
  {gA : GradedRing n A} {gM : GradedRing n M} (f : GradedHom gA gM)

lemma diff {a b : A} (h : f.toFun a = f.toFun b) : f.toFun (a - b) = 0 := by
  apply add_right_cancel (b := f.toFun b)
  rw [← f.map_add, sub_add_cancel, zero_add, h]

lemma ofEq (a : A) (h : Quotient.mk (idealSetoid f) a = Quotient.mk (idealSetoid f) 0) :
    quiverIdeal f a := by
  have t : quiverIdeal f (a - 0) := Quotient.exact h
  rwa [sub_zero] at t

lemma piece (χ : Fin n → Nat) :
    PieceInjective f χ ↔ ∀ a, gA.grade χ a → f.toFun a = 0 → quiverIdeal f a := by
  constructor
  · intro h a ha hz
    exact ofEq f a (h _ _ ⟨a, ha, rfl⟩ ⟨0, gA.zero_mem χ, rfl⟩ (hz.trans f.map_zero.symm))
  · rintro h _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ he
    apply Quotient.sound
    exact h (a - b) (by rw [sub_eq_add_neg]; exact gA.add_mem χ ha (gA.neg_mem χ hb))
      (diff f he)

def full : GradedRing 1 ℤ where
  grade _ _ := True
  zero_mem _ := trivial
  add_mem _ _ _ _ _ := trivial
  neg_mem _ _ _ := trivial
  mul_mem _ _ _ _ _ _ := trivial

def pairGrade : GradedRing 1 (ℤ × ℤ) where
  grade χ x := χ 0 < 2 → x.2 = 0
  zero_mem _ _ := rfl
  add_mem := by
    intro χ a b ha hb h
    change a.2 + b.2 = 0
    rw [ha h, hb h, zero_add]
  neg_mem := by
    intro χ a ha h
    change -a.2 = 0
    rw [ha h, neg_zero]
  mul_mem := by
    intro χ ψ a b ha _ h
    unfold addChar at h
    change a.2 * b.2 = 0
    rw [ha (by omega), zero_mul]

def proj : GradedHom pairGrade full where
  toFun := Prod.fst
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_grade _ _ _ := trivial

lemma vanishes {x : ℤ × ℤ} (h : quiverIdeal proj x) : x.2 = 0 := by
  induction h with
  | zero => rfl
  | gen h =>
    obtain ⟨_, i, j, _, _, hg⟩ := h
    exact hg (by unfold intervalChar; split <;> decide)
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul r _ ih => simp [ih]

def ident : GradedHom full full where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_grade _ _ _ := trivial

end OMA.Aux_mo_267254

open OMA.S_mo_267254 OMA.Aux_mo_267254

theorem OMA.solution : type_of% @OMA.S_mo_267254.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i m j hi hj k
    unfold addChar intervalChar
    split_ifs <;> omega
  · intros
    apply piece
  · intro n A M _ _ gA gM f
    constructor
    · intro h a ha
      exact ofEq f a (h _ _ (ha.trans f.map_zero.symm))
    · intro h q r
      refine Quotient.inductionOn₂ q r ?_
      intro a b hab
      exact Quotient.sound (s := idealSetoid f) (h (a - b) (diff f hab))
  · intro n A M _ _ gA gM f i j hij hj
    have inj : PieceInjective f (intervalChar n i j) :=
      (piece f _).mpr fun _ ha hz => IdealGen.gen ⟨hz, i, j, hij, hj, ha⟩
    refine ⟨inj, ?_⟩
    intro sur y hy
    obtain ⟨a, ha, e⟩ := sur y hy
    exact ⟨Quotient.mk (idealSetoid f) a, ⟨a, ha, rfl⟩, e,
      fun q hq eq => inj q _ hq ⟨a, ha, rfl⟩ (eq.trans e.symm)⟩
  · refine ⟨ℤ × ℤ, ℤ, inferInstance, inferInstance, pairGrade, full, proj,
      ⟨(1, 0), fun _ => rfl, one_ne_zero⟩, (piece proj _).mpr ?_, ?_⟩
    · intro a ha hz
      have e : a = 0 := Prod.ext hz (ha (by decide))
      rw [e]
      exact IdealGen.zero
    · intro h
      have e := vanishes ((piece proj _).mp h (0, 1) (fun hlt => (Nat.lt_irrefl 2 hlt).elim) rfl)
      exact one_ne_zero e
  · refine ⟨ℤ, ℤ, inferInstance, inferInstance, full, full, ident,
      ⟨1, trivial, one_ne_zero⟩, ⟨1, trivial, one_ne_zero⟩, ?_⟩
    intro χ
    apply (piece ident χ).mpr
    intro a _ ha
    change a = 0 at ha
    rw [ha]
    exact IdealGen.zero
