import OMAStatements.S_mo_381950
import Mathlib

-- Problem: mo-381950
-- Upstream: https://mathoverflow.net/questions/381950
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_381950
namespace OMA.Aux_mo_381950

theorem closed (G : Grp) (S P : G.carrier → Prop)
    (e : P G.one) (g : ∀ a b, S a → S b → P (comm G a b))
    (m : ∀ a b, P a → P b → P (G.mul a b))
    (i : ∀ a, P a → P (G.inv a)) :
    ∀ x, CommSub G S x → P x := by
  intro x hx
  induction hx with
  | one => exact e
  | gen a b ha hb => exact g a b ha hb
  | mul _ _ ha hb => exact m _ _ ha hb
  | inv _ ha => exact i _ ha

theorem rightInv (G : Grp) (a : G.carrier) : G.mul a (G.inv a) = G.one := by
  calc
    _ = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = _ := by
      rw [← G.mul_left_inv (G.inv a), G.mul_assoc, ← G.mul_assoc (G.inv a),
        G.mul_left_inv, G.one_mul, G.mul_left_inv]

theorem trivialStep (G : Grp) (n : Nat)
    (h : ∀ a b, derivedSeries G n a → derivedSeries G n b → G.mul a b = G.mul b a) :
    ∀ x, derivedSeries G (n+1) x → x = G.one := by
  apply closed G (derivedSeries G n) (fun x => x = G.one)
  · rfl
  · intro a b ha hb
    unfold OMA.S_mo_381950.comm
    rw [h a b ha hb, G.mul_assoc b, rightInv, G.mul_one, rightInv]
  · intro a b ha hb
    rw [ha, hb, G.one_mul]
  · intro a ha
    rw [ha]
    simpa only [G.mul_one] using G.mul_left_inv G.one

theorem first (G : Grp) (a b : G.carrier) : derivedSeries G 1 (comm G a b) :=
  CommSub.gen a b (show derivedSeries G 0 a from trivial) (show derivedSeries G 0 b from trivial)

theorem symmFirst (x : S3Grp.carrier) : derivedSeries S3Grp 1 x ↔ x.val % 2 = 0 := by
  constructor
  · exact closed S3Grp (derivedSeries S3Grp 0) (fun y => y.val % 2 = 0)
      rfl (by intro a b _ _; exact (by decide : ∀ u v : Fin 6, (comm S3Grp u v).val % 2 = 0) a b)
      (by change ∀ a b : Fin 6, _; decide) (by change ∀ a : Fin 6, _; decide) x
  · have cases6 : ∀ y : Fin 6, y.val % 2 = 0 →
        y = 0 ∨ y = 2 ∨ y = 4 := by decide
    intro hx
    rcases cases6 x hx with h | h | h <;> rw [h]
    · exact CommSub.one
    · exact first S3Grp (1 : Fin 6) (2 : Fin 6)
    · exact first S3Grp (2 : Fin 6) (1 : Fin 6)

theorem quatFirst (x : Q8Grp.carrier) : derivedSeries Q8Grp 1 x ↔ x.val < 2 := by
  constructor
  · exact closed Q8Grp (derivedSeries Q8Grp 0) (fun y => y.val < 2)
      (by decide) (by intro a b _ _; exact (by decide : ∀ u v : Fin 8, (comm Q8Grp u v).val < 2) a b)
      (by change ∀ a b : Fin 8, _; decide) (by change ∀ a : Fin 8, _; decide) x
  · have cases8 : ∀ y : Fin 8, y.val < 2 →
        y = 0 ∨ y = 1 := by decide
    intro hx
    rcases cases8 x hx with h | h <;> rw [h]
    · exact CommSub.one
    · exact first Q8Grp (2 : Fin 8) (4 : Fin 8)

end OMA.Aux_mo_381950
open OMA.Aux_mo_381950

theorem OMA.solution : type_of% @OMA.S_mo_381950.main := by
  let _ : DecidableEq S3Grp.carrier := inferInstanceAs (DecidableEq (Fin 6))
  let _ : DecidableEq Q8Grp.carrier := inferInstanceAs (DecidableEq (Fin 8))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, symmFirst, ?_, ?_, quatFirst, ?_, ?_⟩, ?_⟩
  · intro d r ρ δ h k
    zify at h k
    linarith
  · intro d r h k
    by_contra! hd
    nlinarith
  · intro d r h k
    by_contra! hd
    nlinarith
  · intro G
    refine ⟨⟨fun h => trivialStep G 0 (fun a b _ _ => h a b), ?_⟩, ?_⟩
    · intro h a b
      have eq := congrArg (fun x => G.mul (G.mul x b) a) (h _ (first G a b))
      dsimp only [OMA.S_mo_381950.comm] at eq
      rwa [G.mul_assoc _ (G.inv b), G.mul_left_inv, G.mul_one,
        G.mul_assoc _ (G.inv a), G.mul_left_inv, G.mul_one, G.one_mul] at eq
    · intro h n
      induction n with
      | zero => intro x; trivial
      | succ n ih =>
        have e : derivedSeries G n = derivedSeries G 0 :=
          funext fun x => propext ⟨fun _ => trivial, fun _ => ih x⟩
        intro x
        rw [OMA.S_mo_381950.derivedSeries, e]
        exact h x
  · exact ⟨(1 : Fin 6), (2 : Fin 6), by decide⟩
  · apply trivialStep S3Grp 1
    simp only [symmFirst]
    change ∀ a b : Fin 6, a.val % 2 = 0 → b.val % 2 = 0 → s3Mul a b = s3Mul b a
    decide
  · exact ⟨(2 : Fin 8), (4 : Fin 8), by decide⟩
  · apply trivialStep Q8Grp 1
    simp only [quatFirst]
    change ∀ a b : Fin 8, a.val < 2 → b.val < 2 → q8Mul a b = q8Mul b a
    decide
  · change ∀ x : Fin 8, _
    decide
  · intro n hn
    have h : ∀ a b : (cyclicGrp n hn).carrier,
        (cyclicGrp n hn).mul a b = (cyclicGrp n hn).mul b a := by
      intro a b
      apply Fin.ext
      exact congrArg (fun t => t % n) (Nat.add_comm a.val b.val)
    exact ⟨h, trivialStep _ 0 (fun a b _ _ => h a b)⟩
