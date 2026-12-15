import OMAStatements.S_mo_371893
import Mathlib

-- Problem: mo-371893
-- Upstream: https://mathoverflow.net/questions/371893
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_371893

namespace OMA.Aux_mo_371893

variable {K : Type} [CommRing K]

lemma norm_mul (p q : K × K × K × K) :
    quatNorm (quatMul p q) = quatNorm p * quatNorm q := by
  simp only [quatNorm, quatMul]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma norm_zero (p : K × K × K × K) (hp : quatNorm p = 0) :
    p = (0, 0, 0, 0) := by
  obtain ⟨a,b,c,d⟩ := p
  simp only [quatNorm] at hp
  have ha := mul_self_nonneg a
  have hb := mul_self_nonneg b
  have hc := mul_self_nonneg c
  have hd := mul_self_nonneg d
  ext <;> dsimp <;> nlinarith

lemma free (q x : K × K × K × K) (h : quatMul q x = x) :
    q = (1, 0, 0, 0) ∨ x = (0, 0, 0, 0) := by
  let p := (q.1 - 1, q.2)
  have he : quatMul p x = (0, 0, 0, 0) := by
    calc
      _ = quatMul q x - x := by
        ext <;> simp [p, quatMul] <;> ring
      _ = _ := by rw [h, sub_self]; rfl
  have hn := norm_mul p x
  rw [he] at hn
  have hz : quatNorm p * quatNorm x = 0 := by simpa [quatNorm] using hn.symm
  rcases mul_eq_zero.mp hz with hp | hx
  · have e := norm_zero p hp
    simp only [p, Prod.mk.injEq, sub_eq_zero] at e
    left
    exact Prod.ext e.1 e.2
  · exact Or.inr (norm_zero x hx)

end OMA.Aux_mo_371893

open OMA.Aux_mo_371893

theorem OMA.solution : type_of% @OMA.S_mo_371893.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ V _ act one mul add fixed hv
    have negAct (g : G) (hg : g * g = 1) (hne : g ≠ 1) (v : V) :
        act g v = -v := by
      apply eq_neg_of_add_eq_zero_left
      apply (fixed g (act g v + v) ?_).resolve_left hne
      rw [add, ← mul, hg, one, add_comm]
    have unique (g k : G) (hg : g * g = 1) (ng : g ≠ 1)
        (hk : k * k = 1) (nk : k ≠ 1) : g = k := by
      obtain ⟨v,hv⟩ := hv
      have e : g * k = 1 := by
        apply (fixed (g * k) v ?_).resolve_right hv
        rw [mul, negAct k hk nk, negAct g hg ng, neg_neg]
      exact mul_right_cancel (e.trans hk.symm)
    refine ⟨negAct, unique, ?_⟩
    intro g hg ng h
    apply unique _ g _ _ hg ng
    · calc
        _ = h * (g * g) * h⁻¹ := by group
        _ = 1 := by simp [hg]
    · intro e
      apply ng
      calc
        g = h⁻¹ * (h * g * h⁻¹) * h := by group
        _ = 1 := by simp [e]
  · intro K _ _ _
    refine ⟨?_, norm_mul, free, ?_⟩
    · intro p q r
      ext <;> simp only [quatMul] <;> ring
    · intro q h ne
      have e : quatMul q (q.1 + 1, q.2) = (q.1 + 1, q.2) := by
        calc
          _ = quatMul q q + q := by ext <;> simp [quatMul] <;> ring
          _ = _ := by rw [h]; ext <;> simp [add_comm]
      have z := (free _ _ e).resolve_left ne
      have zs := congrArg Prod.snd z
      have zf : q.1 + 1 = 0 := congrArg Prod.fst z
      exact Prod.ext (eq_neg_of_add_eq_zero_left zf) zs
  · intro X f i g l r h
    have inj : Function.Injective f := Function.LeftInverse.injective l
    have iffFix (x : X) : h (f x) = f x ↔ g x = x := by
      simp only [h, l, inj.eq_iff]
    have back (y : X) (hy : h y ≠ y) (e : g (i y) = i y) : False := by
      apply hy
      exact (congrArg f e).trans (r y)
    refine ⟨iffFix, ⟨?_, ?_⟩, back⟩
    · intro a y e
      apply a (i y)
      apply inj
      exact e.trans (r y).symm
    · intro a x e
      exact a (f x) ((iffFix x).mpr e)
