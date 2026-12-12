import OMAStatements.S_mo_203860
import Mathlib

-- Problem: mo-203860
-- Upstream: https://mathoverflow.net/questions/203860
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_203860

theorem OMA.solution : type_of% @OMA.S_mo_203860.main := by
  intro R A B X G _ _ _ _ _ br p s a b hp ha hs
  obtain ⟨hd, hadd, hsm, hbr⟩ := hp
  let addMap (D : A → A) (h : ∀ u v, D (u + v) = D u + D v) : A →+ A :=
    AddMonoidHom.mk' D h
  have dz (D : A → A) (h : IsDerivation R D) : D 0 = 0 :=
    map_zero (addMap D h.1)
  have ds (D : A → A) (h : IsDerivation R D) (u v : A) :
      D (u - v) = D u - D v := map_sub (addMap D h.1) u v
  let P (u : A) : X →+ A := AddMonoidHom.mk' (fun x => p x u) (fun x y => hadd x y u)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro D E d e
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      simp only [commBracket, d.1, e.1]
      abel
    · intro c u
      simp only [commBracket, d.2.1, e.2.1, smul_sub]
    · intro u v
      simp only [commBracket, d.2.2, e.2.2, d.1, e.1, sub_mul, mul_sub]
      abel
  · intro D u
    exact sub_self _
  · intro D E F d e f u
    simp only [commBracket, ds D d, ds E e, ds F f]
    abel
  · intro D d
    refine ⟨dz D d, ?_, ?_, ?_⟩
    · have h := d.2.2 1 1
      simp only [one_mul, mul_one] at h
      exact add_left_cancel ((add_zero (D 1)).trans h).symm
    · intro u v hu hv
      simp [d.1, d.2.2, hu, hv]
    · intro c u hu
      rw [d.2.1, hu, smul_zero]
  · intro f
    exact map_zero (P (s f))
  · intro x y hx hy f
    rw [hadd, hx f, hy f, add_zero]
  · intro c x hx f
    rw [hsm, hx f, smul_zero]
  · intro x hx f
    exact (map_neg (P (s f)) x).trans (congrArg Neg.neg (hx f) |>.trans neg_zero)
  · intro x y hx hy f
    rw [hbr, commBracket, hx f, hy f, dz _ (hd x), dz _ (hd y), sub_zero]
  · intro D E d e g u
    rw [commBracket, e g u, d g u, d g (E u), e g (D u)]
    exact (map_sub (addMap (a g) (ha g)) _ _).symm
  · intro D d f hf g
    rw [hs, d g, hf]
    exact map_zero (addMap (a g) (ha g))
