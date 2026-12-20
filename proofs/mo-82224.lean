import OMAStatements.S_mo_82224
import Mathlib

-- Problem: mo-82224
-- Upstream: https://mathoverflow.net/questions/82224
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨⟨hp0, fun x y z => ?_⟩, ?_, ?_, ?_⟩
  · constructor
    · intro h; rw [← h]; ring
    · intro h
      have : (p:ℂ) * (x*y) = p * z^2 := by rw [← h]; ring
      exact mul_left_cancel₀ hp0 this
  · rintro ⟨x, y, z, hne, -, hy, hx, hz⟩
    have h2 : (2:ℂ) * p ≠ 0 := mul_ne_zero two_ne_zero hp0
    have : z = 0 := by
      have : (2 * (p:ℂ)) * z = 0 := hz
      exact (mul_eq_zero.mp this).resolve_left h2
    rcases hne with h | h | h <;> simp_all
  · exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), by ring, rfl, rfl, by ring⟩
  · intro r hr K _ _ _ hK
    have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    have e1 : Nat.card {q : K × K // q.1 = (1:K) * q.2 ^ 2} = Nat.card K :=
      Nat.card_congr ⟨fun q => q.1.2, fun z => ⟨(z^2, z), by ring⟩,
        fun q => by obtain ⟨⟨a, b⟩, h⟩ := q; simp only at h; subst h; simp, fun z => rfl⟩
    have e2 : Nat.card {z : K // (1:K) * z ^ 2 = 0} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨0, by ring⟩, fun ⟨z, hz⟩ => by
        apply Subtype.ext; simp only; simpa using hz⟩
    have e3 : Nat.card {_pt : Unit // (1:K) = 0} = 0 := by
      have : IsEmpty {_pt : Unit // (1:K) = 0} := ⟨fun ⟨_, h⟩ => one_ne_zero h⟩
      exact Nat.card_of_isEmpty
    have f1 : Nat.card {q : K × K // q.1 = (0:K) * q.2 ^ 2} = Nat.card K :=
      Nat.card_congr ⟨fun q => q.1.2, fun z => ⟨(0, z), by ring⟩,
        fun q => by obtain ⟨⟨a, b⟩, h⟩ := q; simp only at h; subst h; simp, fun z => rfl⟩
    have f2 : Nat.card {z : K // (0:K) * z ^ 2 = 0} = Nat.card K :=
      Nat.card_congr ⟨fun z => z.1, fun z => ⟨z, by ring⟩, fun z => rfl, fun z => rfl⟩
    have f3 : Nat.card {_pt : Unit // (0:K) = 0} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨(), rfl⟩, fun ⟨(), _⟩ => rfl⟩
    have hP : OMA.S_mo_82224.points K (p : K) = OMA.S_mo_82224.points K 0 := by rw [hpK]
    refine ⟨?_, ?_, ?_, hP⟩
    · unfold OMA.S_mo_82224.points OMA.S_mo_82224.poleSum
      rw [Nat.card_sum, Nat.card_sum, e1, e2, e3, hK]; ring
    · rw [hP]
      unfold OMA.S_mo_82224.points OMA.S_mo_82224.poleSum
      rw [Nat.card_sum, Nat.card_sum, f1, f2, f3, hK]; ring
    · unfold OMA.S_mo_82224.poleSum; omega
