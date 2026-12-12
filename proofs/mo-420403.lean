import OMAStatements.S_mo_420403
import Mathlib

-- Problem: mo-420403
-- Upstream: https://mathoverflow.net/questions/420403
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_420403

namespace OMA.Aux_mo_420403

theorem cocycle {I Z G : Type} [AddCommGroup Z] [Group G]
    {ι : Z → G} {g : I → I → G} {a : I → I → I → Z}
    (K : IsCentralKernel ι) (H : HasLiftingObstruction ι g a) (i j k l : I) :
    cechDiff2 a i j k l = 0 := by
  have e := mul_assoc (g i j) (g j k) (g k l)
  rw [H i j k, mul_assoc, H i k l, H j k l, ← mul_assoc (g i j),
    ← K.2.2, mul_assoc (ι (a j k l)), H i j l, ← mul_assoc, ← mul_assoc,
    ← K.1, ← K.1] at e
  have p := K.2.1 _ _ (mul_right_cancel e)
  unfold cechDiff2
  rw [show a j k l - a i k l + a i j l - a i j k =
    (a j k l + a i j l) - (a i j k + a i k l) by abel, p, sub_self]

end OMA.Aux_mo_420403

theorem OMA.solution : type_of% @OMA.S_mo_420403.main := by
  intro I Z G F _ _ _ u v g h a b K L H J
  have shift (c : I → I → Z) (i j k : I) :
      (u (c i j) * g i j) * (u (c j k) * g j k) =
        u (a i j k + cechDiff1 c i j k) * (u (c i k) * g i k) := by
    rw [mul_assoc, ← mul_assoc (g i j), ← K.2.2, mul_assoc (u (c j k)), H,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← K.1, ← K.1, ← K.1]
    simp only [cechDiff1]
    congr 2
    abel
  have criterion (t : I → I → I → Z) :
      (∃ c : I → I → Z, ∀ i j k,
        (u (c i j) * g i j) * (u (c j k) * g j k) =
          u (t i j k) * (u (c i k) * g i k)) ↔ IsCechCohomologous a t := by
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun i j => -c i j, fun i j k => ?_⟩
      have e := K.2.1 _ _ (mul_right_cancel ((shift c i j k).symm.trans (hc i j k)))
      rw [← e]
      simp only [cechDiff1]
      abel
    · rintro ⟨c, hc⟩
      refine ⟨fun i j => -c i j, fun i j k => ?_⟩
      rw [shift (fun i j => -c i j) i j k, show a i j k = cechDiff1 c i j k + t i j k from
        (sub_eq_iff_eq_add.mp (hc i j k))]
      simp only [cechDiff1]
      congr 2
      abel
  refine ⟨⟨OMA.Aux_mo_420403.cocycle K H, OMA.Aux_mo_420403.cocycle L J, ?_⟩,
    ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c i j k l
    unfold cechDiff2 cechDiff1
    abel
  · intro c
    exact ⟨shift c, c, fun i j k => add_sub_cancel_left _ _⟩
  · exact ⟨fun _ _ => 0, fun i j k => by simp [cechDiff1]⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => -c i j, fun i j k => ?_⟩
    rw [← neg_sub, hc]
    simp only [cechDiff1]
    abel
  · rintro t ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨fun i j => c i j + d i j, fun i j k => ?_⟩
    rw [← sub_add_sub_cancel (a i j k) (b i j k) (t i j k), hc, hd]
    simp only [cechDiff1]
    abel
  · intro _
    rw [← criterion]
    apply exists_congr
    intro c
    constructor
    · intro hc i j k
      obtain ⟨d, e, f⟩ := hc i j k
      rw [L.2.1 _ _ (mul_right_cancel ((J i j k).symm.trans f))]
      exact e
    · exact fun hc i j k => ⟨_, hc i j k, J i j k⟩
  · intro _
    have hz : u 0 = 1 := by
      apply mul_left_cancel (a := u 0)
      rw [← K.1, zero_add, mul_one]
    simpa only [hz, one_mul] using criterion (fun _ _ _ => 0)
