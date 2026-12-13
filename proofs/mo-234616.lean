import OMAStatements.S_mo_234616
import Mathlib

-- Problem: mo-234616
-- Upstream: https://mathoverflow.net/questions/234616
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_234616

namespace OMA.Aux_mo_234616

universe w

theorem criterion {G X : Type*} {Y U : Type w} [Group G] [CommGroup U]
    {A : GroupAction G X} (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) :
    DescendsAlong q c ↔ StabilizersActTrivially c := by
  constructor
  · rintro ⟨u, _, hu⟩ x g hg
    rw [← hu, hg, mul_inv_cancel]
  intro hs
  have invariant : ∀ g x, q.proj (A.act g x) = q.proj x :=
    fun g x => ((q.proj_eq_iff _ _).mpr ⟨g, rfl⟩).symm
  let r (y : Y) := Classical.choose (q.proj_surj y)
  have pick (x : X) : ∃ g, A.act g (r (q.proj x)) = x :=
    (q.proj_eq_iff _ _).mp (Classical.choose_spec (q.proj_surj (q.proj x)))
  let t (x : X) := Classical.choose (pick x)
  have ht (x : X) : A.act (t x) (r (q.proj x)) = x := Classical.choose_spec (pick x)
  have same (a b : G) (z : X) (h : A.act a z = A.act b z) :
      c.val a z = c.val b z := by
    have fix : A.act (b⁻¹ * a) z = z := by
      rw [A.act_mul, h, ← A.act_mul, inv_mul_cancel, A.act_one]
    calc
      _ = c.val (b * (b⁻¹ * a)) z := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = _ := by rw [c.val_mul, fix, hs _ _ fix, mul_one]
  refine ⟨fun x => c.val (t x) (r (q.proj x)), invariant, ?_⟩
  intro g x
  have h := ht (A.act g x)
  rw [invariant] at h
  have eq : A.act (t (A.act g x)) (r (q.proj x)) = A.act (g * t x) (r (q.proj x)) := by
    rw [h, A.act_mul, ht]
  dsimp only
  rw [invariant, same _ _ _ eq, c.val_mul, ht, mul_assoc, mul_inv_cancel, mul_one]

theorem inertia {G R : Type*} [Group G] [CommRing R] {α : RingGroupAction G R}
    (χ : RingCocycle α) (I : RingIdeal R) (h : GeneratedByInvariants χ)
    (g : G) (hg : InInertiaGroup α I g) : I.mem (χ.val g - 1) := by
  obtain ⟨terms, hi, he⟩ := h
  suffices hh : I.mem (terms.foldr (fun p acc => p.1 * p.2 + acc) 0 * (χ.val g - 1)) by
    rwa [he, one_mul] at hh
  clear he
  induction terms with
  | nil =>
    change I.mem (0 * (χ.val g - 1))
    rw [zero_mul]
    exact I.zero_mem
  | cons p l ih =>
    rw [List.foldr_cons, add_mul, mul_assoc]
    apply I.add_mem _ (ih (fun a ha => hi a (List.mem_cons_of_mem _ ha)))
    apply I.mul_mem_left
    have hp := hi p (List.mem_cons_self ..) g
    have eq : p.2 * (χ.val g - 1) = -χ.val g * (α.act g p.2 - p.2) := by
      rw [mul_sub, mul_one, neg_mul, mul_sub, mul_comm _ (α.act g p.2), hp, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg, mul_comm]
    rw [eq]
    exact I.mul_mem_left _ (hg _)

end OMA.Aux_mo_234616

open OMA.Aux_mo_234616

theorem OMA.solution : type_of% @OMA.S_mo_234616.main := by
  refine ⟨fun _ q c => criterion q c, ?_, ?_, ?_⟩
  · intro G _ X Y U _ A q c e he
    suffices h : StabilizersActTrivially (cocyclePow c e) from
      ⟨h, (criterion q _).mpr h⟩
    intro x g hx
    have unit : c.val 1 x = 1 := by
      have h := c.val_mul 1 1 x
      rw [one_mul, A.act_one] at h
      calc
        _ = c.val 1 x * c.val 1 x * (c.val 1 x)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = 1 := by rw [← h, mul_inv_cancel]
    have power (n : Nat) : grpPow (c.val g x) n = c.val (grpPow g n) x := by
      induction n with
      | zero => exact unit.symm
      | succ n ih => rw [grpPow, grpPow, c.val_mul, hx, ih]
    change grpPow (c.val g x) e = 1
    rw [power, he, unit]
  · intro G _ R _ α χ
    refine ⟨⟨⟨fun g b => α.act g b * χ.val g, ?_, ?_⟩, fun _ _ => rfl⟩,
      ⟨?_, ?_, ?_⟩, inertia χ⟩
    · intro b
      have h := χ.val_mul 1 1
      rw [one_mul, α.act_one] at h
      have unit : χ.val 1 = 1 := by
        calc
          _ = χ.val 1 * χ.val 1 * χ.inv 1 := by rw [mul_assoc, χ.val_inv, mul_one]
          _ = 1 := by rw [← h, χ.val_inv]
      rw [α.act_one, unit, mul_one]
    · intro g h b
      rw [α.act_mul, χ.val_mul, α.act_ring_mul, mul_assoc, mul_comm (χ.val g)]
    · intro g
      have h := α.act_add g 0 0
      rw [add_zero] at h
      have hz : α.act g 0 = 0 := by
        calc
          _ = -(α.act g 0) + (α.act g 0 + α.act g 0) := by
            rw [← add_assoc, neg_add_cancel, zero_add]
          _ = 0 := by rw [← h, neg_add_cancel]
      rw [hz, zero_mul]
    · intro a b ha hb g
      rw [α.act_add, add_mul, ha g, hb g]
    · intro r b hr hb g
      rw [α.act_ring_mul, hr, mul_assoc, hb g]
  · have hf : InInertiaGroup conjAction ramifiedIdeal C2.flip := by
      intro r
      refine ⟨0, ?_⟩
      change r.re - r.re = 3 * 0
      omega
    refine ⟨hf, ?_, ⟨[(1, 1)], ?_, ?_⟩⟩
    · intro h
      obtain ⟨k, hk⟩ := inertia signCocycle ramifiedIdeal h C2.flip hf
      change (-2 : Int) = 3 * k at hk
      omega
    · intro p hp
      have h : p = (1, 1) := List.mem_singleton.mp hp
      subst p
      intro g
      cases g <;> rfl
    · rfl
