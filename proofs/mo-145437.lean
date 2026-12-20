import OMAStatements.S_mo_145437
import Mathlib

-- Problem: mo-145437
-- Upstream: https://mathoverflow.net/questions/145437
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open IsLocalRing


open OMA.S_mo_145437

theorem OMA.solution : type_of% @OMA.S_mo_145437.main := by
  classical
  intro A G J _ _ _ _ _ _ _ _ _ _ _ x hinj hx H hH
  suffices he : ∀ (I : Type) [Finite I], EventuallyBounded x H I ↔
      ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val by
    refine ⟨he, ?_, ?_⟩
    · intro ho
      have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H ho
      refine ⟨G ⧸ H, inferInstance, (he _).2 ⟨Quotient.out, ?_⟩⟩
      intro g
      let q : G ⧸ H := g
      exact ⟨q, ⟨q.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q)⟩,
        (mul_inv_cancel_left _ _).symm⟩
    · rintro ⟨I, hI, hb⟩
      obtain ⟨r, hr⟩ := (he I).1 hb
      have : Finite (G ⧸ H) := by
        apply Finite.of_surjective (fun i => (↑(r i) : G ⧸ H))
        intro q
        obtain ⟨i, h, hh⟩ := hr q.out
        refine ⟨i, Eq.trans (QuotientGroup.eq.mpr ?_) (Quotient.out_eq q)⟩
        rw [hh, inv_mul_cancel_left]
        exact h.property
      have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      exact H.isOpen_of_isClosed_of_finiteIndex hH
  intro I hI
  constructor
  · intro hb
    let : TopologicalSpace I := ⊥
    have : DiscreteTopology I := ⟨rfl⟩
    have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    let P := (I → G) × (G → I × H)
    let t (n : ℕ) : Set P := {p | ∀ g j,
      x g j - x (p.1 (p.2 g).1 * (p.2 g).2.val) j ∈ (maximalIdeal A)^n}
    have hc (n : ℕ) : IsClosed (t n) := by
      unfold t
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun g => isClosed_iInter fun j => ?_
      have heval : Continuous (fun p : P => p.1 (p.2 g).1) := by
        unfold P
        apply continuous_iff_continuousAt.mpr
        intro p
        have hi : Continuous (fun q : (I → G) × (G → I × H) => (q.2 g).1) := by fun_prop
        have hf : Continuous (fun q : P => q.1 (p.2 g).1) := by unfold P; fun_prop
        apply hf.continuousAt.congr
        filter_upwards [(hi.continuousAt (x := p)).eventually (isOpen_discrete {(p.2 g).1} |>.mem_nhds (Set.mem_singleton _))] with q hq
        change (q.2 g).1 = (p.2 g).1 at hq
        simp [hq]
      exact (IsNoetherianRing.isClosed_ideal ((maximalIdeal A)^n)).preimage
        (continuous_const.sub ((hx j).comp (heval.mul (by unfold P; fun_prop :
          Continuous (fun p : P => (p.2 g).2.val)))))
    have hn (n : ℕ) : (t n).Nonempty := by
      obtain ⟨m, hm, r, hr⟩ := hb n
      choose i h hi using hr
      exact ⟨(r, fun g => (i g, h g)), fun g j => Ideal.pow_le_pow_right hm (hi g j)⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      t (fun _ _ h g j => Ideal.pow_le_pow_right (Nat.le_succ _) (h g j)) hn
      (hc 0).isCompact hc
    refine ⟨p.1, fun g => ⟨(p.2 g).1, (p.2 g).2, hinj (funext fun j => sub_eq_zero.mp ?_)⟩⟩
    apply Ideal.mem_bot.mp
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) Ideal.IsPrime.ne_top']
    exact (Submodule.mem_iInf _).mpr fun n => Set.mem_iInter.mp hp n g j
  · rintro ⟨r, hr⟩ n
    refine ⟨n, le_rfl, r, fun g => ?_⟩
    obtain ⟨i, h, hh⟩ := hr g
    exact ⟨i, h, fun j => by rw [hh, sub_self]; exact zero_mem _⟩
