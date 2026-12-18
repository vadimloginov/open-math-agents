import OMAStatements.S_mo_223844
import Mathlib

-- Problem: mo-223844
-- Upstream: https://mathoverflow.net/questions/223844
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_223844 in
theorem OMA.aux_mo_223844 (k K : Type) [Field k] [Field K] (p n : ℕ) [hp : Fact p.Prime] [CharP k p]
    (V : Bool → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (T : Theory k K p n V) : Nonempty (V false ≃ₗ[K] V true) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  let f : k × k → k × k := fun z => (z.1, z.2 ^ p - z.1 ^ n)
  let g : k × k → k × k := fun z => (z.1 ^ p, z.2 + z.1 ^ n)
  have hf : admissible p n true false f := by
    refine ⟨Poly.fst, Poly.sub (Poly.pow Poly.snd p) (Poly.pow Poly.fst n), ?_⟩
    intro z; simp [locus, f, sub_eq_zero]
  have hg : admissible p n false true g := by
    refine ⟨Poly.pow Poly.fst p, Poly.add Poly.snd (Poly.pow Poly.fst n), ?_⟩
    intro z
    simp only [locus, g, if_true]
    rw [add_pow_char, ← pow_mul, mul_comm, pow_mul]
    simp [pow_eq_zero_iff hp0]
  have hfr : ∀ i : Bool, admissible p n i i (fr p : k × k → k × k) := by
    intro i
    refine ⟨Poly.pow Poly.fst p, Poly.pow Poly.snd p, ?_⟩
    intro z
    cases i
    · simp [locus, fr, pow_eq_zero_iff hp0]
    · simp only [locus, fr, if_true]
      rw [show (z.1 ^ p) ^ n = (z.1 ^ n) ^ p by rw [← pow_mul, ← pow_mul, mul_comm]]
      rw [← sub_eq_zero, ← sub_pow_char, pow_eq_zero_iff hp0, sub_eq_zero]
  have e1 : g ∘ f = fr p := by
    funext z; simp [f, g, fr]
  have e2 : f ∘ g = fr p := by
    funext z; simp [f, g, fr, add_pow_char, ← pow_mul, mul_comm]
  have key : ∀ (i : Bool) (q : k × k → k × k) (hq : admissible p n i i q), q = fr p →
      Function.Bijective (T.pull hq) := by
    rintro i q hq rfl; exact T.frobenius hq
  have c1 : admissible p n true true (g ∘ f) := e1 ▸ hfr true
  have c2 : admissible p n false false (f ∘ g) := e2 ▸ hfr false
  have b1 := key _ _ c1 e1
  have b2 := key _ _ c2 e2
  have inj : Function.Injective (T.pull hf) := by
    intro a b h
    apply b2.1
    rw [← T.comp hg hf c2, ← T.comp hg hf c2, h]
  have sur : Function.Surjective (T.pull hf) := by
    intro v
    obtain ⟨w, hw⟩ := b1.2 v
    exact ⟨T.pull hg w, by rw [T.comp hf hg c1]; exact hw⟩
  exact ⟨LinearEquiv.ofBijective (T.pull hf) ⟨inj, sur⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_223844.main := by
  intro k K _ _ p n _ _ A B _ _ _ _ TA TB ⟨e⟩
  obtain ⟨a⟩ := OMA.aux_mo_223844 k K p n A TA
  obtain ⟨b⟩ := OMA.aux_mo_223844 k K p n B TB
  exact ⟨(a.symm.trans e).trans b⟩
