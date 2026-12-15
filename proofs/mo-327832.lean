import OMAStatements.S_mo_327832
import Mathlib

-- Problem: mo-327832
-- Upstream: https://mathoverflow.net/questions/327832
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_327832 Module

namespace OMA.Aux_mo_327832

lemma finiteMatch {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] Dual ℝ V) (y : Dual ℝ V)
    (hy : ∀ c, (∀ f, T f c = 0) → y c = 0)
    (n : ℕ) (h : Fin n → V) : ∃ f, ∀ i, T f (h i) = y (h i) := by
  let E : Dual ℝ V →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => Dual.eval ℝ V (h i)
  suffices E y ∈ LinearMap.range (E.comp T) by
    obtain ⟨f, hf⟩ := this
    exact ⟨f, fun i => congrFun hf i⟩
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := LinearMap.range (E.comp T)), Submodule.mem_dualCoannihilator]
  intro φ hφ
  let e : Fin n → Fin n → ℝ := fun i => Pi.single i 1
  let c := ∑ i, φ (e i) • h i
  have rep (v : Dual ℝ V) : φ (E v) = v c := by
    have eq : E v = ∑ i, v (h i) • e i := by
      ext j
      simp [Finset.sum_apply, e, Pi.single_apply, E, mul_ite]
    rw [eq]
    simp [c, mul_comm]
  rw [rep]
  apply hy
  intro f
  rw [← rep]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨f, rfl⟩

end OMA.Aux_mo_327832

theorem OMA.solution : type_of% @OMA.S_mo_327832.main := by
  intro A _ _ B p sk leib
  have skew (a b : A) : X B p a b = -X B p b a := by
    change p (B a b) = -p (B b a)
    rw [sk a b, map_neg]
  have prodX (a b c : A) : X B p a (b*c) = p b * X B p a c + p c * X B p a b := by
    simp [X, leib]
  have formula (a b c : A) :
      jac B p a b c = OMA.S_mo_327832.commutator B p a b c - X B p (B a b) c := by
    simp only [jac, OMA.S_mo_327832.commutator, X, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.coe_mk, AddHom.coe_mk, AlgHom.toLinearMap_apply]
    rw [sk c a, sk c (B a b)]
    simp
    ring
  have cyc (a b c : A) : jac B p a b c = jac B p b c a := by
    unfold jac
    congr 1
    abel
  have form : IsThreeForm (jac B p) := by
    refine ⟨cyc, ?_, ?_, ?_⟩
    · intro a b c
      rw [formula, formula, sk b a]
      simp [OMA.S_mo_327832.commutator]
      ring
    · intro a b c d
      simp only [formula, map_add]
      ring
    · intro a b t c
      simp only [formula, map_smul, smul_eq_mul]
      ring
  refine ⟨?_, prodX, form, ?_, ?_⟩
  · intro a v
    constructor
    · intro hv
      ext b
      rw [skew a b]
      exact eq_neg_of_add_eq_zero_left (hv b)
    · rintro rfl b
      rw [skew a b, neg_add_cancel]
  · intro a b c d
    simp only [formula, prodX]
    simp [OMA.S_mo_327832.commutator, leib]
    ring
  · let R := (X B p).rangeRestrict
    constructor
    · rintro ⟨w, ⟨hw, pull⟩, _⟩ a b
      apply OMA.Aux_mo_327832.finiteMatch
      intro c hc
      have zero : R c = 0 := by
        apply Subtype.ext
        change X B p c = 0
        ext f
        rw [skew, hc, neg_zero]
        rfl
      have hz := hw.2.2.2 (R a) (R b) 0 (R c)
      simp only [zero_smul, zero_mul] at hz
      have eq : w (R a) (R b) (R c) = jac B p a b c := pull a b c
      rw [zero, hz, formula, hc, sub_zero] at eq
      exact eq.symm
    · intro matchAll
      have sur : Function.Surjective R := by
        rintro ⟨_, a, rfl⟩
        exact ⟨a, rfl⟩
      have surCopy := sur
      choose s secR using surCopy
      have replaceLast (a b c : A) : jac B p a b (s (R c)) = jac B p a b c := by
        have same (f : A) : X B p f (s (R c)) = X B p f c := by
          rw [skew f, skew f c]
          exact congrArg (fun x : LinearMap.range (X B p) => -x.val f) (secR (R c))
        obtain ⟨f, hf⟩ := matchAll a b 2 ![s (R c), c]
        have h₀ : X B p f (s (R c)) = OMA.S_mo_327832.commutator B p a b (s (R c)) := hf 0
        have h₁ : X B p f c = OMA.S_mo_327832.commutator B p a b c := hf 1
        rw [formula, formula, ← h₀, ← h₁, same, same]
      let w := fun x y z => jac B p (s x) (s y) (s z)
      have pull (a b c : A) : w (R a) (R b) (R c) = jac B p a b c := by
        unfold w
        rw [replaceLast, cyc, replaceLast, cyc, replaceLast, cyc]
      refine ⟨w, ⟨?_, pull⟩, ?_⟩
      · refine ⟨fun x y z => cyc _ _ _, fun x y z => form.2.1 _ _ _, ?_, ?_⟩
        · rintro x y z t
          obtain ⟨a, rfl⟩ := sur x
          obtain ⟨b, rfl⟩ := sur y
          obtain ⟨c, rfl⟩ := sur z
          obtain ⟨d, rfl⟩ := sur t
          rw [← map_add, pull, pull, pull, form.2.2.1]
        · intro x y t z
          obtain ⟨a, rfl⟩ := sur x
          obtain ⟨b, rfl⟩ := sur y
          obtain ⟨c, rfl⟩ := sur z
          rw [← map_smul, pull, pull, form.2.2.2]
      · intro v hv
        funext x y z
        obtain ⟨a, rfl⟩ := sur x
        obtain ⟨b, rfl⟩ := sur y
        obtain ⟨c, rfl⟩ := sur z
        exact (hv.2 a b c).trans (pull a b c).symm
