import OMAStatements.S_mo_424855
import Mathlib

-- Problem: mo-424855
-- Upstream: https://mathoverflow.net/questions/424855
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


namespace OMA.Aux_mo_424855
open OMA.S_mo_424855 Module
noncomputable section
abbrev V := Fin 2 → ℂ
abbrev T := V ⊗[ℂ] V
def c : T ≃ₗ[ℂ] Fin 2 → V := TensorProduct.piScalarRight ℂ ℂ V (Fin 2)

lemma eqT (x y : T) : x = y ↔
    c x 0 0 = c y 0 0 ∧ c x 0 1 = c y 0 1 ∧
    c x 1 0 = c y 1 0 ∧ c x 1 1 = c y 1 1 := by
  rw [← c.injective.eq_iff]
  simp only [funext_iff, Fin.forall_fin_two, and_assoc]

lemma sym (x : T) : x ∈ sym2Space ↔ c x 0 1 = c x 1 0 := by
  have sw (i j : Fin 2) : c (TensorProduct.comm ℂ V V x) i j = c x j i := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [c, TensorProduct.piScalarRight_apply, mul_comm]
    | add a b ha hb => simp [ha, hb]
  simp only [sym2Space, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  simp [eqT, sw, eq_comm]

lemma st (x : T) : sym2Monodromy steinbergMonodromy x = 0 ↔
    c x 0 1 + c x 1 0 = 0 ∧ c x 1 1 = 0 := by
  have h : c (sym2Monodromy steinbergMonodromy x) =
      ![![c x 0 1 + c x 1 0, c x 1 1], ![c x 1 1, 0]] := by
    induction x using TensorProduct.induction_on with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | tmul a b =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [c, TensorProduct.piScalarRight_apply, sym2Monodromy, steinbergMonodromy]
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, map_add]
      ext i j
      fin_cases i <;> fin_cases j <;> simp; ring
  simp [eqT, h]

variable {I : Type} [Group I] (ψ : I →* ℂ)
lemma ps (g : I) (x : T) :
    TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) x = x ↔
    ψ g * c x 0 1 = c x 0 1 ∧ ψ g * c x 1 0 = c x 1 0 ∧
    ψ g ^ 2 * c x 1 1 = c x 1 1 := by
  have h : c (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) x) =
      ![![c x 0 0, ψ g * c x 0 1], ![ψ g * c x 1 0, ψ g ^ 2 * c x 1 1]] := by
    induction x using TensorProduct.induction_on with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | tmul a b =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [c, TensorProduct.piScalarRight_apply, principalSeriesInertia] <;> ring
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, map_add]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_add]
  simp [eqT, h]

lemma dim {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (S : Submodule ℂ B) (f : A →ₗ[ℂ] B) (hi : Function.Injective f)
    (h : ∀ x, x ∈ S ↔ ∃ a, f a = x) : finrank ℂ S = finrank ℂ A := by
  have he : S = LinearMap.range f := Submodule.ext h
  rw [he, LinearMap.finrank_range_of_inj hi]

lemma glob {N M : ℕ} (p : Nat.Prime N) (s : Squarefree M) (d : N.Coprime M) (a b : ℕ) :
    globalConductor N M a b = N ^ a * M ^ b := by
  have hn : N ∉ M.primeFactors := fun h => (p.coprime_iff_not_dvd.mp d) (Nat.dvd_of_mem_primeFactors h)
  rw [globalConductor, Nat.primeFactors_mul p.ne_zero s.ne_zero, p.primeFactors,
    Finset.singleton_union, Finset.prod_insert hn, if_pos rfl]
  congr 1
  calc
    _ = ∏ q ∈ M.primeFactors, q ^ b := Finset.prod_congr rfl fun q h =>
      by rw [if_neg (show q ≠ N from fun e => hn (e ▸ h))]
    _ = _ := by rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree s]

def full : (ℂ × ℂ × ℂ) →ₗ[ℂ] T where
  toFun a := c.symm ![![a.1, a.2.1], ![a.2.1, a.2.2]]
  map_add' a b := by
    rw [← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' r a := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

lemma coords (a : ℂ × ℂ × ℂ) :
    c (full a) = ![![a.1, a.2.1], ![a.2.1, a.2.2]] := c.apply_symm_apply _

lemma dfull : finrank ℂ sym2Space = 3 := by
  rw [dim sym2Space full]
  · simp [Module.finrank_prod]
  · intro a b h
    simp [eqT, coords] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · intro x
    simp only [sym, eqT, coords]
    constructor
    · intro h
      exact ⟨(c x 0 0, c x 0 1, c x 1 1), rfl, rfl, h, rfl⟩
    · rintro ⟨a, _, h, k, _⟩
      exact h.symm.trans k

lemma doneOne (S : Submodule ℂ T)
    (h : ∀ x, x ∈ S ↔ c x 0 1 = 0 ∧ c x 1 0 = 0 ∧ c x 1 1 = 0) :
    finrank ℂ S = 1 := by
  let f : ℂ →ₗ[ℂ] T := full.comp (LinearMap.id.prod 0)
  rw [dim S f]
  · simp
  · intro a b e
    simpa [f, eqT, coords] using e
  · intro x
    simp [h, f, eqT, coords, eq_comm]

lemma doneTwo (S : Submodule ℂ T)
    (h : ∀ x, x ∈ S ↔ c x 0 1 = 0 ∧ c x 1 0 = 0) :
    finrank ℂ S = 2 := by
  let f : (ℂ × ℂ) →ₗ[ℂ] T := full.comp
    ((LinearMap.fst ℂ ℂ ℂ).prod ((0 : (ℂ × ℂ) →ₗ[ℂ] ℂ).prod (LinearMap.snd ℂ ℂ ℂ)))
  rw [dim S f]
  · simp [Module.finrank_prod]
  · intro a b e
    simp [f, eqT, coords] at e
    exact Prod.ext e.1 e.2
  · intro x
    simp [h, f, eqT, coords, Prod.exists, eq_comm]

lemma small (S : Submodule ℂ V) (h : ∀ x, x ∈ S ↔ x 1 = 0) :
    finrank ℂ S = 1 := by
  let f : ℂ →ₗ[ℂ] V := LinearMap.pi ![LinearMap.id, 0]
  rw [dim S f]
  · simp
  · intro a b e
    exact congrFun e 0
  · intro x
    simp [h, f, funext_iff, Fin.forall_fin_two, eq_comm]

lemma kill {z a : ℂ} (ha : a ≠ 1) (hz : a * z = z) : z = 0 :=
  (mul_eq_zero.mp (show (a - 1) * z = 0 by rw [sub_mul, one_mul, hz, sub_self])).resolve_left
    (sub_ne_zero.mpr ha)

lemma localSt : localConductor2 (trivialInertia I) steinbergMonodromy = 1 := by
  unfold localConductor2
  rw [small]
  · simp
  · intro x
    simp [trivialInertia, steinbergMonodromy, funext_iff, Fin.forall_fin_two]

lemma bigSt : sym2Conductor (trivialInertia I) steinbergMonodromy 1 = 2 := by
  unfold sym2Conductor
  rw [dfull, doneOne]
  · intro x
    simp [sym, st, trivialInertia, show (1 : V →ₗ[ℂ] V) = LinearMap.id from rfl]
    constructor
    · rintro ⟨e, h, k⟩
      exact ⟨by linear_combination (e + h) / 2, by linear_combination (h - e) / 2, k⟩
    · rintro ⟨e, h, k⟩
      simp [e, h, k]

lemma localPs (hp : ∃ g, ψ g ≠ 1) : localConductor2 (principalSeriesInertia ψ) 0 = 1 := by
  unfold localConductor2
  rw [small]
  · simp
  · intro x
    simp [principalSeriesInertia, sub_eq_zero, funext_iff, Fin.forall_fin_two]
    obtain ⟨g, hg⟩ := hp
    exact ⟨fun h => kill hg (h g).2, fun h i => ⟨rfl, show ψ i * x 1 = x 1 by rw [h, mul_zero]⟩⟩

lemma twist (hp : ∃ g, ψ g ≠ 1) : sym2Conductor (trivialInertia I) 0 ψ = 3 := by
  unfold sym2Conductor
  obtain ⟨g, hg⟩ := hp
  have hb : (⨅ i : I, LinearMap.ker (ψ i • TensorProduct.map
      (trivialInertia I i) (trivialInertia I i) - LinearMap.id)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have e := (iInf_le (fun i : I => LinearMap.ker (ψ i • TensorProduct.map (trivialInertia I i) (trivialInertia I i) - LinearMap.id)) g) hx
    simp [trivialInertia, show (1 : V →ₗ[ℂ] V) = LinearMap.id from rfl, sub_eq_zero] at e
    change x = 0
    apply c.injective
    ext i j
    rw [map_zero]
    have he := congrArg c e
    rw [map_smul] at he
    exact kill hg (congrFun (congrFun he i) j)
  rw [dfull, hb, inf_bot_eq]
  simp

lemma bigPs (hp : ∃ g, ψ g ≠ 1) [Decidable (∀ g, ψ g ^ 2 = 1)] :
    sym2Conductor (principalSeriesInertia ψ) 0 1 =
      if ∀ g, ψ g ^ 2 = 1 then 1 else 2 := by
  obtain ⟨g, hg⟩ := hp
  unfold sym2Conductor
  rw [dfull]
  split
  · next h =>
      rw [doneTwo]
      intro x
      simp [sym, sym2Monodromy, sub_eq_zero, ps, h]
      constructor
      · rintro ⟨_, k⟩
        exact ⟨kill hg (k g).1, kill hg (k g).2⟩
      · rintro ⟨a, b⟩
        simp [a, b]
  · next h =>
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [doneOne]
      intro x
      simp [sym, sym2Monodromy, sub_eq_zero, ps]
      constructor
      · rintro ⟨_, k⟩
        exact ⟨kill hg (k g).1, kill hg (k g).2.1, kill hi (k i).2.2⟩
      · rintro ⟨a, b, d⟩
        simp [a, b, d]
end
end OMA.Aux_mo_424855
open OMA.S_mo_424855 OMA.Aux_mo_424855

theorem OMA.solution : type_of% @OMA.S_mo_424855.main := by
  classical
  intro N M p s d I J _ _ χ hχ μ hμ ψ hp
  have hc : χ = 1 := MonoidHom.ext hχ
  subst χ
  have ne : N ^ 2 * M ^ 3 ≠ N * M ^ 3 := by
    have lt : N < N ^ 2 := by nlinarith [p.two_le]
    exact (Nat.mul_lt_mul_of_pos_right lt (pow_pos (Nat.pos_of_ne_zero s.ne_zero) 3)).ne'
  rw [localSt, bigSt, twist μ hμ, localPs ψ hp, bigPs ψ hp,
    glob p (show Squarefree 1 from squarefree_one) (Nat.coprime_one_right N), glob p s d, glob p s d]
  by_cases q : ∀ g, ψ g ^ 2 = 1
  · simp [q, ne, Ne.symm ne]
  · have e := q
    push Not at e
    rw [if_neg q]
    simp only [q, e, ne, one_pow, mul_one, and_self, true_and, and_true]
    exact ne
