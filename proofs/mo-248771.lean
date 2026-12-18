import OMAStatements.S_mo_248771
import Mathlib

-- Problem: mo-248771
-- Upstream: https://mathoverflow.net/questions/248771
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.aux_mo248771 {S R : Type} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (φ : S →+* R) (hφ : Function.Injective φ) (f : S)
    (g : nonZeroDivisors S)
    (hx : IsIntegral S (IsLocalization.mk' (FractionRing S) f g)) :
    ∃ q, q * φ g = φ f := by
  let ψ := IsLocalization.map (M := nonZeroDivisors S) (T := nonZeroDivisors R)
    (FractionRing R) φ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hφ)
    (S := FractionRing S)
  have hint : IsIntegral R (ψ (IsLocalization.mk' _ f g)) :=
    IsIntegral.map_of_comp_eq φ ψ (IsLocalization.map_comp _).symm hx
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨q, ?_⟩
  rw [IsLocalization.map_mk', IsLocalization.eq_mk'_iff_mul_eq] at hq
  exact IsFractionRing.injective R (FractionRing R) (by rw [map_mul]; exact hq)

open Polynomial in
theorem OMA.gen_mo248771 {I : Type} [Nonempty I] {R : I → Type} [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, IsIntegrallyClosed (R i)]
    {J : I → I → Type} [∀ i j, Nonempty (J i j)] {B : (i j : I) → J i j → Type}
    [∀ i j e, CommRing (B i j e)] [∀ i j e, IsDomain (B i j e)]
    (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (ht : ∀ i j e, Function.Injective (t i j e)) :
    IsDomain (OMA.S_mo_248771.sectionRing s t u) ∧
      IsIntegrallyClosed (OMA.S_mo_248771.sectionRing s t u) := by
  classical
  set S := OMA.S_mo_248771.sectionRing s t u with hSdef
  have key : ∀ a : S, ∀ i, a.1 i = 0 → a = 0 := by
    intro a i h
    apply Subtype.ext
    funext j
    obtain ⟨e⟩ := (inferInstance : Nonempty (J i j))
    have := a.2 i j e
    rw [h, map_zero] at this
    exact Polynomial.map_injective _ (ht i j e) (by simpa [eq_comm] using this)
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  have hnt : Nontrivial S := ⟨⟨0, 1, fun h => by
    have := congrArg (fun a : S => a.1 i0) h
    simp at this⟩⟩
  have hdom : IsDomain S := by
    refine @NoZeroDivisors.to_isDomain _ _ hnt ⟨fun {a b} hab => ?_⟩
    have : a.1 i0 * b.1 i0 = 0 := by
      have := congrArg (fun c : S => c.1 i0) hab
      simpa using this
    rcases mul_eq_zero.mp this with h | h
    exacts [Or.inl (key a i0 h), Or.inr (key b i0 h)]
  refine ⟨hdom, ?_⟩
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro x hx
  obtain ⟨⟨f, g⟩, rfl⟩ :=IsLocalization.mk'_surjective (nonZeroDivisors S) x
  let φ : ∀ i, S →+* (R i)[X] :=
    fun i => (Pi.evalRingHom _ i).comp S.subtype
  have φinj : ∀ i, Function.Injective (φ i) :=
    fun i => (injective_iff_map_eq_zero _).2 (fun a h => key a i h)
  have hq : ∀ i, ∃ q, q * g.1.1 i = f.1 i := by
    intro i
    exact OMA.aux_mo248771 (φ i) (φinj i) f g hx
  choose q hq using hq
  have gne : ∀ i, g.1.1 i ≠ 0 := fun i h => nonZeroDivisors.coe_ne_zero g (key _ i h)
  have qmem : q ∈ S := by
    intro i j e
    have h1 := g.1.2 i j e
    have h2 := f.2 i j e
    have hh : OMA.S_mo_248771.trans (s i j e) (u i j e) (q i) *
        OMA.S_mo_248771.trans (s i j e) (u i j e) (g.1.1 i) =
        mapRingHom (t i j e) (q j) * mapRingHom (t i j e) (g.1.1 j) := by
      rw [← map_mul, ← map_mul, hq i, hq j, h2]
    rw [h1] at hh
    exact mul_right_cancel₀
      ((map_ne_zero_iff _ (Polynomial.map_injective _ (ht i j e))).2 (gne j)) hh
  have hqf : (⟨q, qmem⟩ : S) * g.1 = f := Subtype.ext (funext hq)
  refine ⟨⟨q, qmem⟩, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hqf]

theorem OMA.solution : type_of% @OMA.S_mo_248771.main := by
  intro I _ _ A K _ _ _ J _ B _ _ s t u hs ht
  have h1 : ∀ i, IsIntegrallyClosedIn (integralClosure (A i) (K i)) (K i) :=
    fun i => .of_isIntegralClosure (A i)
  have h2 : ∀ i, FaithfulSMul (integralClosure (A i) (K i)) (K i) :=
    fun i => (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have h3 : ∀ i, IsIntegrallyClosed (integralClosure (A i) (K i)) :=
    fun i => .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (K i)
  exact OMA.gen_mo248771 s t u ht
