import OMAStatements.S_mo_396672
import Mathlib

-- Problem: mo-396672
-- Upstream: https://mathoverflow.net/questions/396672
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux396672
open OMA.S_mo_396672
open scoped commutatorElement

theorem three_sub {G : Type*} [Group G] (A B C N : Subgroup G) [N.Normal]
    (h1 : ⁅⁅B, C⁆, A⁆ ≤ N) (h2 : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  have key : ∀ X Y Z : Subgroup G, ⁅⁅X, Y⁆, Z⁆ ≤ N ↔
      ⁅⁅X.map (QuotientGroup.mk' N), Y.map (QuotientGroup.mk' N)⁆,
        Z.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    intro X Y Z
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

abbrev γ (G : Type*) [Group G] (n : ℕ) : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries n

theorem comm_lcs_le {G : Type*} [Group G] : ∀ (j i : ℕ), ⁅γ G i, γ G j⁆ ≤ γ G (i + j + 1)
  | 0, i => le_rfl
  | j+1, i => by
    rw [Subgroup.commutator_comm]
    show ⁅⁅γ G j, ⊤⁆, γ G i⁆ ≤ _
    apply three_sub
    · rw [Subgroup.commutator_comm ⊤ (γ G i)]
      have := comm_lcs_le (G := G) j (i+1)
      calc _ ≤ γ G (i + 1 + j + 1) := this
        _ = _ := by congr 1; omega
    · exact (Subgroup.commutator_mono (comm_lcs_le j i) le_top).trans (le_of_eq rfl)

theorem comm_ident {Q : Type*} [inst : Group Q] (Y U Z V : Q) (hU : ∀ g, Commute U g) (hV : Commute V Y) :
    ⁅Y * U, Z * V⁆ = ⁅Y, Z⁆ := by
  have h1 : Y * U * (Z * V) = Y * (Z * V) * U := by
    rw [mul_assoc Y U, (hU _).eq, ← mul_assoc]
  have h2 : V * Y⁻¹ = Y⁻¹ * V := hV.inv_right.eq
  rw [commutatorElement_def, commutatorElement_def, h1]
  calc Y * (Z * V) * U * (Y * U)⁻¹ * (Z * V)⁻¹ = Y * Z * (V * Y⁻¹) * V⁻¹ * Z⁻¹ := by group
    _ = _ := by rw [h2]; group


theorem mk_commute_of_mem {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (u g : G)
    (h : ⁅u, g⁆ ∈ N) : Commute (QuotientGroup.mk u : G ⧸ N) (QuotientGroup.mk g) := by
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_def]
  have := (QuotientGroup.eq_one_iff _).2 h
  rw [commutatorElement_def] at this
  simpa using this

theorem mem_J_iff {π M : Type*} [Group π] [Group M] (ρ : M →* MulAut π) (m : M) (k : ℕ) :
    m ∈ J ρ k ↔ ∀ x : π, x⁻¹ * ρ m x ∈ γ π k := by
  constructor
  · intro h x
    have := h x
    rw [QuotientGroup.eq] at this
    have := (γ π k).inv_mem this
    simpa using this
  · intro h x
    show (QuotientGroup.mk (ρ m x) : π ⧸ γ π k) = QuotientGroup.mk x
    rw [QuotientGroup.eq]
    have := (γ π k).inv_mem (h x)
    simpa using this

theorem lemA {π M : Type*} [Group π] [Group M] (ρ : M →* MulAut π) {m : M} {a : ℕ}
    (hm : m ∈ J ρ a) : ∀ (b : ℕ) (x : π), x ∈ γ π b →
      (QuotientGroup.mk (ρ m x) : π ⧸ γ π (a + b)) = QuotientGroup.mk x := by
  intro b
  induction b with
  | zero => intro x _; exact hm x
  | succ b ih =>
    let N := γ π (a + b + 1)
    let f1 : π →* π ⧸ N := (QuotientGroup.mk' N).comp (ρ m).toMonoidHom
    let f2 : π →* π ⧸ N := QuotientGroup.mk' N
    suffices hs : γ π (b + 1) ≤ f1.eqLocus f2 by
      intro x hx
      exact hs hx
    show ⁅γ π b, ⊤⁆ ≤ f1.eqLocus f2
    rw [Subgroup.commutator_le]
    intro y hy z _
    change f1 ⁅y, z⁆ = f2 ⁅y, z⁆
    rw [map_commutatorElement, map_commutatorElement]
    have hu : y⁻¹ * ρ m y ∈ γ π (a + b) := by
      have := ih y hy
      rw [QuotientGroup.eq] at this
      have := (γ π (a + b)).inv_mem this
      simpa using this
    have hv : z⁻¹ * ρ m z ∈ γ π a := (mem_J_iff ρ m a).1 hm z
    have e1 : f1 y = f2 y * f2 (y⁻¹ * ρ m y) := by
      rw [← map_mul, mul_inv_cancel_left]; rfl
    have e2 : f1 z = f2 z * f2 (z⁻¹ * ρ m z) := by
      rw [← map_mul, mul_inv_cancel_left]; rfl
    rw [e1, e2]
    apply comm_ident
    · intro g
      induction g using QuotientGroup.induction_on with
      | H g =>
        apply mk_commute_of_mem
        exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top g)
    · apply mk_commute_of_mem
      have := comm_lcs_le (G := π) b a
      have h := this (Subgroup.commutator_mem_commutator hv hy)
      have : γ π (a + b + 1) = N := rfl
      rw [show a + b + 1 = a + b + 1 from rfl] at h
      exact h

theorem lemA' {π M : Type*} [Group π] [Group M] (ρ : M →* MulAut π) {m : M} {a b k : ℕ}
    (hm : m ∈ J ρ a) (hk : a + b = k) (x : π) (hx : x ∈ γ π b) :
      (QuotientGroup.mk (ρ m x) : π ⧸ γ π k) = QuotientGroup.mk x := by
  subst hk; exact lemA ρ hm b x hx

theorem lemB {π M : Type*} [Group π] [Group M] (ρ : M →* MulAut π) {m m' : M} {a b : ℕ}
    (hm : m ∈ J ρ a) (hm' : m' ∈ J ρ b) : ⁅m, m'⁆ ∈ J ρ (a + b) := by
  have C : ∀ w : π, (QuotientGroup.mk (ρ m (ρ m' w)) : π ⧸ γ π (a + b))
      = QuotientGroup.mk (ρ m' (ρ m w)) := by
    intro w
    have hu : w⁻¹ * ρ m w ∈ γ π a := (mem_J_iff ρ m a).1 hm w
    have hv : w⁻¹ * ρ m' w ∈ γ π b := (mem_J_iff ρ m' b).1 hm' w
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ γ π a, ρ m w = w * u := ⟨_, hu, (mul_inv_cancel_left _ _).symm⟩
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ γ π b, ρ m' w = w * v := ⟨_, hv, (mul_inv_cancel_left _ _).symm⟩
    rw [hv']
    simp only [map_mul]
    rw [hu']
    simp only [map_mul]
    rw [hv']
    simp only [QuotientGroup.mk_mul]
    rw [lemA' ρ hm rfl _ hv, lemA' ρ hm' (Nat.add_comm b a) _ hu, mul_assoc, mul_assoc]
    congr 1
    apply mk_commute_of_mem
    exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _)
      (comm_lcs_le (G := π) b a (Subgroup.commutator_mem_commutator hu hv))
  intro x
  have h1 : ρ ⁅m, m'⁆ x = ρ m (ρ m' (ρ (m⁻¹ * m'⁻¹) x)) := by
    rw [commutatorElement_def]
    simp only [map_mul, MulAut.mul_apply]
  have h2 : ρ m' (ρ m (ρ (m⁻¹ * m'⁻¹) x)) = x := by
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul]
    simp [mul_assoc]
  show (QuotientGroup.mk (ρ ⁅m, m'⁆ x) : π ⧸ γ π (a + b)) = QuotientGroup.mk x
  rw [h1, C, h2]

end OMA.Aux396672

theorem OMA.solution : type_of% @OMA.S_mo_396672.main := by
  intro π M _ _ ρ n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro g hg h hh
    exact OMA.Aux396672.lemB ρ (ih hg) hh
