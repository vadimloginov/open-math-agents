import OMAStatements.S_mo_110844
import Mathlib

-- Problem: mo-110844
-- Upstream: https://mathoverflow.net/questions/110844
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_110844

lemma impossible {d e : ℤ} (hd : 0 < d) (he : 0 ≤ e)
    (h : OMA.S_mo_110844.hodge d e) : False := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  exact (not_lt_of_ge (h v (-u) (by ring))) (by positivity)

end OMA.Aux_mo_110844

theorem OMA.solution : type_of% @OMA.S_mo_110844.main := by
  intro I _ d G _ H s K Y _ q hn hp hd hf hc hout hs coset comm sur ker
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra! h
    exact hp.not_ge (Finset.sum_nonpos fun j _ => h j)
  have unique (j : I) : i = j := by
    by_contra h
    exact OMA.Aux_mo_110844.impossible hi (hn j) (hd i j h)
  have top : K i = ⊤ := by
    by_contra h
    have := hf i hi
    have hm := Subgroup.one_lt_index_of_ne_top h
    have hm' : 1 ≤ ((K i).index : ℤ) := by exact_mod_cast hm.le
    exact OMA.Aux_mo_110844.impossible hi
      (mul_nonneg (sub_nonneg.mpr hm') hi.le) (hc i (hf i hi) hm)
  refine ⟨fun j => unique j ▸ top, ?_⟩
  have central (g : G) : g * s i = s i * g := by
    have aux (x : G) (hx : x ∈ H) : x * s i = s i * x :=
      comm i ⟨x, hx⟩ (by rw [top]; trivial)
    rcases coset i g with h | h
    · exact aux g h
    · apply mul_right_cancel (b := s i)
      rw [aux _ h, mul_assoc]
  let N : Subgroup G := {
    carrier := {x | x = 1 ∨ x = s i}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hs i]
    inv_mem' := by
      rintro a (rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right (hs i))
  }
  have : N.Normal := by
    constructor
    intro x hx g
    change x = 1 ∨ x = s i at hx
    change _ = 1 ∨ _ = s i
    rcases hx with rfl | rfl
    · left; simp
    · right; rw [central, mul_assoc, mul_inv_cancel, mul_one]
  have sub : q.ker ≤ N := by
    rw [ker]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact Or.inr (congrArg s (unique j).symm)
  constructor
  · intro a b hab
    change q a.val = q b.val at hab
    have h : a.val * b.val⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
    rcases show a.val * b.val⁻¹ = 1 ∨ a.val * b.val⁻¹ = s i from sub h with h1 | h2
    · exact Subtype.ext (mul_inv_eq_one.mp h1)
    · exact (hout i (h2 ▸ H.mul_mem a.property (H.inv_mem b.property))).elim
  · intro y
    obtain ⟨g, rfl⟩ := sur y
    rcases coset i g with h | h
    · exact ⟨⟨g, h⟩, rfl⟩
    · have hq : s i ∈ q.ker := by
        rw [ker]
        exact Subgroup.subset_normalClosure ⟨i, rfl⟩
      refine ⟨⟨g * s i, h⟩, ?_⟩
      change q (g * s i) = q g
      rw [map_mul, MonoidHom.mem_ker.mp hq, mul_one]
