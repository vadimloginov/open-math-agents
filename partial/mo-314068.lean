import OMAStatements.S_mo_314068
import Mathlib

-- ID: mo-314068
-- UTC: 2026-12-26T18:41:45Z
-- SHA: 5dfc339dcea0c21f1dbbb7929338923da412da9b
-- Model: GPT-6

open OMA.S_mo_314068 Finset

-- The first two rows recover the order and the number of involutions.
-- This proves the implication for elementary abelian 2-groups. Reconstructing
-- arbitrary groups from the remaining rows is still missing.
variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]

omit [Fintype G] in
theorem OMA.partial_1 (x y : G) :
    IsGood {x,y} 2 1 ↔ x * y⁻¹ ≠ y * x⁻¹ := by
  constructor
  · rintro ⟨hc, g, hg⟩ he
    have hne : (({x,y} : Finset G).image (g * ·) ∩ {x,y}).Nonempty :=
      card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hz', hz⟩ := mem_inter.mp hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz'
    have hcases : g = 1 ∨ g = x * y⁻¹ := by
      simp only [mem_insert, mem_singleton] at hw hz
      rcases hw with rfl | rfl <;> rcases hz with h | h <;>
        first | exact Or.inl (mul_right_cancel (h.trans (one_mul _).symm))
              | exact Or.inr ((eq_mul_inv_iff_mul_eq.mpr h).trans he.symm)
              | exact Or.inr (eq_mul_inv_iff_mul_eq.mpr h)
    have hfix : ({x,y} : Finset G).image (g * ·) = {x,y} := by
      rcases hcases with rfl | rfl
      · simp
      · have hx : x * y⁻¹ * x = y := by rw [he, inv_mul_cancel_right]
        simp [hx, pair_comm]
    rw [hfix, inter_self, hc] at hg
    contradiction
  · intro h
    have hn : x ≠ y := by rintro rfl; exact h rfl
    refine ⟨card_pair hn, x * y⁻¹, ?_⟩
    have hx : x * y⁻¹ * x ≠ y := fun e => h (eq_mul_inv_iff_mul_eq.mpr e)
    have he : ({x,y} : Finset G).image (x * y⁻¹ * ·) ∩ {x,y} = {x} := by
      ext z
      simp only [image_insert, image_singleton, inv_mul_cancel_right, mem_inter,
        mem_insert, mem_singleton]
      grind
    rw [he, card_singleton]

theorem OMA.partial_2 (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    goodCount G 1 0 = Fintype.card G := by
  classical
  have he : (univ : Finset (Finset G)).filter (fun A => IsGood A 1 0) =
      (univ : Finset G).powersetCard 1 := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨And.left, fun h => ⟨h, 1, by simpa using h⟩⟩
  unfold goodCount
  rw [he, card_powersetCard, card_univ, Nat.choose_one_right]

theorem OMA.partial_3 (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    goodCount G 2 1 * 2 =
      (univ.filter (fun g : G => g ≠ g⁻¹)).card * Fintype.card G := by
  classical
  let S := (univ : Finset (Finset G)).filter (fun A => IsGood A 2 1)
  let T := (univ : Finset G).filter (fun g => g ≠ g⁻¹)
  have hs : ∀ A, A ∈ S ↔ IsGood A 2 1 := by
    intro A
    exact mem_filter.trans (and_iff_right (mem_univ A))
  have ht : ∀ g, g ∈ T ↔ g ≠ g⁻¹ := by simp [T]
  have hmap : ∀ g y : G, IsGood {g*y,y} 2 1 ↔ g ≠ g⁻¹ := by
    intro g y
    rw [OMA.partial_1, mul_inv_cancel_right, mul_inv_rev, mul_inv_cancel_left]
  change S.card * 2 = T.card * Fintype.card G
  have hc : (S.sigma fun A => A).card = S.card * 2 := by
    rw [card_sigma]
    calc
      _ = ∑ _A ∈ S, 2 := sum_congr rfl fun A ha => ((hs A).mp ha).1
      _ = _ := by simp
  rw [← hc, ← card_univ, ← card_product]
  symm
  refine card_bij (fun p _ => ⟨{p.1 * p.2, p.2}, p.2⟩) ?_ ?_ ?_
  · rintro ⟨g,y⟩ hp
    exact mem_sigma.mpr ⟨(hs _).mpr ((hmap g y).mpr ((ht g).mp
      (mem_product.mp hp).1)), by simp⟩
  · rintro ⟨g,y⟩ hp ⟨k,z⟩ hq he
    have e : y = z := congrArg (fun p : Σ _ : Finset G, G => p.2) he
    subst z
    have ef : ({g*y,y} : Finset G) = {k*y,y} := congrArg Sigma.fst he
    have eg : g * y ≠ y := by
      intro h
      have h' : g = 1 := mul_right_cancel (h.trans (one_mul y).symm)
      exact (ht g).mp (mem_product.mp hp).1 (by simp [h'])
    have hm : g*y ∈ ({k*y,y} : Finset G) := ef ▸ mem_insert_self _ _
    have : g = k := mul_right_cancel ((mem_insert.mp hm).resolve_right
      (fun h => eg (mem_singleton.mp h)))
    subst k
    rfl
  · rintro ⟨A,y⟩ hy
    obtain ⟨ha, hy⟩ := mem_sigma.mp hy
    have hg := (hs A).mp ha
    obtain ⟨x,z,hxz,rfl⟩ := card_eq_two.mp hg.1
    have hw : ∃ w, ({x,z} : Finset G) = {w,y} := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨z, pair_comm _ _⟩
      · exact ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := hw
    refine ⟨(w*y⁻¹,y), mem_product.mpr ⟨(ht _).mpr ?_, mem_univ _⟩, ?_⟩
    · apply (hmap _ y).mp
      rw [inv_mul_cancel_right, ← hw]
      exact hg
    · simp [hw]

theorem OMA.partial_4
    (h : ∀ m i : ℕ, 1 ≤ m → i ≤ m → goodCount G m i = goodCount H m i)
    (hG : ∀ g : G, g * g = 1) : Nonempty (G ≃* H) := by
  classical
  have hc := h 1 0 le_rfl (by decide)
  rw [OMA.partial_2, OMA.partial_2] at hc
  have hi : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_right (hG g)
  have he := OMA.partial_3 G
  rw [h 2 1 (by decide) (by decide), OMA.partial_3] at he
  have hz : (univ.filter (fun g : H => g ≠ g⁻¹)).card = 0 := by
    have hzG : (univ.filter (fun g : G => g ≠ g⁻¹)) = ∅ := by
      ext g
      simp [hi g]
    rw [hzG, card_empty, zero_mul] at he
    exact (Nat.mul_eq_zero.mp he).resolve_right (Fintype.card_pos.ne')
  have hj : ∀ g : H, g⁻¹ = g := by
    intro g
    by_contra hn
    have hm : g ∈ (univ.filter (fun t : H => t ≠ t⁻¹)) :=
      mem_filter.mpr ⟨mem_univ g, fun e => hn e.symm⟩
    rw [card_eq_zero.mp hz] at hm
    exact notMem_empty _ hm
  let : CommGroup G := { ‹Group G› with
    mul_comm := fun x y => by simpa only [hi] using (mul_inv_rev x y) }
  let : CommGroup H := { ‹Group H› with
    mul_comm := fun x y => by simpa only [hj] using (mul_inv_rev x y) }
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (by
    intro x
    rw [two_nsmul]
    exact hG x.toMul)
  let : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule (by
    intro x
    rw [two_nsmul]
    exact (show x.toMul * x.toMul = 1 by
      simpa only [hj] using mul_inv_cancel x.toMul))
  have hd : Module.finrank (ZMod 2) (Additive G) =
      Module.finrank (ZMod 2) (Additive H) := by
    apply Nat.pow_right_injective (a := Fintype.card (ZMod 2)) (by simp)
    dsimp only
    rw [← Module.card_eq_pow_finrank, ← Module.card_eq_pow_finrank]
    simpa using hc
  let e := LinearEquiv.ofFinrankEq (R := ZMod 2) (Additive G) (Additive H) hd
  exact ⟨AddEquiv.toMultiplicative e.toAddEquiv⟩
