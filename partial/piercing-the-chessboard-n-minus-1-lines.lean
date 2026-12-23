import OMAStatements.S_piercing_the_chessboard_n_minus_1_lines
import Mathlib
-- ID: piercing-the-chessboard-n-minus-1-lines
-- UTC: 2026-12-23T22:00:06Z
-- SHA: 3b59a993030c868daa31022fba33227f670e02a1
-- Model: GPT-6
open OMA.S_piercing_the_chessboard_n_minus_1_lines

-- The upper bound from Ambrus, Bárány, Frankl and Varga, with explicit coefficients.
set_option maxHeartbeats 2400000 in
theorem OMA.partial_1 (n : ℕ) (hn : 3 ≤ n) : ∃ L, PiercesBoard n L ∧ L.card ≤ n - 1 := by
  classical
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  let f (x : ℝ) := -1 + (x - 1/2) * (2 / (n : ℝ))
  have inside (i : ℕ) (u : ℝ) (hu : |u| < 1/2) :
      f (i + u) ∈ interior (Set.Icc (-1 + ((i : ℝ) - 1) * (2 / (n : ℝ))) (-1 + (i : ℝ) * (2 / (n : ℝ)))) := by
    rw [interior_Icc]
    have h := abs_lt.mp hu
    have d : 0 < 2 / (n : ℝ) := by positivity
    exact ⟨add_lt_add_right (mul_lt_mul_of_pos_right (by linarith : (i : ℝ) - 1 < i + u - 1/2) d) _,
      add_lt_add_right (mul_lt_mul_of_pos_right (by linarith : (i : ℝ) + u - 1/2 < i) d) _⟩
  let lineOf (a b c : ℝ) := AffineSubspace.mk' (f 0, f (c/b))
    (Submodule.span ℝ {(b, -a)})
  have valid (a b c : ℝ) (hb : 0 < b) : IsLine (lineOf a b c) := by
    unfold IsLine lineOf
    rw [AffineSubspace.direction_mk']
    apply finrank_span_singleton
    intro e
    exact hb.ne' (congrArg Prod.fst e)
  have pierce (a b c : ℝ) (hb : 0 < b) (i j : ℕ) (x y : ℝ)
      (hx : |x| < 1/2) (hy : |y| < 1/2)
      (he : a * (i + x) + b * (j + y) = c) :
      Pierces (lineOf a b c) (cell n i j) := by
    refine ⟨(f (i+x), f (j+y)), ?_, ?_⟩
    · change _ ∈ lineOf a b c
      unfold lineOf
      rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
      refine ⟨(i+x) * (2 / (n : ℝ)) / b, ?_⟩
      ext <;> simp [f] <;> field_simp <;> first | ring1 | linear_combination -2 * he
    · rw [cell, interior_prod_eq]
      exact ⟨inside i x hx, inside j y hy⟩
  let c (k : ℕ) : ℤ := (4*(n:ℤ)+1)*k - 2*n*((n:ℤ)-1) + 1
  let diag (k : ℕ) := lineOf (-2*n) (2*n+1) (c k)
  let cross := lineOf (n+1) ((n:ℝ)-1) ((n:ℝ)*(n+1))
  let T := Finset.Icc 1 (n-2)
  let B := insert cross (T.image diag)
  have size : B.card ≤ n-1 := by
    have := Finset.card_insert_le cross (T.image diag)
    have h := Finset.card_image_le (s := T) (f := diag)
    have ht : T.card = n-2 := by simp [T, Nat.card_Icc]
    unfold B
    omega
  refine ⟨B, ?_, size⟩
  constructor
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact valid _ _ _ (by linarith)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hl
    exact valid _ _ _ (by positivity)
  intro i hi j hj
  rw [Finset.mem_Icc] at hi hj
  by_cases edge : (j = 1 ∧ n ≤ i+1) ∨ (j = n ∧ i ≤ 2)
  · refine ⟨cross, Finset.mem_insert_self _ _, ?_⟩
    let r : ℝ := n*(n+1:ℝ) - ((n+1:ℝ)*i + ((n:ℝ)-1)*j)
    have bound : |r| < (n : ℝ) := by
      unfold r
      rcases edge with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · have d : i = n ∨ i+1 = n := by omega
        rcases d with d|d
        · rw [d]; push_cast; rw [abs_lt]; constructor <;> nlinarith
        · have e' : (i:ℝ)+1 = n := by exact_mod_cast d
          push_cast; rw [abs_lt]; constructor <;> nlinarith
      · have d : i = 1 ∨ i = 2 := by omega
        rcases d with rfl|rfl <;> push_cast <;> rw [abs_lt] <;> constructor <;> nlinarith
    have h : |r / (2*n)| < 1/2 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*n), div_lt_iff₀ (by positivity)]
      linarith
    apply pierce _ _ _ (by linarith) i j _ _ h h
    unfold r
    field_simp
    ring
  let d : ℤ := (2*(n:ℤ)+1)*j - 2*n*i
  have lo : c 1 - 2*n ≤ d := by
    unfold c d
    rcases (show 2 ≤ j ∨ i+2 ≤ n by omega) with e|e <;> push_cast <;> nlinarith
  have hi' : d ≤ c (n-2) + 2*n := by
    unfold c d
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    rcases (show j+1 ≤ n ∨ 3 ≤ i by omega) with e|e <;> push_cast <;> nlinarith
  have ex : ∃ k : ℕ, 1 ≤ k ∧ d ≤ c k + 2*n := ⟨n-2, by omega, hi'⟩
  let k := Nat.find ex
  have hk : 1 ≤ k ∧ d ≤ c k + 2*n := Nat.find_spec ex
  have hk' : k ≤ n-2 := Nat.find_min' ex ⟨by omega, hi'⟩
  have low : c k - 2*n ≤ d := by
    by_cases h : k = 1
    · rwa [h]
    have hm : ¬ (1 ≤ k-1 ∧ d ≤ c (k-1) + 2*n) := Nat.find_min ex (show k-1 < k by omega)
    have step : c k = c (k-1) + 4*n + 1 := by
      unfold c
      rw [Nat.cast_sub hk.1]
      push_cast
      ring
    omega
  refine ⟨diag k, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk.1,hk'⟩, rfl⟩), ?_⟩
  have bd : |(d:ℝ) - c k| ≤ 2*n := by
    have hh : |d - c k| ≤ 2*(n:ℤ) := by rw [abs_le]; omega
    exact_mod_cast hh
  have h : |((d:ℝ) - c k) / (4*n+1)| < 1/2 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4*n+1), div_lt_iff₀ (by positivity)]
    linarith
  apply pierce _ _ _ (by positivity) i j _ (-(((d:ℝ) - c k) / (4*n+1))) h (by rwa [abs_neg])
  unfold d
  push_cast
  field_simp
  ring

-- After removing the four corner triangles, both diagonal indices have a shorter range.
set_option maxHeartbeats 1500000 in
theorem OMA.partial_2 (n t : ℕ) (hn : 3 ≤ n)
    (L : Finset (AffineSubspace ℝ (ℝ × ℝ))) (h : PiercesBoard n L) :
    let I := Finset.Icc 1 n
    let J := Finset.Icc (2+t) (2*n-t)
    ((I ×ˢ I).filter fun z => z.1 + z.2 ∈ J ∧ z.1 + (n+1-z.2) ∈ J).card ≤
      L.card * (2*n-1-2*t) := by
  classical
  intro I J
  let S := (I ×ˢ I).filter fun z => z.1 + z.2 ∈ J ∧ z.1 + (n+1-z.2) ∈ J
  let hit (l : AffineSubspace ℝ (ℝ × ℝ)) := S.filter fun z => Pierces l (cell n z.1 z.2)
  have incl : S ⊆ L.biUnion hit := by
    intro z hz
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    obtain ⟨l,hl,hp⟩ := h.2 _ hi _ hj
    exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_filter.mpr ⟨hz,hp⟩⟩
  refine (Finset.card_le_card incl).trans (Finset.card_biUnion_le.trans ?_)
  rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨v, _, spans⟩ := finrank_eq_one_iff'.mp (show Module.finrank ℝ l.direction = 1 from h.1 l hl)
  let r := v.val.1 * v.val.2
  let key (z : ℕ × ℕ) := if 0 ≤ r then z.1 + z.2 else z.1 + (n+1-z.2)
  have jc : J.card = 2*n-1-2*t := by unfold J; rw [Nat.card_Icc]; omega
  rw [← jc]
  apply Finset.card_le_card_of_injOn key
  · intro z hz
    have m := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    unfold key
    split
    · exact m.1
    · exact m.2
  intro z hz w hw eq
  obtain ⟨hz',x,hx,cx⟩ := Finset.mem_filter.mp hz
  obtain ⟨hw',y,hy,cy⟩ := Finset.mem_filter.mp hw
  have iz := (Finset.mem_product.mp (Finset.mem_filter.mp hz').1).2
  have iw := (Finset.mem_product.mp (Finset.mem_filter.mp hw').1).2
  simp only [I, Finset.mem_Icc] at iz iw
  rw [cell, interior_prod_eq, interior_Icc, interior_Icc] at cx cy
  have sep (i j : ℕ) (u w : ℝ)
      (hu : u ∈ Set.Ioo (-1 + ((i:ℝ)-1)*(2/n)) (-1 + (i:ℝ)*(2/n)))
      (hw : w ∈ Set.Ioo (-1 + ((j:ℝ)-1)*(2/n)) (-1 + (j:ℝ)*(2/n)))
      (e : i < j) : u < w := by
    have a : (i:ℝ)+1 ≤ j := by exact_mod_cast e
    exact lt_trans hu.2 (lt_of_le_of_lt (by gcongr; linarith) hw.1)
  obtain ⟨a,ha⟩ := spans ⟨x -ᵥ y, AffineSubspace.vsub_mem_direction hx hy⟩
  have he : a • v.val = x - y := congrArg Subtype.val ha
  have prod : (x.1-y.1)*(x.2-y.2) = a^2*r := by
    have e1 : a*v.val.1 = x.1-y.1 := congrArg Prod.fst he
    have e2 : a*v.val.2 = x.2-y.2 := congrArg Prod.snd he
    rw [← e1, ← e2]
    unfold r
    ring
  unfold key at eq
  by_cases hr : 0 ≤ r
  · simp only [if_pos hr] at eq
    have hp := prod.symm ▸ mul_nonneg (sq_nonneg a) hr
    rcases lt_trichotomy z.1 w.1 with e|e|e
    · exact False.elim ((mul_neg_of_neg_of_pos (sub_neg.mpr (sep _ _ _ _ cx.1 cy.1 e))
        (sub_pos.mpr (sep _ _ _ _ cy.2 cx.2 (by omega)))).not_ge hp)
    · exact Prod.ext e (by omega)
    · exact False.elim ((mul_neg_of_pos_of_neg (sub_pos.mpr (sep _ _ _ _ cy.1 cx.1 e))
        (sub_neg.mpr (sep _ _ _ _ cx.2 cy.2 (by omega)))).not_ge hp)
  · simp only [if_neg hr] at eq
    have hp := prod.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (le_of_not_ge hr)
    rcases lt_trichotomy z.1 w.1 with e|e|e
    · exact False.elim ((mul_pos_of_neg_of_neg (sub_neg.mpr (sep _ _ _ _ cx.1 cy.1 e))
        (sub_neg.mpr (sep _ _ _ _ cx.2 cy.2 (by omega)))).not_ge hp)
    · exact Prod.ext e (by omega)
    · exact False.elim ((mul_pos (sub_pos.mpr (sep _ _ _ _ cy.1 cx.1 e))
        (sub_pos.mpr (sep _ _ _ _ cy.2 cx.2 (by omega)))).not_ge hp)

-- The missing step is the sharp lower bound for arbitrary slopes when n ≥ 5.
theorem OMA.partial_3 :
    (∀ n : ℕ, 3 ≤ n → p n = n - 1) ↔
      ∀ n : ℕ, 5 ≤ n → ∀ L, PiercesBoard n L → n - 1 ≤ L.card := by
  constructor
  · intro h n hn L hL
    rw [← h n (by omega)]
    exact Nat.sInf_le (show L.card ∈ {m : ℕ | ∃ B, PiercesBoard n B ∧ B.card = m} from
      ⟨L,hL,rfl⟩)
  intro h n hn
  obtain ⟨B,hB,sz⟩ := OMA.partial_1 n hn
  let S := {m : ℕ | ∃ L, PiercesBoard n L ∧ L.card = m}
  have mem : B.card ∈ S := ⟨B,hB,rfl⟩
  apply le_antisymm ((Nat.sInf_le mem).trans sz)
  obtain ⟨L,hl,e⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,mem⟩)
  change n-1 ≤ sInf S
  rw [← e]
  by_cases hn' : 5 ≤ n
  · exact h n hn' L hl
  have b := OMA.partial_2 n 0 hn L hl
  interval_cases n
  · change 9 ≤ L.card * 5 at b
    omega
  · change 16 ≤ L.card * 7 at b
    omega
