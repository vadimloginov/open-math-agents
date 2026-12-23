import OMAStatements.S_oeis_a351984
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- ID: oeis-a351984
-- UTC: 2026-12-23T19:39:13Z
-- SHA: cbf8c268afb7cc45ec801dee79dcc30208d3ed01
-- Model: GPT-6

open OMA.S_oeis_a351984 Matrix

theorem OMA.partial_1 {n : ℕ} (A : BinaryMatrix n) (p q : Equiv.Perm (Fin n)) :
    score (A.submatrix p q) = score A := by
  have he : realMatrix (A.submatrix p q) = (realMatrix A).submatrix p q := rfl
  unfold score
  rw [he, Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_apply]
  refine Eq.trans ?_ (Equiv.sum_comp q (fun i => ∑ j : Fin n, ((realMatrix A)⁻¹ i j)^2))
  exact Finset.sum_congr rfl fun i _ =>
    Equiv.sum_comp p (fun j => ((realMatrix A)⁻¹ (q i) j)^2)

theorem OMA.partial_2 {n : ℕ} {A : BinaryMatrix n} (h : Maximizer A)
    (p q : Equiv.Perm (Fin n)) (hs : ∀ i j, A (p i) (q j) = A (p j) (q i)) :
    Maximizer (A.submatrix p q) := by
  refine ⟨⟨hs, ?_⟩, fun B hb => ?_⟩
  · have he : realMatrix (A.submatrix p q) = (realMatrix A).submatrix p q := rfl
    rw [he, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_submatrix_equiv,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact h.1.2
  · rw [OMA.partial_1]
    exact h.2 B hb

/- Count pairs of permutations in two ways. A symmetric relabelling
is a simultaneous permutation after twisting the columns. Each
resulting labelled matrix has one fibre of size |Aut|. -/
theorem OMA.partial_3 {n : ℕ} (A : BinaryMatrix n) :
    let G := Equiv.Perm (Fin n)
    let T := {t : G // ∀ i j, A i (t j) = A j (t i)}
    let H := {s : G × G // ∀ i j, A (s.1 i) (s.2 j) = A i j}
    let O := {B : BinaryMatrix n // (∀ i j, B i j = B j i) ∧
      ∃ p q : G, ∀ i j, A (p i) (q j) = B i j}
    Nat.factorial n * Nat.card T = Nat.card O * Nat.card H := by
  classical
  intro G T H O
  let D := {s : G × G // ∀ i j, A (s.1 i) (s.2 j) = A (s.1 j) (s.2 i)}
  let e : G × T ≃ D := {
    toFun := fun ⟨p,t⟩ => ⟨(p,p.trans t.val), fun i j => t.property (p i) (p j)⟩
    invFun := fun s => (s.val.1, ⟨s.val.1.symm.trans s.val.2, by
      intro i j
      have h := s.property (s.val.1.symm i) (s.val.1.symm j)
      rw [s.val.1.apply_symm_apply, s.val.1.apply_symm_apply] at h
      exact h⟩)
    left_inv := by
      rintro ⟨p,t⟩
      refine Prod.ext rfl ?_
      apply Subtype.ext
      ext i
      simp
    right_inv := by
      intro s
      apply Subtype.ext
      refine Prod.ext rfl ?_
      ext i
      simp }
  let B : D → O := fun s => ⟨A.submatrix s.val.1 s.val.2,
    s.property, s.val.1, s.val.2, fun _ _ => rfl⟩
  choose p q hp using fun b : O => b.property.2
  let f : D → O × H := fun s =>
    (B s, ⟨((p (B s)).symm.trans s.val.1, (q (B s)).symm.trans s.val.2), by
      intro i j
      change (B s).val ((p (B s)).symm i) ((q (B s)).symm j) = _
      rw [← hp, (p (B s)).apply_symm_apply, (q (B s)).apply_symm_apply]⟩)
  let g : O × H → D := fun ⟨b,h⟩ =>
    ⟨((p b).trans h.val.1, (q b).trans h.val.2), by
      intro i j
      exact (h.property (p b i) (q b j)).trans ((hp b i j).trans
        ((b.property.1 i j).trans (((h.property (p b j) (q b i)).trans (hp b j i)).symm)))⟩
  have gf : Function.LeftInverse g f := by
    intro s
    apply Subtype.ext
    apply Prod.ext <;> ext i <;> simp [g,f]
  have fg : Function.RightInverse g f := by
    rintro ⟨b,h⟩
    have hb : B (g (b,h)) = b := by
      apply Subtype.ext
      ext i j
      exact (h.property (p b i) (q b j)).trans (hp b i j)
    apply Prod.ext hb
    apply Subtype.ext
    apply Prod.ext <;> ext i <;> simp only [f,hb] <;> simp [g]
  have hc := Nat.card_congr (e.trans (⟨f,g,gf,fg⟩ : D ≃ O × H))
  rw [Nat.card_prod, Nat.card_prod, show Nat.card G = n.factorial by
    simp [G, Nat.card_eq_fintype_card, Fintype.card_perm]] at hc
  exact hc

theorem OMA.partial_4 {n : ℕ} (A : BinaryMatrix n) (ha : ∀ i j, A i j = A j i) :
    let G := Equiv.Perm (Fin n)
    let O := {B : BinaryMatrix n // (∀ i j, B i j = B j i) ∧
      ∃ p q : G, ∀ i j, A (p i) (q j) = B i j}
    Nat.card O ≤ Nat.factorial n ∧
      (Nat.card O = Nat.factorial n ↔
        ∀ p q : G, (∀ i j, A (p i) (q j) = A i j) → p = q.symm) := by
  classical
  intro G O
  let T := {t : G // ∀ i j, A i (t j) = A j (t i)}
  let H := {s : G × G // ∀ i j, A (s.1 i) (s.2 j) = A i j}
  let _ : Nonempty H := ⟨⟨(Equiv.refl _,Equiv.refl _),fun _ _ => rfl⟩⟩
  let f : T → H := fun t => ⟨(t.val.symm,t.val),by
    intro i j
    have e := t.property (t.val.symm i) j
    rw [t.val.apply_symm_apply, ha j i] at e
    exact e⟩
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : H => z.val.2) h)
  have hc : n.factorial * Nat.card T = Nat.card O * Nat.card H := OMA.partial_3 A
  have pos : 0 < Nat.card H := Nat.card_pos
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    rw [← hc]
    exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f inj)
  constructor
  · intro he p q hp
    rw [he] at hc
    have eq := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) hc
    obtain ⟨e⟩ := Finite.card_eq.mp eq
    obtain ⟨t,ht⟩ := (Finite.injective_iff_surjective_of_equiv e).mp inj ⟨(p,q),hp⟩
    exact (congrArg (fun z : H => z.val.1) ht).symm.trans
      (congrArg (fun z : H => z.val.2.symm) ht)
  · intro hall
    have surj : Function.Surjective f := by
      intro h
      have hh := h.property
      have e := hall _ _ hh
      rw [e] at hh
      have ht : ∀ i j, A i (h.val.2 j) = A j (h.val.2 i) := by
        intro i j
        have hx := hh (h.val.2 i) j
        rw [h.val.2.symm_apply_apply, ha (h.val.2 i) j] at hx
        exact hx
      exact ⟨⟨h.val.2,ht⟩, Subtype.ext (Prod.ext e.symm rfl)⟩
    rw [Nat.card_eq_of_bijective f ⟨inj,surj⟩] at hc
    exact Nat.eq_of_mul_eq_mul_right pos hc.symm

/- If all maximizers are related by independent row and column
permutations, the factorial question is precisely the following
condition on the stabilizer. Neither the single orbit hypothesis nor
the stabilizer condition has been established in general. -/
theorem OMA.partial_5 {n : ℕ} (A : BinaryMatrix n) (ha : Maximizer A)
    (single : ∀ B : BinaryMatrix n, Maximizer B →
      ∃ p q : Equiv.Perm (Fin n), ∀ i j, A (p i) (q j) = B i j) :
    Nat.card {B : BinaryMatrix n // Maximizer B} = n.factorial ↔
      ∀ p q : Equiv.Perm (Fin n), (∀ i j, A (p i) (q j) = A i j) → p = q.symm := by
  have he (B : BinaryMatrix n) : Maximizer B ↔ (∀ i j, B i j = B j i) ∧
      ∃ p q : Equiv.Perm (Fin n), ∀ i j, A (p i) (q j) = B i j := by
    refine ⟨fun h => ⟨h.1.1,single B h⟩, ?_⟩
    rintro ⟨hb,p,q,hpq⟩
    have e : A.submatrix p q = B := Matrix.ext hpq
    rw [← e]
    exact OMA.partial_2 ha p q (fun i j => by rw [hpq,hpq,hb])
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact (OMA.partial_4 A ha.1.1).2

/- Exact integer test for comparing a score with an integral bound. -/
theorem OMA.partial_6 {n : ℕ} (A : BinaryMatrix n) (t : ℤ) :
    let M : Matrix (Fin n) (Fin n) ℤ := fun i j => if A i j then 1 else 0
    let s := ∑ i, ∑ j, (M.adjugate i j)^2
    ((realMatrix A).det ≠ 0 ↔ M.det ≠ 0) ∧
    (M.det ≠ 0 →
      (score A ≤ t ↔ s ≤ t*M.det^2) ∧ (score A = t ↔ s = t*M.det^2)) := by
  intro M s
  let f := Int.castRingHom ℝ
  have he : realMatrix A = f.mapMatrix M := by
    ext i j
    change (if A i j then (1:ℝ) else 0) = ((M i j : ℤ) : ℝ)
    simp [M]
  have hd : (realMatrix A).det = (M.det : ℝ) := by
    rw [he, ← RingHom.map_det]; rfl
  have ha (i j : Fin n) : (realMatrix A).adjugate i j = (M.adjugate i j : ℝ) := by
    rw [he, ← RingHom.map_adjugate]; rfl
  constructor
  · rw [hd]; norm_cast
  intro hn
  have hs : score A = (s : ℝ) / (M.det : ℝ)^2 := by
    unfold score s
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hd]
    simp only [Matrix.smul_apply, smul_eq_mul, ha, mul_pow, inv_pow, ← Finset.mul_sum]
    push_cast
    rw [div_eq_inv_mul]
  have hpos : (0:ℝ) < (M.det : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
  rw [hs, div_le_iff₀ hpos, div_eq_iff hpos.ne']
  norm_cast

set_option maxHeartbeats 800000 in
theorem OMA.partial_7 :
    Nat.card {A : BinaryMatrix 3 // Maximizer A} = Nat.factorial 3 := by
  let X := Bool × Bool × Bool × Bool × Bool × Bool
  let B : X → BinaryMatrix 3 := fun ⟨a,b,c,d,e,f⟩ => !![a,b,c;b,d,e;c,e,f]
  let I := fun b : Bool => if b then (1:ℤ) else 0
  let D : X → ℤ := fun ⟨a,b,c,d,e,f⟩ =>
    I a * I d * I f - I a * I e * I e - I b * I b * I f + I b * I e * I c +
      I c * I b * I e - I c * I d * I c
  let S : X → ℤ := fun ⟨a,b,c,d,e,f⟩ =>
    ((I d*I f-I e*I e)^2 + (-(I b*I f)+I c*I e)^2 + (I b*I e-I c*I d)^2) +
    ((-(I b*I f)+I e*I c)^2 + (I a*I f-I c*I c)^2 + (-(I a*I e)+I c*I b)^2) +
    ((I b*I e-I d*I c)^2 + (-(I a*I e)+I b*I c)^2 + (I a*I d-I b*I b)^2)
  let W := fun x => D x ≠ 0 ∧ S x = 7 * D x ^ 2
  have bound : ∀ x : X, D x ≠ 0 → S x ≤ 7 * D x ^ 2 := by decide +kernel
  have card : Nat.card {x : X // W x} = Nat.factorial 3 := by
    unfold W
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have sym (x : X) : ∀ i j, B x i j = B x j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  let read : BinaryMatrix 3 → X := fun A => (A 0 0, A 0 1, A 0 2, A 1 1, A 1 2, A 2 2)
  have readB (x : X) : read (B x) = x := rfl
  have rep (A : BinaryMatrix 3) (ha : Admissible A) : B (read A) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact ha.1 _ _
  have check (x : X) : (Admissible (B x) ↔ D x ≠ 0) ∧
      (D x ≠ 0 → (score (B x) ≤ 7 ↔ S x ≤ 7 * D x ^ 2) ∧
        (score (B x) = 7 ↔ S x = 7 * D x ^ 2)) := by
    let M : Matrix (Fin 3) (Fin 3) ℤ := fun i j => I (B x i j)
    have hd : D x = M.det := by rw [Matrix.det_fin_three]; rfl
    have hs : S x = ∑ i, ∑ j, (M.adjugate i j)^2 := by
      rw [Matrix.adjugate_fin_three]
      simp only [Fin.sum_univ_three]
      rfl
    unfold Admissible
    rw [and_iff_right (sym x), hd, hs]
    simpa only [Int.cast_ofNat] using OMA.partial_6 (B x) 7
  have upper (A : BinaryMatrix 3) (ha : Admissible A) : score A ≤ 7 := by
    have h := (check (read A)).1.mp (by rwa [rep A ha])
    rw [← rep A ha]
    exact ((check (read A)).2 h).1.mpr (bound (read A) h)
  have good (x : X) (hx : W x) : Admissible (B x) ∧ score (B x) = 7 :=
    ⟨(check x).1.mpr hx.1, ((check x).2 hx.1).2.mpr hx.2⟩
  let f : {x : X // W x} → {A : BinaryMatrix 3 // Maximizer A} :=
    fun x => ⟨B x.val,(good _ x.property).1,fun A ha => by
      rw [(good _ x.property).2]; exact upper A ha⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun z => read z.val) h)
    · intro A
      obtain ⟨w⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {x : X // W x} by rw [card]; decide)).1
      have hw := good _ w.property
      have eq := le_antisymm (upper _ A.property.1) (hw.2 ▸ A.property.2 _ hw.1)
      have e := rep A.val A.property.1
      have h := (check (read A.val)).1.mp (by rw [e]; exact A.property.1)
      exact ⟨⟨read A.val, h, ((check (read A.val)).2 h).2.mp (by rw [e]; exact eq)⟩, Subtype.ext e⟩
  exact (Nat.card_eq_of_bijective f bij).symm.trans card
