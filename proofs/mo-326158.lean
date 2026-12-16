import OMAStatements.S_mo_326158
import Mathlib

-- Problem: mo-326158
-- Upstream: https://mathoverflow.net/questions/326158
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux
open OMA.S_mo_326158

abbrev PT (K : Type) [Field K] := { S : Finset Kˣ // S.card = 2 }
abbrev CT (K : Type) [Field K] := { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 }

section A
variable {K : Type} [Field K]

theorem gext {g h : GL2 K} (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c)
    (hd : g.d = h.d) : g = h := by
  cases g; cases h
  simp only [GL2.mk.injEq]
  exact ⟨ha, hb, hc, hd⟩

theorem mul_a' (g h : GL2 K) : (g * h).a = g.a * h.a + g.b * h.c := rfl
theorem mul_b' (g h : GL2 K) : (g * h).b = g.a * h.b + g.b * h.d := rfl
theorem mul_c' (g h : GL2 K) : (g * h).c = g.c * h.a + g.d * h.c := rfl
theorem mul_d' (g h : GL2 K) : (g * h).d = g.c * h.b + g.d * h.d := rfl
theorem one_a' : (1 : GL2 K).a = 1 := rfl
theorem one_b' : (1 : GL2 K).b = 0 := rfl
theorem one_c' : (1 : GL2 K).c = 0 := rfl
theorem one_d' : (1 : GL2 K).d = 1 := rfl

theorem det_mul' (g h : GL2 K) : (g * h).det = g.det * h.det := by
  simp only [GL2.det, mul_a', mul_b', mul_c', mul_d']; ring

theorem det_one' : (1 : GL2 K).det = 1 := by
  simp only [GL2.det, one_a', one_b', one_c', one_d']; ring

theorem tr_mul_comm' (g h : GL2 K) : (g * h).tr = (h * g).tr := by
  simp only [GL2.tr, mul_a', mul_d']; ring

theorem tr_conj (h g : GL2 K) : (h * g * h⁻¹).tr = g.tr := by
  rw [tr_mul_comm', inv_mul_cancel_left]

theorem det_conj (h g : GL2 K) : (h * g * h⁻¹).det = g.det := by
  have h1 : h.det * (h⁻¹).det = 1 := by rw [← det_mul', mul_inv_cancel, det_one']
  rw [det_mul', det_mul']
  linear_combination g.det * h1

theorem scalar_td {g : GL2 K} (hs : GL2.IsScalar g) : g.tr = g.a + g.a ∧ g.det = g.a * g.a := by
  obtain ⟨hb, hc, had⟩ := hs
  refine ⟨?_, ?_⟩
  · simp only [GL2.tr, ← had]
  · simp only [GL2.det, hb, hc, ← had]; ring

theorem scalar_comm {g : GL2 K} (hs : GL2.IsScalar g) (h : GL2 K) : h * g = g * h := by
  obtain ⟨hb, hc, had⟩ := hs
  apply gext <;> simp only [mul_a', mul_b', mul_c', mul_d', hb, hc, had] <;> ring

theorem conj_fix {g : GL2 K} (hs : GL2.IsScalar g) (h : GL2 K) : h * g * h⁻¹ = g := by
  rw [scalar_comm hs h, mul_assoc, mul_inv_cancel, mul_one]

theorem scalar_conj_iff (h g : GL2 K) : GL2.IsScalar (h * g * h⁻¹) ↔ GL2.IsScalar g := by
  constructor
  · intro hs
    have e : g = h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ := by group
    rw [e, conj_fix hs h⁻¹]
    exact hs
  · intro hs
    rw [conj_fix hs h]
    exact hs

def cmp2 (t n : K) (hn : n ≠ 0) : GL2 K :=
  ⟨0, -n, 1, t, by intro h0; apply hn; linear_combination h0⟩

theorem exists_P (g : GL2 K) (hs : ¬ GL2.IsScalar g) :
    ∃ P : GL2 K, P * cmp2 g.tr g.det g.det_ne_zero = g * P := by
  by_cases hc : g.c = 0
  · by_cases hb : g.b = 0
    · have had : g.a ≠ g.d := fun h => hs ⟨hb, hc, h⟩
      refine ⟨⟨1, g.a + g.b, 1, g.c + g.d, ?_⟩, ?_⟩
      · intro h0; apply had; rw [hb, hc] at h0; linear_combination (-1 : K) * h0
      · apply gext <;> simp only [mul_a', mul_b', mul_c', mul_d', cmp2, GL2.tr, GL2.det] <;> ring
    · refine ⟨⟨0, g.b, 1, g.d, ?_⟩, ?_⟩
      · intro h0; apply hb; linear_combination (-1 : K) * h0
      · apply gext <;> simp only [mul_a', mul_b', mul_c', mul_d', cmp2, GL2.tr, GL2.det] <;> ring
  · refine ⟨⟨1, g.a, 0, g.c, ?_⟩, ?_⟩
    · intro h0; apply hc; linear_combination h0
    · apply gext <;> simp only [mul_a', mul_b', mul_c', mul_d', cmp2, GL2.tr, GL2.det] <;> ring

theorem conj_cmp (g : GL2 K) (hs : ¬ GL2.IsScalar g) :
    GL2.IsConj g (cmp2 g.tr g.det g.det_ne_zero) := by
  obtain ⟨P, hP⟩ := exists_P g hs
  refine ⟨P⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, ← hP, ← mul_assoc, inv_mul_cancel, one_mul]

theorem eq_of_dbl {r s : K} (h1 : r + r = s + s) (h2 : r * r = s * s) : r = s := by
  have h : (r - s) * (r - s) = 0 := by linear_combination h2 - s * h1
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h)

theorem eq_of_double {t n r r1 r2 : K} (h1 : t = r + r) (h2 : n = r * r) (h3 : t = r1 + r2)
    (h4 : n = r1 * r2) : r1 = r2 := by
  have e1 : r1 + r2 = r + r := h3.symm.trans h1
  have e2 : r1 * r2 = r * r := h4.symm.trans h2
  have h : (r1 - r2) * (r1 - r2) = 0 := by
    linear_combination (r1 + r2 + r + r) * e1 - 4 * e2
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h)

theorem conjCrit (g₁ g₂ : GL2 K) : GL2.IsConj g₁ g₂ ↔
    g₁.tr = g₂.tr ∧ g₁.det = g₂.det ∧ (GL2.IsScalar g₁ ↔ GL2.IsScalar g₂) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨(tr_conj h g₁).symm, (det_conj h g₁).symm, (scalar_conj_iff h g₁).symm⟩
  · rintro ⟨ht, hd, hsc⟩
    by_cases hs : GL2.IsScalar g₁
    · have hs2 := hsc.mp hs
      obtain ⟨t1, d1⟩ := scalar_td hs
      obtain ⟨t2, d2⟩ := scalar_td hs2
      have ha : g₁.a = g₂.a := eq_of_dbl (by rw [← t1, ← t2, ht]) (by rw [← d1, ← d2, hd])
      obtain ⟨hb1, hc1, had1⟩ := hs
      obtain ⟨hb2, hc2, had2⟩ := hs2
      refine ⟨1, ?_⟩
      rw [inv_one, mul_one, one_mul]
      exact gext ha (by rw [hb1, hb2]) (by rw [hc1, hc2]) (by rw [← had1, ← had2, ha])
    · have hs2 : ¬ GL2.IsScalar g₂ := fun h => hs (hsc.mpr h)
      have e : cmp2 g₁.tr g₁.det g₁.det_ne_zero = cmp2 g₂.tr g₂.det g₂.det_ne_zero :=
        gext rfl (by simp only [cmp2, hd]) rfl (by simp only [cmp2, ht])
      have c1 := conj_cmp g₁ hs
      have c2 := conj_cmp g₂ hs2
      rw [e] at c1
      exact (GL2.conjSetoid K).iseqv.trans c1 ((GL2.conjSetoid K).iseqv.symm c2)

theorem partitionX (g : GL2 K) :
    (GL2.IsScalar g ∨ GL2.IsJordan g ∨ GL2.IsSplitReg g ∨ GL2.IsElliptic g) ∧
    ¬ (GL2.IsScalar g ∧ GL2.IsJordan g) ∧
    ¬ (GL2.IsScalar g ∧ GL2.IsSplitReg g) ∧
    ¬ (GL2.IsScalar g ∧ GL2.IsElliptic g) ∧
    ¬ (GL2.IsJordan g ∧ GL2.IsSplitReg g) ∧
    ¬ (GL2.IsJordan g ∧ GL2.IsElliptic g) ∧
    ¬ (GL2.IsSplitReg g ∧ GL2.IsElliptic g) := by
  refine ⟨?_, fun ⟨hs, hj⟩ => hj.1 hs, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases he : GL2.IsElliptic g
    · exact Or.inr (Or.inr (Or.inr he))
    · simp only [GL2.IsElliptic, not_forall, ne_eq, not_not] at he
      obtain ⟨r, hr⟩ := he
      have hr' : r ^ 2 - g.tr * r + g.det = 0 := hr
      by_cases hrs : r = g.tr - r
      · by_cases hs : GL2.IsScalar g
        · exact Or.inl hs
        · exact Or.inr (Or.inl ⟨hs, r, by linear_combination (-1 : K) * hrs,
            by linear_combination hr' - r * hrs⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r, g.tr - r, hrs, by ring, by linear_combination hr'⟩))
  · rintro ⟨hs, r1, r2, hne, ht, hd⟩
    obtain ⟨t1, d1⟩ := scalar_td hs
    exact hne (eq_of_double t1 d1 ht hd)
  · rintro ⟨hs, he⟩
    obtain ⟨t1, d1⟩ := scalar_td hs
    exact he g.a (by show g.a ^ 2 - g.tr * g.a + g.det = 0; rw [t1, d1]; ring)
  · rintro ⟨⟨-, r, ht, hd⟩, r1, r2, hne, ht2, hd2⟩
    exact hne (eq_of_double ht hd ht2 hd2)
  · rintro ⟨⟨-, r, ht, hd⟩, he⟩
    exact he r (by show r ^ 2 - g.tr * r + g.det = 0; rw [ht, hd]; ring)
  · rintro ⟨⟨r1, r2, -, ht, hd⟩, he⟩
    exact he r1 (by show r1 ^ 2 - g.tr * r1 + g.det = 0; rw [ht, hd]; ring)

def Nf (g : GL2 K) (p : K × K) : K := p.1 ^ 2 + g.tr * p.1 * p.2 + g.det * p.2 ^ 2

def linM (g : GL2 K) (p : K × K) (hp : Nf g p ≠ 0) : GL2 K :=
  ⟨p.1 + p.2 * g.a, p.2 * g.b, p.2 * g.c, p.1 + p.2 * g.d, by
    intro h0; apply hp; simp only [Nf, GL2.tr, GL2.det]; linear_combination h0⟩

theorem linM_comm (g : GL2 K) (p : K × K) (hp : Nf g p ≠ 0) :
    linM g p hp * g = g * linM g p hp := by
  apply gext <;> simp only [mul_a', mul_b', mul_c', mul_d', linM] <;> ring

theorem linM_inj (g : GL2 K) (hs : ¬ GL2.IsScalar g) {p q : K × K} (hp : Nf g p ≠ 0)
    (hq : Nf g q ≠ 0) (h : linM g p hp = linM g q hq) : p = q := by
  have ha := congrArg GL2.a h
  have hb := congrArg GL2.b h
  have hc := congrArg GL2.c h
  have hd := congrArg GL2.d h
  simp only [linM] at ha hb hc hd
  have hy : p.2 = q.2 := by
    by_contra hne
    have hne' : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hne
    apply hs
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp (show (p.2 - q.2) * g.b = 0 by linear_combination hb)).resolve_left hne'
    · exact (mul_eq_zero.mp (show (p.2 - q.2) * g.c = 0 by linear_combination hc)).resolve_left hne'
    · have h5 := (mul_eq_zero.mp (show (p.2 - q.2) * (g.a - g.d) = 0 by
        linear_combination ha - hd)).resolve_left hne'
      exact sub_eq_zero.mp h5
  have hx : p.1 = q.1 := by linear_combination ha - g.a * hy
  exact Prod.ext hx hy

theorem linM_surj (g : GL2 K) (hs : ¬ GL2.IsScalar g) (h : GL2 K) (hh : h * g = g * h) :
    ∃ (p : K × K) (hp : Nf g p ≠ 0), linM g p hp = h := by
  have e1 := congrArg GL2.a hh
  have e2 := congrArg GL2.b hh
  have e3 := congrArg GL2.c hh
  have e4 := congrArg GL2.d hh
  simp only [mul_a', mul_b', mul_c', mul_d'] at e1 e2 e3 e4
  suffices H : ∃ x y : K, h.a = x + y * g.a ∧ h.b = y * g.b ∧ h.c = y * g.c ∧
      h.d = x + y * g.d by
    obtain ⟨x, y, ha, hb, hc, hd⟩ := H
    have hN : Nf g (x, y) ≠ 0 := by
      intro h0
      apply h.det_ne_zero
      simp only [Nf, GL2.tr, GL2.det] at h0
      rw [ha, hb, hc, hd]
      linear_combination h0
    exact ⟨(x, y), hN, gext ha.symm hb.symm hc.symm hd.symm⟩
  by_cases hc : g.c = 0
  · by_cases hb : g.b = 0
    · have had : g.a - g.d ≠ 0 := fun h0 => hs ⟨hb, hc, sub_eq_zero.mp h0⟩
      have hda : g.d - g.a ≠ 0 := fun h0 => had (by linear_combination (-1 : K) * h0)
      have hinv : (g.d - g.a) * (g.d - g.a)⁻¹ = 1 := mul_inv_cancel₀ hda
      have hhb : h.b = 0 := by
        have h5 : (g.a - g.d) * h.b = 0 := by rw [hb] at e2; linear_combination (-1 : K) * e2
        exact (mul_eq_zero.mp h5).resolve_left had
      have hhc : h.c = 0 := by
        have h5 : (g.a - g.d) * h.c = 0 := by rw [hc] at e3; linear_combination e3
        exact (mul_eq_zero.mp h5).resolve_left had
      refine ⟨h.a - (h.d - h.a) * (g.d - g.a)⁻¹ * g.a, (h.d - h.a) * (g.d - g.a)⁻¹, by ring,
        ?_, ?_, ?_⟩
      · rw [hb, hhb]; ring
      · rw [hc, hhc]; ring
      · linear_combination (h.a - h.d) * hinv
    · have hinv : g.b * g.b⁻¹ = 1 := mul_inv_cancel₀ hb
      have hhc : h.c = 0 := by
        have h5 : g.b * h.c = 0 := by rw [hc] at e1; linear_combination (-1 : K) * e1
        exact (mul_eq_zero.mp h5).resolve_left hb
      refine ⟨h.a - h.b * g.b⁻¹ * g.a, h.b * g.b⁻¹, by ring, ?_, ?_, ?_⟩
      · linear_combination (-h.b) * hinv
      · rw [hc, hhc]; ring
      · linear_combination (-g.b⁻¹) * e2 + (h.a - h.d) * hinv
  · have hinv : g.c * g.c⁻¹ = 1 := mul_inv_cancel₀ hc
    refine ⟨h.a - h.c * g.c⁻¹ * g.a, h.c * g.c⁻¹, by ring, ?_, ?_, ?_⟩
    · linear_combination g.c⁻¹ * e1 - h.b * hinv
    · linear_combination (-h.c) * hinv
    · linear_combination g.c⁻¹ * e3 + (h.a - h.d) * hinv

theorem card_cent [Fintype K] [DecidableEq K] (g : GL2 K) (hs : ¬ GL2.IsScalar g) :
    Fintype.card (GL2.centralizer g) = Fintype.card {p : K × K // Nf g p ≠ 0} := by
  symm
  refine Fintype.card_of_bijective
    (f := fun p => (⟨linM g p.1 p.2, linM_comm g p.1 p.2⟩ : GL2.centralizer g)) ⟨?_, ?_⟩
  · intro p q hpq
    exact Subtype.ext (linM_inj g hs p.2 q.2 (congrArg Subtype.val hpq))
  · intro y
    obtain ⟨p, hp, hpe⟩ := linM_surj g hs (Subtype.val y) (Subtype.property y)
    exact ⟨⟨p, hp⟩, Subtype.ext hpe⟩

theorem card_ne_zero_sub [Fintype K] [DecidableEq K] :
    Fintype.card {a : K // a ≠ 0} = Fintype.card K - 1 := by
  rw [← Fintype.card_units]; exact (Fintype.card_congr unitsEquivNeZero).symm

theorem card_true_sub [Fintype K] : Fintype.card {a : K // True} = Fintype.card K :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))

theorem card_jordan [Fintype K] [DecidableEq K] (g : GL2 K) (r : K) (ht : g.tr = r + r)
    (hd : g.det = r * r) :
    Fintype.card {p : K × K // Nf g p ≠ 0} = Fintype.card K * (Fintype.card K - 1) := by
  have hinj : Function.Injective (fun p : K × K => (p.1 + r * p.2, p.2)) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    simp only [Prod.mk.injEq, and_true]
    linear_combination h1
  have e : {p : K × K // Nf g p ≠ 0} ≃ {a : K // a ≠ 0} × {b : K // True} :=
    (Equiv.subtypeEquiv (q := fun p : K × K => p.1 ≠ 0 ∧ True)
      (Equiv.ofBijective _ hinj.bijective_of_finite) (by
        rintro ⟨x, y⟩
        simp only [Equiv.ofBijective_apply, Nf, ht, hd, and_true]
        constructor
        · intro h h0; apply h; linear_combination (x + r * y) * h0
        · intro h h0; apply h
          have h3 : (x + r * y) * (x + r * y) = 0 := by linear_combination h0
          exact mul_self_eq_zero.mp h3)).trans
      (Equiv.subtypeProdEquivProd (p := fun a : K => a ≠ 0) (q := fun _ : K => True))
  rw [Fintype.card_congr e, Fintype.card_prod, card_ne_zero_sub, card_true_sub, mul_comm]

theorem card_split [Fintype K] [DecidableEq K] (g : GL2 K) (r1 r2 : K) (hne : r1 ≠ r2)
    (ht : g.tr = r1 + r2) (hd : g.det = r1 * r2) :
    Fintype.card {p : K × K // Nf g p ≠ 0} = (Fintype.card K - 1) ^ 2 := by
  have hinj : Function.Injective (fun p : K × K => (p.1 + r1 * p.2, p.1 + r2 * p.2)) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hy : y = y' := by
      have h3 : (r1 - r2) * (y - y') = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne))
    subst hy
    simp only [Prod.mk.injEq, and_true]
    linear_combination h1
  have e : {p : K × K // Nf g p ≠ 0} ≃ {a : K // a ≠ 0} × {b : K // b ≠ 0} :=
    (Equiv.subtypeEquiv (q := fun p : K × K => p.1 ≠ 0 ∧ p.2 ≠ 0)
      (Equiv.ofBijective _ hinj.bijective_of_finite) (by
        rintro ⟨x, y⟩
        simp only [Equiv.ofBijective_apply, Nf, ht, hd]
        constructor
        · intro h
          exact ⟨fun h0 => h (by linear_combination (x + r2 * y) * h0),
            fun h0 => h (by linear_combination (x + r1 * y) * h0)⟩
        · rintro ⟨h1, h2⟩ h0
          exact mul_ne_zero h1 h2 (by linear_combination h0))).trans
      (Equiv.subtypeProdEquivProd (p := fun a : K => a ≠ 0) (q := fun b : K => b ≠ 0))
  rw [Fintype.card_congr e, Fintype.card_prod, card_ne_zero_sub, sq]

theorem card_ell [Fintype K] [DecidableEq K] (g : GL2 K) (he : GL2.IsElliptic g) :
    Fintype.card {p : K × K // Nf g p ≠ 0} = Fintype.card K ^ 2 - 1 := by
  have e : {p : K × K // Nf g p ≠ 0} ≃ {p : K × K // ¬ p = 0} := Equiv.subtypeEquivRight (by
    rintro ⟨x, y⟩
    constructor
    · intro h h0
      apply h
      rw [h0]
      simp only [Nf, Prod.fst_zero, Prod.snd_zero]
      ring
    · intro h h0
      apply h
      by_cases hy : y = 0
      · subst hy
        have hx : x * x = 0 := by simp only [Nf] at h0; linear_combination h0
        exact Prod.ext (mul_self_eq_zero.mp hx) rfl
      · exfalso
        apply he (-x * y⁻¹)
        have hinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
        simp only [Nf] at h0
        show (-x * y⁻¹) ^ 2 - g.tr * (-x * y⁻¹) + g.det = 0
        linear_combination y⁻¹ ^ 2 * h0 - (g.tr * x * y⁻¹ + g.det * (1 + y * y⁻¹)) * hinv)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_prod, sq]

noncomputable def toGL (K : Type) [Field K] : GL2 K ≃ Matrix.GeneralLinearGroup (Fin 2) K where
  toFun g := Matrix.GeneralLinearGroup.mkOfDetNeZero !![g.a, g.b; g.c, g.d]
    (by rw [Matrix.det_fin_two_of]; exact g.det_ne_zero)
  invFun M := ⟨(M : Matrix (Fin 2) (Fin 2) K) 0 0, (M : Matrix (Fin 2) (Fin 2) K) 0 1,
    (M : Matrix (Fin 2) (Fin 2) K) 1 0, (M : Matrix (Fin 2) (Fin 2) K) 1 1, by
      have h := ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit M)).ne_zero
      rwa [Matrix.det_fin_two] at h⟩
  left_inv g := by cases g; rfl
  right_inv M := Matrix.GeneralLinearGroup.ext (fun i j => by fin_cases i <;> fin_cases j <;> rfl)

theorem card_GL2 (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card (GL2 K) = Fintype.card K * (Fintype.card K - 1) ^ 2 * (Fintype.card K + 1) := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = m + 2 := ⟨Fintype.card K - 2, by omega⟩
  rw [← Nat.card_eq_fintype_card (α := GL2 K), Nat.card_congr (toGL K), Matrix.card_GL_field,
    Fin.prod_univ_two, hm]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  rw [Nat.sub_eq_of_eq_add (show (m + 2) ^ 2 = (m + 1) * (m + 3) + 1 by ring),
    Nat.sub_eq_of_eq_add (show (m + 2) ^ 2 = (m + 2) * (m + 1) + (m + 2) by ring),
    show m + 2 - 1 = m + 1 by omega]
  ring

end A

section B
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def chiM : Kˣ ⊕ (PT K ⊕ CT K) → K × Kˣ
  | Sum.inl r => ((r : K) + r, r * r)
  | Sum.inr (Sum.inl S) => (∑ s ∈ S.1, (s : K), ∏ s ∈ S.1, s)
  | Sum.inr (Sum.inr p) => p.1

def rootsF (p : K × Kˣ) : Finset K :=
  Finset.univ.filter (fun z => z ^ 2 - p.1 * z + (p.2 : K) = 0)

def famF (p : K × Kˣ) : GL2Family :=
  if (rootsF p).card = 2 then GL2Family.splitOrPrincipal
  else if (rootsF p).card = 1 then GL2Family.jordanOrSteinberg
  else GL2Family.ellipticOrCuspidal

def famX : Kˣ ⊕ (PT K ⊕ CT K) → GL2Family
  | Sum.inl _ => GL2Family.jordanOrSteinberg
  | Sum.inr (Sum.inl _) => GL2Family.splitOrPrincipal
  | Sum.inr (Sum.inr _) => GL2Family.ellipticOrCuspidal

theorem mem_rootsF (p : K × Kˣ) (z : K) :
    z ∈ rootsF p ↔ z ^ 2 - p.1 * z + (p.2 : K) = 0 := by
  unfold rootsF
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem roots_inl (r : Kˣ) :
    rootsF (chiM (Sum.inl r : Kˣ ⊕ (PT K ⊕ CT K))) = {(r : K)} := by
  ext z
  rw [mem_rootsF, Finset.mem_singleton]
  simp only [chiM, Units.val_mul]
  constructor
  · intro h
    have h2 : (z - r) * (z - r) = 0 := by linear_combination h
    exact sub_eq_zero.mp (mul_self_eq_zero.mp h2)
  · intro h; rw [h]; ring

theorem roots_pair (S : PT K) :
    rootsF (chiM (Sum.inr (Sum.inl S) : Kˣ ⊕ (PT K ⊕ CT K))) =
      S.1.map ⟨fun u : Kˣ => (u : K), Units.val_injective⟩ := by
  obtain ⟨S, hS⟩ := S
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
  ext z
  rw [mem_rootsF]
  simp only [chiM, Finset.sum_pair hxy, Finset.prod_pair hxy, Units.val_mul, Finset.map_insert,
    Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · intro h
    have h2 : (z - x) * (z - y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (sub_eq_zero.mp h3)
  · rintro (h | h) <;> rw [h] <;> ring

theorem roots_C (p : CT K) :
    rootsF (chiM (Sum.inr (Sum.inr p) : Kˣ ⊕ (PT K ⊕ CT K))) = ∅ := by
  ext z
  rw [mem_rootsF]
  constructor
  · intro h
    exact absurd h (p.2 z)
  · intro h
    simp at h

theorem famF_chi (x : Kˣ ⊕ (PT K ⊕ CT K)) : famF (chiM x) = famX x := by
  rcases x with r | S | p
  · simp only [famF, famX, roots_inl, Finset.card_singleton] <;> decide
  · simp only [famF, famX, roots_pair, Finset.card_map, S.2] <;> decide
  · simp only [famF, famX, roots_C, Finset.card_empty] <;> decide

theorem chiM_inj : Function.Injective (chiM (K := K)) := by
  intro x y h
  have hf : famX x = famX y := by rw [← famF_chi, ← famF_chi, h]
  have hr : rootsF (chiM x) = rootsF (chiM y) := by rw [h]
  rcases x with r | S | p <;> rcases y with s | T | q <;> simp only [famX, reduceCtorEq] at hf
  · rw [roots_inl, roots_inl, Finset.singleton_inj] at hr
    rw [Units.ext hr]
  · rw [roots_pair, roots_pair] at hr
    rw [Subtype.ext (Finset.map_injective _ hr)]
  · have hpq : p = q := Subtype.ext h
    rw [hpq]

theorem chiM_surj : Function.Surjective (chiM (K := K)) := by
  rintro ⟨t, n⟩
  by_cases hroot : ∃ z : K, z ^ 2 - t * z + (n : K) = 0
  · obtain ⟨z, hz⟩ := hroot
    have hzw : z * (t - z) = n := by linear_combination (-1 : K) * hz
    have hz0 : z ≠ 0 := by
      intro h0; apply n.ne_zero; rw [← hzw, h0, zero_mul]
    have hw0 : t - z ≠ 0 := by
      intro h0; apply n.ne_zero; rw [← hzw, h0, mul_zero]
    by_cases hzz : z = t - z
    · refine ⟨Sum.inl (Units.mk0 z hz0), ?_⟩
      simp only [chiM]
      refine Prod.ext ?_ (Units.ext ?_)
      · simp only [Units.val_mk0]; linear_combination hzz
      · simp only [Units.val_mul, Units.val_mk0]; linear_combination hzw + z * hzz
    · have hne : Units.mk0 z hz0 ≠ Units.mk0 (t - z) hw0 := by
        intro h0; apply hzz; exact congrArg Units.val h0
      refine ⟨Sum.inr (Sum.inl ⟨{Units.mk0 z hz0, Units.mk0 (t - z) hw0},
        Finset.card_pair_eq_two_iff.mpr hne⟩), ?_⟩
      simp only [chiM]
      refine Prod.ext ?_ (Units.ext ?_)
      · simp only [Finset.sum_pair hne, Units.val_mk0]; ring
      · simp only [Finset.prod_pair hne, Units.val_mul, Units.val_mk0]; exact hzw
  · exact ⟨Sum.inr (Sum.inr ⟨(t, n), fun r hr => hroot ⟨r, hr⟩⟩), rfl⟩

noncomputable def psiE (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    K × Kˣ ≃ Kˣ ⊕ (PT K ⊕ CT K) :=
  (Equiv.ofBijective chiM ⟨chiM_inj, chiM_surj⟩).symm

theorem famX_psi (p : K × Kˣ) : famX (psiE K p) = famF p := by
  rw [← famF_chi]
  congr 1
  exact Equiv.ofBijective_apply_symm_apply chiM ⟨chiM_inj, chiM_surj⟩ p

theorem scal_a_ne (g : GL2 K) (h : g.b = 0 ∧ g.c = 0 ∧ g.a = g.d) : g.a ≠ 0 := by
  intro h0
  apply g.det_ne_zero
  linear_combination g.d * h0 - g.c * h.1

def invt (g : GL2 K) : Kˣ ⊕ (K × Kˣ) :=
  if h : g.b = 0 ∧ g.c = 0 ∧ g.a = g.d then Sum.inl (Units.mk0 g.a (scal_a_ne g h))
  else Sum.inr (g.tr, Units.mk0 g.det g.det_ne_zero)

theorem invt_eq_iff (g₁ g₂ : GL2 K) : invt g₁ = invt g₂ ↔ GL2.IsConj g₁ g₂ := by
  rw [conjCrit]
  unfold invt
  by_cases h1 : g₁.b = 0 ∧ g₁.c = 0 ∧ g₁.a = g₁.d <;>
    by_cases h2 : g₂.b = 0 ∧ g₂.c = 0 ∧ g₂.a = g₂.d
  · rw [dif_pos h1, dif_pos h2]
    obtain ⟨t1, d1⟩ := scalar_td h1
    obtain ⟨t2, d2⟩ := scalar_td h2
    constructor
    · intro h
      have ha : g₁.a = g₂.a := congrArg (Sum.elim (fun u : Kˣ => (u : K)) (fun _ => (0 : K))) h
      exact ⟨by rw [t1, t2, ha], by rw [d1, d2, ha], iff_of_true h1 h2⟩
    · rintro ⟨ht, hd, -⟩
      have ha : g₁.a = g₂.a := eq_of_dbl (by rw [← t1, ← t2, ht]) (by rw [← d1, ← d2, hd])
      exact congrArg Sum.inl (Units.ext ha)
  · rw [dif_pos h1, dif_neg h2]
    exact ⟨fun h => by simp at h, fun ⟨_, _, h⟩ => absurd (h.mp h1) h2⟩
  · rw [dif_neg h1, dif_pos h2]
    exact ⟨fun h => by simp at h, fun ⟨_, _, h⟩ => absurd (h.mpr h2) h1⟩
  · rw [dif_neg h1, dif_neg h2]
    constructor
    · intro h
      have h' := Sum.inr.inj h
      exact ⟨congrArg Prod.fst h', congrArg (fun u : Kˣ => (u : K)) (congrArg Prod.snd h'),
        iff_of_false h1 h2⟩
    · rintro ⟨ht, hd, -⟩
      exact congrArg Sum.inr (Prod.ext ht (Units.ext hd))

theorem invt_surj : Function.Surjective (invt (K := K)) := by
  rintro (u | ⟨t, n⟩)
  · refine ⟨⟨u, 0, 0, u, by rw [mul_zero, sub_zero]; exact mul_ne_zero u.ne_zero u.ne_zero⟩, ?_⟩
    unfold invt
    split_ifs with h
    · exact congrArg Sum.inl (Units.ext rfl)
    · exact (h ⟨rfl, rfl, rfl⟩).elim
  · refine ⟨cmp2 t n n.ne_zero, ?_⟩
    unfold invt
    split_ifs with h
    · have h10 : (1 : K) = 0 := h.2.1
      exact (one_ne_zero h10).elim
    · exact congrArg Sum.inr (Prod.ext (zero_add t)
        (Units.ext (by show (0 : K) * t - -(n : K) * 1 = n; ring)))

def liftI : Quotient (GL2.conjSetoid K) → Kˣ ⊕ (K × Kˣ) :=
  Quotient.lift invt (fun a b h => (invt_eq_iff a b).mpr h)

theorem liftI_bij : Function.Bijective (liftI (K := K)) := by
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound ((invt_eq_iff a b).mp hxy)
  · intro y
    obtain ⟨g, hg⟩ := invt_surj y
    exact ⟨Quotient.mk _ g, hg⟩

noncomputable def Econj (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    GL2.ConjClass K ≃ IrrepParam K :=
  ((Equiv.ofBijective liftI liftI_bij).trans (Equiv.sumCongr (Equiv.refl Kˣ) (psiE K))).trans
    ((Equiv.sumAssoc Kˣ Kˣ (PT K ⊕ CT K)).symm.trans (irrepParamSumEquiv K).symm)

theorem Econj_fam (g : GL2 K) :
    irrepFamily (Econj K (Quotient.mk (GL2.conjSetoid K) g)) = g.family := by
  show irrepFamily ((irrepParamSumEquiv K).symm ((Equiv.sumAssoc Kˣ Kˣ (PT K ⊕ CT K)).symm
    (Equiv.sumCongr (Equiv.refl Kˣ) (psiE K) (invt g)))) = g.family
  by_cases h : g.b = 0 ∧ g.c = 0 ∧ g.a = g.d
  · have hi : invt g = Sum.inl (Units.mk0 g.a (scal_a_ne g h)) := by
      unfold invt; rw [dif_pos h]
    rw [hi]
    unfold GL2.family
    rw [if_pos h]
    rfl
  · have hi : invt g = Sum.inr (g.tr, Units.mk0 g.det g.det_ne_zero) := by
      unfold invt; rw [dif_neg h]
    have hfam : g.family = famF (g.tr, Units.mk0 g.det g.det_ne_zero) := by
      unfold GL2.family
      rw [if_neg h]
      rfl
    rw [hi, hfam, ← famX_psi]
    show irrepFamily ((irrepParamSumEquiv K).symm ((Equiv.sumAssoc Kˣ Kˣ (PT K ⊕ CT K)).symm
      (Sum.inr (psiE K (g.tr, Units.mk0 g.det g.det_ne_zero))))) =
      famX (psiE K (g.tr, Units.mk0 g.det g.det_ne_zero))
    generalize psiE K (g.tr, Units.mk0 g.det g.det_ne_zero) = x
    rcases x with r | S | p <;> rfl

theorem sum_irrep (F : IrrepParam K → ℕ) :
    ∑ ρ, F ρ = ((∑ a : Kˣ, F (IrrepParam.oneDim a)) + ∑ a : Kˣ, F (IrrepParam.steinberg a)) +
      ((∑ S : PT K, F (IrrepParam.principalSeries S)) + ∑ p : CT K, F (IrrepParam.cuspidal p)) := by
  rw [← Fintype.sum_equiv (irrepParamSumEquiv K).symm
    (fun y => F ((irrepParamSumEquiv K).symm y)) F (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] <;> rfl

theorem card_fam (f : GL2Family) : Fintype.card {ρ : IrrepParam K // irrepFamily ρ = f} =
    ∑ ρ : IrrepParam K, if irrepFamily ρ = f then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter]

theorem card_fam_scalar :
    Fintype.card {ρ : IrrepParam K // irrepFamily ρ = GL2Family.scalarOrOneDim} =
      Fintype.card Kˣ := by
  rw [card_fam, sum_irrep]; simp [irrepFamily]

theorem card_fam_jordan :
    Fintype.card {ρ : IrrepParam K // irrepFamily ρ = GL2Family.jordanOrSteinberg} =
      Fintype.card Kˣ := by
  rw [card_fam, sum_irrep]; simp [irrepFamily]

theorem card_fam_split :
    Fintype.card {ρ : IrrepParam K // irrepFamily ρ = GL2Family.splitOrPrincipal} =
      Fintype.card (PT K) := by
  rw [card_fam, sum_irrep]; simp [irrepFamily]

theorem card_fam_ell :
    Fintype.card {ρ : IrrepParam K // irrepFamily ρ = GL2Family.ellipticOrCuspidal} =
      Fintype.card (CT K) := by
  rw [card_fam, sum_irrep]; simp [irrepFamily]

theorem card_irrep : Fintype.card (IrrepParam K) =
    Fintype.card Kˣ + Fintype.card Kˣ + (Fintype.card (PT K) + Fintype.card (CT K)) := by
  rw [Fintype.card_congr (irrepParamSumEquiv K), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum]

end B
end OMA.Aux

open OMA.S_mo_326158 OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_326158.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _
    dsimp only
    exact ⟨card_GL2 K, partitionX, conjCrit⟩
  · intro K _ _ _ g
    dsimp only
    have hp := partitionX g
    refine ⟨fun hs => ?_, fun hj => ?_, fun hsp => ?_, fun he => ?_⟩
    · rw [← card_GL2 K]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun h => scalar_comm hs h))
    · obtain ⟨hns, r, ht, hd⟩ := hj
      rw [card_cent g hns, card_jordan g r ht hd]
    · have hns : ¬ GL2.IsScalar g := fun hs => hp.2.2.1 ⟨hs, hsp⟩
      obtain ⟨r1, r2, hne, ht, hd⟩ := hsp
      rw [card_cent g hns, card_split g r1 r2 hne ht hd]
    · have hns : ¬ GL2.IsScalar g := fun hs => hp.2.2.2.1 ⟨hs, he⟩
      rw [card_cent g hns, card_ell g he]
  · intro K _ _ _
    dsimp only
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = m + 2 := ⟨Fintype.card K - 2, by omega⟩
    have hU0 : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
    have hU : Fintype.card Kˣ = m + 1 := by omega
    have hP : 2 * Fintype.card (PT K) = (m + 1) * m := by
      have h2 : Fintype.card (PT K) = (Fintype.card Kˣ).choose 2 := Fintype.card_finset_len 2
      rw [h2, hU, Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd)
    have hsum : Fintype.card K * Fintype.card Kˣ =
        Fintype.card Kˣ + (Fintype.card (PT K) + Fintype.card (CT K)) := by
      rw [← Fintype.card_prod, Fintype.card_congr (psiE K), Fintype.card_sum, Fintype.card_sum]
    rw [hm, hU] at hsum
    have hrel : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    have hrel2 : (m + 2) ^ 2 = (m + 2) * (m + 1) + (m + 2) := by ring
    refine ⟨⟨Econj K, Econj_fam⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_fam_scalar]; omega
    · rw [card_fam_jordan]; omega
    · rw [card_fam_split, hm, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      omega
    · rw [card_fam_ell, hm, show m + 2 - 1 = m + 1 by omega]
      omega
    · rw [card_irrep, hm]
      omega
    · rw [sum_irrep]
      simp only [irrepDim, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [card_GL2 K, hU, hm, show m + 2 - 1 = m + 1 by omega]
      have hP' : (2 : ℤ) * (Fintype.card (PT K) : ℤ) = ((m : ℤ) + 1) * m := by exact_mod_cast hP
      have hs' : ((m : ℤ) + 2) * ((m : ℤ) + 1) =
          ((m : ℤ) + 1) + ((Fintype.card (PT K) : ℤ) + (Fintype.card (CT K) : ℤ)) := by
        exact_mod_cast hsum
      have key : ((m : ℤ) + 1) * 1 ^ 2 + ((m : ℤ) + 1) * ((m : ℤ) + 2) ^ 2 +
          ((Fintype.card (PT K) : ℤ) * ((m : ℤ) + 2 + 1) ^ 2 +
            (Fintype.card (CT K) : ℤ) * ((m : ℤ) + 1) ^ 2) =
          ((m : ℤ) + 2) * ((m : ℤ) + 1) ^ 2 * ((m : ℤ) + 2 + 1) := by
        linear_combination (2 * (m : ℤ) + 4) * hP' - ((m : ℤ) + 1) ^ 2 * hs'
      exact_mod_cast key
  · exact ⟨by decide, by decide, by decide⟩
