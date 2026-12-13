import OMAStatements.S_mo_176033
import Mathlib

-- Problem: mo-176033
-- Upstream: https://mathoverflow.net/questions/176033
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_176033
open OMA.S_mo_176033 Matrix
variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

lemma scale {c : ℝ} (hc : 0 < c) (h : IsPosDef A) : IsPosDef (c • A) := by
  refine ⟨by rw [transpose_smul, h.1], fun x hx => ?_⟩
  simpa [quadForm, smul_mulVec, dotProduct_smul] using mul_pos hc (h.2 x hx)

lemma plus (h : IsPosDef A) (g : IsPosDef B) : IsPosDef (A + B) := by
  refine ⟨by rw [transpose_add, h.1, g.1], fun x hx => ?_⟩
  simpa [quadForm, add_mulVec, dotProduct_add] using add_pos (h.2 x hx) (g.2 x hx)

lemma act (U : Matrix (Fin n) (Fin n) ℤ) (h : IsPosDef A)
    (hu : U.det = 1 ∨ U.det = -1) :
    IsPosDef (congrAct A U) ∧ (congrAct A U).det = A.det := by
  let V : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast
  have d : V.det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  have u : IsUnit V := by
    rw [isUnit_iff_isUnit_det, d]
    rcases hu with e|e <;> simp [e]
  change IsPosDef (Vᵀ * A * V) ∧ _
  refine ⟨⟨by simp [transpose_mul, h.1, Matrix.mul_assoc], fun x hx => ?_⟩, ?_⟩
  · rw [quadForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact h.2 _ (fun e => hx (mulVec_injective_of_isUnit u (e.trans (mulVec_zero V).symm)))
  · change (Vᵀ * A * V).det = _
    rw [det_mul, det_mul, det_transpose, d]
    rcases hu with e|e <;> simp [e]

lemma sym (h : IsPosDef A) (i j : Fin n) : A j i = A i j :=
  congrArg (fun M => M i j) h.1

lemma diagp (h : IsPosDef A) (i : Fin n) : 0 < A i i := by
  have t := h.2 (Pi.single i 1) (by intro e; simpa using congrFun e i)
  simpa [quadForm, single_dotProduct, mulVec, dotProduct_single] using t

lemma test (h : IsMinkowskiReduced A) (i j : Fin n) (ij : i ≠ j) (z : ℤ) :
    A j j ≤ A j j + (z : ℝ) * (2 * A i j + z * A i i) := by
  let v : Fin n → ℤ := Pi.single j 1 + Pi.single i z
  have t := h.2.1 j v ⟨Pi.single j 1, by
    rw [Finset.sum_eq_single j]
    · simp [v, Pi.single_eq_of_ne ij.symm]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp⟩
  have e : (fun k => (v k : ℝ)) = Pi.single j 1 + Pi.single i (z : ℝ) := by
    ext k
    simp [v, Pi.single_apply, apply_ite Int.cast]
  rw [e, quadForm, add_dotProduct, single_dotProduct, single_dotProduct] at t
  simp only [mulVec, dotProduct_add, dotProduct_single, sym h.1 i j] at t
  linarith

lemma ordered (h : IsMinkowskiReduced A) (i j : Fin n) (ij : i ≤ j) :
    A i i ≤ A j j := by
  have t := h.2.1 i (Pi.single j 1) ⟨Pi.single j 1, by
    rw [Finset.sum_eq_single j]
    · simp [ij]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp⟩
  have e : (fun k => (((Pi.single j 1 : Fin n → ℤ) k) : ℝ)) = Pi.single j 1 := by
    ext k
    simp [Pi.single_apply, apply_ite Int.cast]
  rw [e] at t
  simpa [quadForm, single_dotProduct, mulVec, dotProduct_single] using t

lemma bounds (h : IsMinkowskiReduced A) (i j : Fin n) (ij : i < j) :
    -A i i ≤ 2 * A i j ∧ 2 * A i j ≤ A i i := by
  have p := test h i j ij.ne 1
  have q := test h i j ij.ne (-1)
  norm_num at p q
  constructor <;> linarith

lemma sqint (x : ℤ) (hx : x ≠ 0) : (1 : ℝ) ≤ (x : ℝ)^2 := by
  have t : 1 ≤ x^2 := by
    have := sq_pos_of_ne_zero hx
    omega
  exact_mod_cast t

lemma nonz {k : Fin n} {v : Fin n → ℤ} (h : IsTailPrimitive k v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨w, hw⟩ := h
  simp at hw

variable {M : Matrix (Fin 2) (Fin 2) ℝ}

lemma binary (h : IsPosDef M) (x : Fin 2 → ℝ) :
    quadForm M x = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
  simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two, sym h 0 1]
  ring

lemma iff2 (h : IsPosDef M) : IsMinkowskiReduced M ↔
    M 0 0 ≤ M 1 1 ∧ 0 ≤ 2 * M 0 1 ∧ 2 * M 0 1 ≤ M 0 0 := by
  constructor
  · intro r
    exact ⟨ordered r 0 1 (by decide), mul_nonneg (by norm_num) (r.2.2 0 (by decide)),
      (bounds r 0 1 (by decide)).2⟩
  rintro ⟨ac, b, ba⟩
  refine ⟨h, fun k v hv => ?_, fun k hk => ?_⟩
  · rw [binary h]
    have a := diagp h 0
    have c := diagp h 1
    have kc : M k k ≤ M 1 1 := by fin_cases k <;> simp [ac]
    by_cases y : v 1 = 0
    · have x : v 0 ≠ 0 := by
        intro e
        apply nonz hv
        ext i
        fin_cases i <;> simp [e, y]
      have k0 : k = 0 := by
        obtain ⟨w, hw⟩ := hv
        fin_cases k
        · rfl
        · simp [Fin.sum_univ_two, y] at hw
      simp [k0, y]
      nlinarith [mul_le_mul_of_nonneg_left (sqint _ x) a.le]
    apply kc.trans
    by_cases x : v 0 = 0
    · simp [x]
      nlinarith [mul_le_mul_of_nonneg_left (sqint _ y) c.le]
    nlinarith only [ba, a,
      mul_le_mul_of_nonneg_left (sqint _ x) (show 0 ≤ M 0 0 - M 0 1 by linarith),
      mul_le_mul_of_nonneg_left (sqint _ y) (show 0 ≤ M 1 1 - M 0 1 by linarith),
      mul_nonneg b (sq_nonneg ((v 0 : ℝ) + v 1))]
  · fin_cases k
    · change 0 ≤ M 0 1
      linarith
    · simp at hk

lemma minimum (h : IsPosDef M) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
      ∀ V : Matrix (Fin 2) (Fin 2) ℤ, V.det = 1 →
        congrAct M U 0 0 ≤ congrAct M V 0 0 := by
  let a := M 0 0
  let b := M 0 1
  let c := M 1 1
  have ha : 0 < a := diagp h 0
  have hd : 0 < a*c - b^2 := by
    have t := h.2 ![-b,a] (by intro e; exact ha.ne' (congrFun e 1))
    rw [binary h] at t
    change 0 < a * (-b)^2 + 2*b*(-b)*a + c*a^2 at t
    apply pos_of_mul_pos_right _ ha.le
    linarith
  let z : UpperHalfPlane := ⟨⟨b/a, Real.sqrt (a*c-b^2)/a⟩, div_pos (Real.sqrt_pos.2 hd) ha⟩
  let p := fun U : Matrix (Fin 2) (Fin 2) ℤ => ![U 1 0, U 0 0]
  let S := p '' {U | U.det = 1}
  have hs : S.Nonempty := ⟨p 1, 1, det_one, rfl⟩
  obtain ⟨_, ⟨U,hu,rfl⟩, low⟩ := Filter.Tendsto.exists_within_forall_le hs
    (ModularGroup.tendsto_normSq_coprime_pair z)
  have eq (V : Matrix (Fin 2) (Fin 2) ℤ) :
      congrAct M V 0 0 = a * Complex.normSq ((p V 0 : ℂ) * z + (p V 1 : ℂ)) := by
    simp [congrAct, Matrix.mul_apply, Fin.sum_univ_two, sym h 0 1, p,
      Complex.normSq_apply, z]
    change ((V 0 0 : ℝ) * a + V 1 0 * b) * V 0 0 +
      (V 0 0 * b + V 1 0 * c) * V 1 0 = _
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring
  refine ⟨U, hu, fun V hv => ?_⟩
  rw [eq, eq]
  exact mul_le_mul_of_nonneg_left (low (p V) ⟨V,hv,rfl⟩) ha.le

lemma compose (U V : Matrix (Fin 2) (Fin 2) ℤ) :
    congrAct M (U * V) = congrAct (congrAct M U) V := by
  have e : (U * V).map (Int.cast : ℤ → ℝ) = U.map Int.cast * V.map Int.cast :=
    (Int.castRingHom ℝ).mapMatrix.map_mul U V
  simp only [congrAct, e, transpose_mul, Matrix.mul_assoc]

lemma reduce2 (h : IsPosDef M) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
      0 < congrAct M U 0 0 ∧ congrAct M U 0 0 ≤ congrAct M U 1 1 ∧
      -(congrAct M U 0 0) ≤ 2 * congrAct M U 0 1 ∧
      2 * congrAct M U 0 1 ≤ congrAct M U 0 0 := by
  obtain ⟨U,hu,low⟩ := minimum h
  let D := congrAct M U
  have ha : 0 < D 0 0 := diagp (act U h (.inl hu)).1 0
  let k := round (D 0 1 / D 0 0)
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![1,-k;0,1]
  let W : Matrix (Fin 2) (Fin 2) ℤ := !![-k,-1;1,0]
  have hw := low (U * W) (by simp [det_mul, hu, W, det_fin_two])
  rw [compose] at hw
  refine ⟨U * V, by simp [det_mul, hu, V, det_fin_two], ?_⟩
  rw [compose]
  have r : |D 0 1 / D 0 0 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ ha, div_le_iff₀ ha] at r
  change D 0 0 ≤ congrAct D W 0 0 at hw
  change 0 < congrAct D V 0 0 ∧ congrAct D V 0 0 ≤ congrAct D V 1 1 ∧ -congrAct D V 0 0 ≤ 2 * congrAct D V 0 1 ∧ 2 * congrAct D V 0 1 ≤ congrAct D V 0 0
  simp [congrAct, V, W, Matrix.mul_apply, Fin.sum_univ_two] at hw ⊢
  exact ⟨ha, by linarith, by linarith, by linarith⟩

lemma hex : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsMinkowskiReduced A ∧
    3 * (A 0 0 * A 1 1) = 4 * A.det := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,2]
  have h : IsPosDef H := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
    simp [quadForm, H, dotProduct, mulVec, Fin.sum_univ_two]
    have nz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! e
      apply hx
      ext i
      fin_cases i <;> simp [e]
    rcases nz with t|t <;> nlinarith [sq_pos_of_ne_zero t, sq_nonneg (x 0 + x 1)]
  exact ⟨H, (iff2 h).2 (by norm_num [H]), by norm_num [H, det_fin_two]⟩

noncomputable def F : Matrix (Fin 5) (Fin 5) ℝ :=
  !![16,8,8,8,8;8,16,1,1,1;8,1,16,1,1;8,1,1,16,1;8,1,1,1,16]

lemma form (x : Fin 5 → ℝ) :
    quadForm F x = 16*x 0^2 + 16*x 0*(x 1+x 2+x 3+x 4) +
      15*(x 1^2+x 2^2+x 3^2+x 4^2) + (x 1+x 2+x 3+x 4)^2 := by
  simp [quadForm, F, dotProduct, mulVec, Fin.sum_univ_succ]
  ring

lemma pos5 (x a b c d : ℝ) (nz : x ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    0 < 16*x^2 + 16*x*(a+b+c+d) + 15*(a^2+b^2+c^2+d^2) + (a+b+c+d)^2 := by
  have t : 0 < a^2+b^2+c^2+d^2 + (2*x+a+b+c+d)^2 := by
    by_contra! e
    have h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
      repeat' constructor
      all_goals nlinarith [sq_nonneg (2*x+a+b+c+d)]
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simp at nz
    nlinarith [sq_pos_of_ne_zero nz]
  linarith only [t, sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d), sq_nonneg (2*x+a+b+c+d)]

lemma intsq (a : ℤ) : a ≤ a^2 ∧ -a ≤ a^2 := by
  rcases le_or_gt 1 a with h|h
  · constructor <;> nlinarith
  have : a ≤ 0 := by omega
  by_cases e : a = 0
  · simp [e]
  have : a ≤ -1 := by omega
  constructor <;> nlinarith

lemma tern (x a b c d : ℤ) (hx : x = -1 ∨ x = 0 ∨ x = 1)
    (nz : x ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    16 ≤ 16*x^2 + 16*x*(a+b+c+d) + 15*(a^2+b^2+c^2+d^2) + (a+b+c+d)^2 := by
  have ha := intsq a
  have hb := intsq b
  have hc := intsq c
  have hd := intsq d
  have hs := intsq (a+b+c+d)
  rcases hx with rfl|rfl|rfl
  · norm_num
    omega
  · norm_num at nz ⊢
    have h : 1 ≤ a^2+b^2+c^2+d^2 := by omega
    by_cases e : a+b+c+d = 0
    · have h2 : 2 ≤ a^2+b^2+c^2+d^2 := by omega
      omega
    · omega
  · norm_num
    omega

lemma nz5 {R : Type} [Zero R] {v : Fin 5 → R} (h : v ≠ 0) :
    v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 4 ≠ 0 := by
  by_contra! e
  apply h
  ext i
  fin_cases i <;> simp [e]

lemma five : IsPosDef F ∧
    (∀ (k : Fin 5) (hk : k.1 + 1 < 5), 0 ≤ F k ⟨k.1 + 1, hk⟩) ∧
    (∀ (k : Fin 5) (w : Fin 5 → ℤ),
      (∀ i : Fin 5, w i = -1 ∨ w i = 0 ∨ w i = 1) → IsTailPrimitive k w →
      F k k ≤ quadForm F (fun i => (w i : ℝ))) ∧
    ¬ IsMinkowskiReduced F := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    rw [form]
    exact pos5 _ _ _ _ _ (nz5 hx)
  · intro k hk
    fin_cases k <;> norm_num [F] at *
  · intro k w hw hp
    rw [form, show F k k = 16 by fin_cases k <;> rfl]
    exact_mod_cast tern _ _ _ _ _ (hw 0) (nz5 (nonz hp))
  · intro h
    let w : Fin 5 → ℤ := ![-2,1,1,1,1]
    have t := h.2.1 0 w ⟨![0,1,0,0,0], by decide⟩
    rw [form] at t
    norm_num [F, show w 0 = -2 by rfl, show w 1 = 1 by rfl, show w 2 = 1 by rfl,
      show w 3 = 1 by rfl, show w 4 = 1 by rfl] at t

lemma hermite (h : IsPosDef M) (ac : M 0 0 ≤ M 1 1)
    (l : -M 0 0 ≤ 2 * M 0 1) (r : 2 * M 0 1 ≤ M 0 0) :
    3 * (M 0 0 * M 1 1) ≤ 4 * M.det := by
  rw [det_fin_two, sym h 0 1]
  nlinarith [diagp h 0, mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]

lemma scaleR {c : ℝ} (hc : 0 < c) (h : IsMinkowskiReduced A) :
    IsMinkowskiReduced (c • A) := by
  refine ⟨scale hc h.1, fun k v hv => ?_, fun k hk => mul_nonneg hc.le (h.2.2 k hk)⟩
  simpa [quadForm, smul_mulVec, dotProduct_smul] using
    mul_le_mul_of_nonneg_left (h.2.1 k v hv) hc.le

lemma plusR (h : IsMinkowskiReduced A) (g : IsMinkowskiReduced B) :
    IsMinkowskiReduced (A + B) := by
  refine ⟨plus h.1 g.1, fun k v hv => ?_, fun k hk => add_nonneg (h.2.2 k hk) (g.2.2 k hk)⟩
  simpa [quadForm, add_mulVec, dotProduct_add] using
    add_le_add (h.2.1 k v hv) (g.2.1 k v hv)

end OMA.Aux_mo_176033

open OMA.Aux_mo_176033

theorem OMA.solution : type_of% @OMA.S_mo_176033.main := by
  exact ⟨⟨fun _ _ => scale, fun _ _ => plus, fun _ U => act U⟩,
    ⟨fun _ _ => scaleR, fun _ _ => plusR,
      fun _ h => ⟨diagp h.1, ordered h, bounds h⟩⟩,
    ⟨fun _ => iff2, fun _ => reduce2, fun _ => hermite, hex⟩, F, five⟩
