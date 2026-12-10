import OMAStatements.S_mo_420541
import Mathlib

-- Problem: mo-420541
-- Upstream: https://mathoverflow.net/questions/420541
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_420541
open OMA.S_mo_420541
open scoped BigOperators

theorem sum_eq {R : Type} [CommRing R] (n : Nat) (f : Fin n → R) :
    finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, Fin.sum_univ_castSucc, ih]
    rfl

theorem mv_eq {R : Type} [CommRing R] {n : Nat} (A : Fin n → Fin n → R)
    (v : Fin n → R) : matVec A v = (Matrix.of A).mulVec v := by
  funext i
  simp [matVec, Matrix.mulVec, dotProduct, sum_eq]

theorem mp_eq {R : Type} [CommRing R] {n : Nat} (A : Fin n → Fin n → R) (k : Nat) :
    Matrix.of (matPow A k) = Matrix.of A ^ k := by
  induction k with
  | zero =>
    rw [matPow, pow_zero]
    ext i j
    simp [matId, Matrix.one_apply]
  | succ k ih =>
    rw [matPow, pow_succ]
    have hm : Matrix.of (matMul (matPow A k) A) = Matrix.of (matPow A k) * Matrix.of A := by
      ext i j
      simp [matMul, Matrix.mul_apply, sum_eq]
    rw [hm, ih]

theorem mv_zero {R : Type} [CommRing R] {n : Nat} (A : Fin n → Fin n → R)
    (v : Fin n → R) (hv : ∀ i, v i = 0) : ∀ i, matVec A v i = 0 := by
  intro i
  simp [matVec, sum_eq, hv]

theorem incl {R : Type} [CommRing R] (n s : Nat)
    (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop)
    (h : IsPartialFlag V) (h1 : InFlagFiber1 N V) : InFlagFiber2 N V := by
  intro ⟨k,hk⟩ v hv
  cases k with
  | zero => exact (h.1 _).2 (mv_zero N v ((h.1 _).1 hv))
  | succ k =>
    exact h.2.2 ⟨k, by omega⟩ _ (h1 ⟨k, by omega⟩ v hv)

theorem obstruction {R : Type} [CommRing R] (n s : Nat)
    (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop)
    (h : IsPartialFlag V) (h1 : InFlagFiber1 N V) : ∀ v i, matVec (matPow N s) v i = 0 := by
  intro v i
  have H : ∀ k (hk : k ≤ s), V ⟨s-k, by omega⟩ (matVec (matPow N k) v) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa [mv_eq, mp_eq] using h.2.1 v
    | succ k ih =>
      intro hk
      have hh := h1 ⟨s-(k+1), by omega⟩ _ (show V ⟨s-(k+1)+1, by omega⟩
        (matVec (matPow N k) v) from by
          have he : (⟨s-(k+1)+1, by omega⟩ : Fin (s+1)) = ⟨s-k, by omega⟩ := by
            apply Fin.ext
            dsimp
            omega
          rw [he]
          exact ih (by omega))
      rw [mv_eq, mv_eq, mp_eq, Matrix.mulVec_mulVec, ← pow_succ'] at hh
      simpa [mv_eq, mp_eq] using hh
  exact (h.1 _).1 (by simpa using H s le_rfl) i

theorem upper_mul {R : Type} [CommRing R] {n : Nat} {A B : Fin n → Fin n → R}
    (hA : IsUpperTri A) (hB : IsUpperTri B) :
    IsUpperTri (matMul A B) ∧ ∀ i, matMul A B i i = A i i * B i i := by
  constructor
  · intro i j hij
    unfold matMul
    rw [sum_eq]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k.val < i.val
    · simp [hA i k hki]
    · have : j.val < k.val := by omega
      simp [hB k j this]
  · intro i
    unfold matMul
    rw [sum_eq, Finset.sum_eq_single i]
    · intro k _ hki
      have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      by_cases hk : k.val < i.val
      · simp [hA i k hk]
      · have : i.val < k.val := by omega
        simp [hB k i this]
    · simp

theorem upper_pow {R : Type} [CommRing R] {n : Nat} {N : Fin n → Fin n → R}
    (hN : IsUpperTri N) (m : Nat) :
    IsUpperTri (matPow N m) ∧ ∀ i, matPow N m i i = N i i ^ m := by
  induction m with
  | zero =>
    constructor
    · intro i j h
      have hne : i ≠ j := by
        intro he
        subst j
        omega
      simp [matPow, matId, hne]
    · simp [matPow, matId]
  | succ m ih =>
    have H := upper_mul ih.1 hN
    constructor
    · exact H.1
    · intro i
      rw [matPow, H.2, ih.2, pow_succ]

theorem diagonal {R : Type} [CommRing R] (h01 : (1:R) ≠ 0)
    (hd : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (n m : Nat) (N : Fin n → Fin n → R) (hN : IsUpperTri N)
    (hz : ∀ i j, matPow N m i j = 0) : IsStrictlyUpperTri N := by
  have hpow : ∀ (a : R) (k : Nat), a^k=0 → a=0 := by
    intro a k
    induction k with
    | zero => simp [h01]
    | succ k ih =>
      rw [pow_succ]
      intro h
      exact (hd _ _ h).elim ih id
  intro i j h
  by_cases hij : j.val < i.val
  · exact hN i j hij
  · have he : j = i := Fin.ext (by omega)
    subst j
    apply hpow _ m
    rw [← (upper_pow hN m).2 i]
    exact hz i i

theorem maxchar {R : Type} [CommRing R] (n : Nat) (N : Fin n → Fin n → R)
    (W : (Fin n → R) → Prop) :
    InFlagFiber1 N (maxParabolicFlag W) ↔
      ((∀ v, W v → ∀ i, matVec N v i = 0) ∧ (∀ w, W (matVec N w))) := by
  constructor
  · intro h
    exact ⟨fun v hv => h (0 : Fin 2) v hv, fun w => h (1 : Fin 2) w trivial⟩
  · rintro ⟨hker, him⟩ k
    fin_cases k
    · exact hker
    · exact fun v _ => him v

theorem jordan_mv {R : Type} [CommRing R] {n : Nat} (v : Fin n → R) (i : Fin n) :
    matVec (jordanBlock R n) v i =
      if h : i.val+1 < n then v ⟨i.val+1,h⟩ else 0 := by
  unfold matVec
  rw [sum_eq]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i.val+1,h⟩ : Fin n)]
    · simp [jordanBlock]
    · intro b _ hb
      have hn : i.val+1 ≠ b.val := fun he => hb (Fin.ext he.symm)
      simp [jordanBlock, hn]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    have hn : i.val+1 ≠ j.val := by omega
    simp [jordanBlock, hn]

theorem jordan_sep {R : Type} [CommRing R] (h01 : (1:R) ≠ 0)
    (n k : Nat) (hn : 3 ≤ n) :
      (∀ W : (Fin n → R) → Prop, ¬ InFlagFiber1 (jordanBlock R n) (maxParabolicFlag W)) ∧
      InFlagFiber2 (jordanBlock R n) (maxParabolicFlag (stdSubspace n k)) := by
  constructor
  · intro W hW
    obtain ⟨hker,him⟩ := (maxchar n _ W).1 hW
    let v : Fin n → R := fun _ => 1
    have hz := hker _ (him v) ⟨0, by omega⟩
    rw [jordan_mv, dif_pos (by dsimp; omega), jordan_mv, dif_pos (by dsimp; omega)] at hz
    exact h01 hz
  · intro j
    fin_cases j
    · exact fun v hv => mv_zero _ _ hv
    · intro v hv i hi
      rw [jordan_mv]
      split
      next h => exact hv _ (by dsimp; omega)
      next h => rfl
    · exact fun _ _ => trivial


theorem norm_iff {R : Type} [CommRing R] (v : Fin 3 → R) :
    IsNormLine3 v ↔ v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨
      (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1) := by
  rfl

theorem vec_eta {R : Type} (v : Fin 3 → R) : ![v 0, v 1, v 2] = v := by
  funext i
  fin_cases i <;> rfl

theorem zero_mv {R : Type} [CommRing R] (v : Fin 3 → R) :
    matVec (zeroMat3 R) v = ![0,0,0] := by
  funext i
  fin_cases i <;> simp [matVec, sum_eq, zeroMat3]

theorem e_mv {R : Type} [CommRing R] (v : Fin 3 → R) :
    matVec (elemE01 R) v = ![v 1,0,0] := by
  funext i
  fin_cases i <;> simp [matVec, sum_eq, elemE01, Fin.sum_univ_three]

theorem j_mv {R : Type} [CommRing R] (v : Fin 3 → R) :
    matVec (jordanBlock R 3) v = ![v 1,v 2,0] := by
  funext i
  fin_cases i <;> simp [matVec, sum_eq, jordanBlock, Fin.sum_univ_three]

theorem zero_line1 {R : Type} [CommRing R] (v : Fin 3 → R) :
    InLineFiber1 (zeroMat3 R) v := by
  constructor
  · rw [zero_mv]
    intro i
    fin_cases i <;> rfl
  · intro w
    refine ⟨0, ?_⟩
    rw [zero_mv]
    intro i
    fin_cases i <;> simp

theorem zero_line2 {R : Type} [CommRing R] (v : Fin 3 → R) :
    InLineFiber2 (zeroMat3 R) v := by
  refine ⟨0, ?_⟩
  rw [zero_mv]
  intro i
  fin_cases i <;> simp

theorem field_nozero {R : Type} [CommRing R] (hf : IsFieldRing R)
    {a b : R} (h : a*b=0) : a=0 ∨ b=0 := by
  rcases hf.2 a with ha | ⟨x,hx⟩
  · exact Or.inl ha
  · right
    calc
      b = (a*x)*b := by rw [hx, one_mul]
      _ = x*(a*b) := by ring
      _ = 0 := by rw [h, mul_zero]

theorem e_line1 {R : Type} [CommRing R] (h01 : (1:R) ≠ 0) (v : Fin 3 → R) :
    (IsNormLine3 v ∧ InLineFiber1 (elemE01 R) v) ↔ v = ![1,0,0] := by
  constructor
  · rintro ⟨hn,hf⟩
    have hv1 : v 1 = 0 := by simpa [e_mv] using hf.1 0
    obtain ⟨c,hc⟩ := hf.2 (fun _ => 1)
    have hc0 : 1 = c * v 0 := by simpa [e_mv] using hc 0
    have hc2 : 0 = c * v 2 := by simpa [e_mv] using hc 2
    have hv0 : v 0 = 1 := by
      rcases (norm_iff v).1 hn with h | h | h
      · exact h
      · rw [h.1, mul_zero] at hc0
        exact (h01 hc0).elim
      · rw [h.1, mul_zero] at hc0
        exact (h01 hc0).elim
    have hc1 : c = 1 := by simpa [hv0] using hc0.symm
    have hv2 : v 2 = 0 := by simpa [hc1] using hc2.symm
    rw [← vec_eta v, hv0, hv1, hv2]
  · rintro rfl
    refine ⟨(norm_iff _).2 (Or.inl rfl), ?_⟩
    constructor
    · intro i
      rw [e_mv]
      fin_cases i <;> rfl
    · intro w
      refine ⟨w 1, ?_⟩
      intro i
      rw [e_mv]
      fin_cases i <;> simp

theorem e_line2 {R : Type} [CommRing R] (hf : IsFieldRing R) (v : Fin 3 → R) :
    (IsNormLine3 v ∧ InLineFiber2 (elemE01 R) v) ↔ IsNormLine3 v ∧ v 1 = 0 := by
  constructor
  · rintro ⟨hn,c,hc⟩
    refine ⟨hn, ?_⟩
    have h0 : v 1 = c * v 0 := by simpa [e_mv] using hc 0
    have h1 : 0 = c * v 1 := by simpa [e_mv] using hc 1
    rcases field_nozero hf h1.symm with h | h
    · simpa [h] using h0
    · exact h
  · rintro ⟨hn,hv⟩
    refine ⟨hn,0,?_⟩
    intro i
    rw [e_mv]
    fin_cases i <;> simp [hv]

theorem j_line1 {R : Type} [CommRing R] (h01 : (1:R) ≠ 0) (v : Fin 3 → R) :
    ¬ InLineFiber1 (jordanBlock R 3) v := by
  intro h
  have hv1 : v 1 = 0 := by simpa [j_mv] using h.1 0
  obtain ⟨c,hc⟩ := h.2 (fun _ => 1)
  have hc1 : 1 = c * v 1 := by simpa [j_mv] using hc 1
  rw [hv1,mul_zero] at hc1
  exact h01 hc1

theorem j_line2 {R : Type} [CommRing R] (hf : IsFieldRing R) (v : Fin 3 → R) :
    (IsNormLine3 v ∧ InLineFiber2 (jordanBlock R 3) v) ↔ v = ![1,0,0] := by
  constructor
  · rintro ⟨hn,c,hc⟩
    have h0 : v 1 = c * v 0 := by simpa [j_mv] using hc 0
    have h1 : v 2 = c * v 1 := by simpa [j_mv] using hc 1
    have h2 : 0 = c * v 2 := by simpa [j_mv] using hc 2
    have hv2 : v 2 = 0 := by
      rcases field_nozero hf h2.symm with h | h
      · simpa [h] using h1
      · exact h
    have hv1 : v 1 = 0 := by
      rw [hv2] at h1
      rcases field_nozero hf h1.symm with h | h
      · simpa [h] using h0
      · exact h
    have hv0 : v 0 = 1 := by
      rcases (norm_iff v).1 hn with h | h | h
      · exact h
      · exact (hf.1 (h.2.symm.trans hv1)).elim
      · exact (hf.1 (h.2.2.symm.trans hv2)).elim
    rw [← vec_eta v, hv0, hv1,hv2]
  · rintro rfl
    refine ⟨(norm_iff _).2 (Or.inl rfl),0,?_⟩
    intro i
    rw [j_mv]
    fin_cases i <;> simp


theorem count_of_map {q : Nat} [CommRing (Fin q)] {A : Type} [Fintype A]
    (P : (Fin 3 → Fin q) → Prop) (f : A → (Fin 3 → Fin q))
    (hi : Function.Injective f)
    (hr : ∀ v, (∃ a, f a = v) ↔ (IsNormLine3 v ∧ P v)) :
    ExactLineCount P (Fintype.card A) := by
  classical
  let S : Finset (Fin 3 → Fin q) := Finset.univ.image f
  refine ⟨S.toList, ?_, S.nodup_toList, ?_⟩
  · rw [Finset.length_toList]
    dsimp [S]
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
  · intro v
    rw [Finset.mem_toList, ← hr]
    simp [S]

def normMap {R : Type} [CommRing R] : ((R × R) ⊕ (R ⊕ Unit)) → (Fin 3 → R)
  | .inl (a,b) => ![1,a,b]
  | .inr (.inl b) => ![0,1,b]
  | .inr (.inr _) => ![0,0,1]

theorem norm_inj {R : Type} [CommRing R] (h01 : (1:R) ≠ 0) :
    Function.Injective (normMap (R := R)) := by
  classical
  let g : (Fin 3 → R) → ((R × R) ⊕ (R ⊕ Unit)) := fun v =>
    if v 0 = 1 then .inl (v 1,v 2) else if v 1 = 1 then .inr (.inl (v 2)) else .inr (.inr ())
  have hg : Function.LeftInverse g normMap := by
    intro a
    rcases a with ⟨a,b⟩ | (b | u)
    · simp [g, normMap]
    · simp [g, normMap, Ne.symm h01]
    · cases u
      simp [g, normMap, Ne.symm h01]
  exact hg.injective

theorem norm_range {R : Type} [CommRing R] (v : Fin 3 → R) :
    (∃ a, normMap a = v) ↔ IsNormLine3 v := by
  constructor
  · rintro ⟨a,rfl⟩
    rcases a with ⟨a,b⟩ | (b | u)
    · exact (norm_iff _).2 (Or.inl rfl)
    · exact (norm_iff _).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · exact (norm_iff _).2 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
  · intro h
    rcases (norm_iff v).1 h with h | h | h
    · refine ⟨.inl (v 1,v 2), ?_⟩
      simpa [normMap,h] using vec_eta v
    · refine ⟨.inr (.inl (v 2)), ?_⟩
      simpa [normMap,h.1,h.2] using vec_eta v
    · refine ⟨.inr (.inr ()), ?_⟩
      simpa [normMap,h.1,h.2.1,h.2.2] using vec_eta v

def kerMap {R : Type} [CommRing R] : (R ⊕ Unit) → (Fin 3 → R)
  | .inl a => ![1,0,a]
  | .inr _ => ![0,0,1]

theorem ker_inj {R : Type} [CommRing R] (h01 : (1:R) ≠ 0) :
    Function.Injective (kerMap (R := R)) := by
  classical
  let g : (Fin 3 → R) → (R ⊕ Unit) := fun v =>
    if v 0 = 1 then .inl (v 2) else .inr ()
  have hg : Function.LeftInverse g kerMap := by
    intro a
    rcases a with a | u
    · simp [g,kerMap]
    · cases u
      simp [g,kerMap,Ne.symm h01]
  exact hg.injective

theorem ker_range {R : Type} [CommRing R] (h01 : (1:R) ≠ 0) (v : Fin 3 → R) :
    (∃ a, kerMap a = v) ↔ IsNormLine3 v ∧ v 1 = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    rcases a with a | u
    · exact ⟨(norm_iff _).2 (Or.inl rfl),rfl⟩
    · exact ⟨(norm_iff _).2 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)),rfl⟩
  · rintro ⟨hn,hv⟩
    rcases (norm_iff v).1 hn with h | h | h
    · refine ⟨.inl (v 2), ?_⟩
      simpa [kerMap,h,hv] using vec_eta v
    · exact (h01 (h.2.symm.trans hv)).elim
    · refine ⟨.inr (), ?_⟩
      simpa [kerMap,h.1,h.2.1,h.2.2] using vec_eta v

theorem count_norm {q : Nat} [CommRing (Fin q)] (h01 : (1:Fin q) ≠ 0)
    (P : (Fin 3 → Fin q) → Prop) (hp : ∀ v, P v) :
    ExactLineCount P (q*q+q+1) := by
  have H := count_of_map P normMap (norm_inj h01) (fun v => by
    rw [norm_range]
    simp [hp v])
  simpa [Nat.add_assoc] using H

theorem count_ker {q : Nat} [CommRing (Fin q)] (h01 : (1:Fin q) ≠ 0)
    (P : (Fin 3 → Fin q) → Prop)
    (hp : ∀ v, (IsNormLine3 v ∧ P v) ↔ IsNormLine3 v ∧ v 1 = 0) :
    ExactLineCount P (q+1) := by
  have H := count_of_map P kerMap (ker_inj h01) (fun v => by
    rw [ker_range h01, hp])
  simpa using H

theorem count_single {q : Nat} [CommRing (Fin q)]
    (P : (Fin 3 → Fin q) → Prop)
    (hp : ∀ v, (IsNormLine3 v ∧ P v) ↔ v = ![1,0,0]) :
    ExactLineCount P 1 := by
  refine ⟨[![1,0,0]], by simp, by simp, ?_⟩
  intro v
  rw [hp]
  simp

theorem count_none {q : Nat} [CommRing (Fin q)]
    (P : (Fin 3 → Fin q) → Prop) (hp : ∀ v, ¬ P v) :
    ExactLineCount P 0 := by
  refine ⟨[], by simp, by simp, ?_⟩
  intro v
  simp [hp v]

theorem qb31 (q : Nat) : qBinom q 3 1 = q*q+q+1 := by
  simp [qBinom]
  ring

theorem qb21 (q : Nat) : qBinom q 2 1 = q+1 := by
  simp [qBinom]

theorem field2 : @IsFieldRing (Fin 2) (Fin.instCommRing 2) := by
  constructor
  · decide
  · intro x
    fin_cases x
    · left
      decide
    · right
      exact ⟨1, by decide⟩

end OMA.Aux_mo_420541

open OMA.S_mo_420541 OMA.Aux_mo_420541 in
theorem OMA.solution : type_of% @OMA.S_mo_420541.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ h01 hd
    exact ⟨incl, obstruction, diagonal h01 hd⟩
  · intro R _ h01
    exact ⟨maxchar, jordan_sep h01⟩
  · intro q _ hf
    refine ⟨qb31 q, qb21 q, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [qb31]
      exact count_norm hf.1 _ zero_line1
    · rw [qb31]
      exact count_norm hf.1 _ zero_line2
    · exact count_single _ (e_line1 hf.1)
    · rw [qb21]
      exact count_ker hf.1 _ (e_line2 hf)
    · exact count_none _ (j_line1 hf.1)
    · exact count_single _ (j_line2 hf)
  · exact ⟨Fin.instCommRing 2, field2, rfl, rfl, rfl⟩
