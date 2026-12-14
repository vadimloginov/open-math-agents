import OMAStatements.S_mo_510134
import Mathlib

-- Problem: mo-510134
-- Upstream: https://mathoverflow.net/questions/510134
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_510134
open OMA.S_mo_510134 Finsupp
abbrev V := ℕ →₀ ℝ
abbrev E := Module.End ℝ V
noncomputable def e (i : ℕ) : V := single i 1
lemma basis {P : V → Prop} (z : P 0) (a : ∀ x y, P x → P y → P (x+y))
    (s : ∀ (r : ℝ) x, P x → P (r • x)) (b : ∀ i, P (e i)) (x : V) : P x := by
  refine induction_linear x z a fun i r => ?_
  simpa [e, smul_single] using s r _ (b i)
lemma ex {T U : E} (h : ∀ i, T (e i) = U (e i)) : T = U := by
  apply LinearMap.ext
  exact basis (by simp) (by intros; simp_all) (by intros; simp_all) h
noncomputable def D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  lsum ℝ fun i => LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (lapply i)
lemma dot (x y : V) : D x y = infDot x y := by
  simp [D, lsum_apply, infDot, Finsupp.sum, LinearMap.sum_apply]
lemma de (i : ℕ) (x : V) : D (e i) x = x i := by
  simp [D, e]
lemma ed (x : V) (i : ℕ) : D x (e i) = x i := by
  induction x using basis with
  | z => simp
  | a x y hx hy => simp [hx,hy]
  | s r x hx => simp [hx]
  | b j => rw [de]; simp [e, single_apply, eq_comm]
lemma iso (T : E) (h : ∀ i j, D (T (e i)) (T (e j)) = D (e i) (e j)) :
    ∀ x y, infDot (T x) (T y) = infDot x y := by
  intro x y
  rw [← dot, ← dot]
  induction x using basis with
  | z => simp
  | a x y hx hy => simp [hx,hy]
  | s r x hx => simp [hx]
  | b i =>
    induction y using basis with
    | z => simp
    | a x y hx hy => simp [hx,hy]
    | s r x hx => simp [hx]
    | b j => exact h i j
variable (f g : ℕ ↪ ℕ) (T U : E)
lemma es (r : ℝ) (x : V) : embDomain f (r • x) = r • embDomain f x := by
  ext i
  simp only [Finsupp.smul_apply, embDomain_apply]
  split <;> simp
lemma pe (i : ℕ) : pushOrth f T (e (f i)) = embDomain f (T (e i)) := by
  classical
  simp [pushOrth, e]
lemma po {i : ℕ} (h : i ∉ Set.range f) : pushOrth f T (e i) = e i := by
  change ¬ ∃ j, f j = i at h
  simp [pushOrth, e, h]
lemma em (i : ℕ) : embDomain f (e i) = e (f i) := embDomain_single ..
lemma inter (x : V) : pushOrth f T (embDomain f x) = embDomain f (T x) := by
  induction x using basis with
  | z => simp
  | a x y hx hy => simp [embDomain_add,hx,hy]
  | s r x hx => simp [es,hx]
  | b i => rw [em, pe]
lemma fixed (h : Disjoint (Set.range f) (Set.range g)) (x : V) :
    pushOrth f T (embDomain g x) = embDomain g x := by
  induction x using basis with
  | z => simp
  | a x y hx hy => simp [embDomain_add,hx,hy]
  | s r x hx => simp [es,hx]
  | b i => rw [em, po f T (fun hi => Set.disjoint_left.mp h hi ⟨i,rfl⟩)]
lemma dem (x y : V) : D (embDomain f x) (embDomain f y) = D x y := by
  induction x using basis with
  | z => simp
  | a x y hx hy => simp [embDomain_add,hx,hy]
  | s r x hx => simp [es,hx]
  | b i => rw [em, de, de, embDomain_apply_self]
lemma piso (h : IsInfOrth T) : IsInfOrth (pushOrth f T) := by
  constructor
  · apply iso
    intro i j
    by_cases hi : i ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : j ∈ Set.range f
      · obtain ⟨j,rfl⟩ := hj
        rw [pe, pe, dem, dot, h.1, ← dot, ← em, ← em, dem]
      · rw [pe, po f T hj, ed, ed, ← em, embDomain_of_notMem_range _ _ _ hj,
          embDomain_of_notMem_range _ _ _ hj]
    · rw [po f T hi]
      by_cases hj : j ∈ Set.range f
      · obtain ⟨j,rfl⟩ := hj
        rw [pe, de, de, ← em, embDomain_of_notMem_range _ _ _ hi,
          embDomain_of_notMem_range _ _ _ hi]
      · rw [po f T hj]
  · obtain ⟨N,hN⟩ := h.2
    refine ⟨(Finset.range N).sup f + 1, fun i hi => ?_⟩
    change pushOrth f T (e i) = e i
    by_cases hj : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hj
      have hj : N ≤ j := by
        by_contra! hlt
        exact (Nat.not_lt_of_ge (Finset.le_sup (f := ⇑f) (Finset.mem_range.mpr hlt))) hi
      rw [pe, show T (e j) = e j from hN j hj, em]
    · exact po f T hj
lemma pone : pushOrth f 1 = 1 := by
  apply ex
  intro i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hi
    rw [pe, Module.End.one_apply, em, Module.End.one_apply]
  · exact po f 1 hi
lemma pmul : pushOrth f (T * U) = pushOrth f T * pushOrth f U := by
  apply ex
  intro i
  rw [Module.End.mul_apply]
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hi
    rw [pe, pe, inter, Module.End.mul_apply]
  · rw [po _ _ hi, po _ _ hi, po _ _ hi]
lemma pid : pushOrth (Function.Embedding.refl ℕ) T = T := by
  apply ex
  intro i
  simpa [embDomain_refl] using pe (Function.Embedding.refl ℕ) T i
lemma pcomp : pushOrth (f.trans g) T = pushOrth g (pushOrth f T) := by
  apply ex
  intro i
  by_cases hi : i ∈ Set.range g
  · obtain ⟨i,rfl⟩ := hi
    rw [pe]
    by_cases hj : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hj
      rw [pe, ← Function.Embedding.trans_apply, pe, embDomain_trans_apply]
    · rw [po _ _ hj, em]
      exact po _ _ (by rintro ⟨j,hj'⟩; exact hj ⟨j,g.injective hj'⟩)
  · rw [po g _ hi]
    exact po _ _ (by rintro ⟨j,hj⟩; exact hi ⟨f j,hj⟩)
lemma pcomm (h : Disjoint (Set.range f) (Set.range g)) :
    pushOrth f T * pushOrth g U = pushOrth g U * pushOrth f T := by
  apply ex
  intro i
  rw [Module.End.mul_apply, Module.End.mul_apply]
  by_cases hi : i ∈ Set.range f
  · have hj := Set.disjoint_left.mp h hi
    obtain ⟨i,rfl⟩ := hi
    rw [po g _ hj, pe, fixed g f U h.symm]
  · rw [po _ _ hi]
    by_cases hj : i ∈ Set.range g
    · obtain ⟨i,rfl⟩ := hj
      rw [pe, fixed f g T h]
    · rw [po _ _ hj, po _ _ hi]
lemma prodIso (l : List E) (h : ∀ t ∈ l, IsInfOrth t) : IsInfOrth l.prod := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, 0, fun _ _ => rfl⟩
  | cons t l ih =>
    obtain ⟨a,m,b⟩ := h t (by simp)
    obtain ⟨c,n,d⟩ := ih (fun u hu => h u (by simp [hu]))
    rw [List.prod_cons]
    refine ⟨fun x y => ?_, max m n, fun i hi => ?_⟩
    · rw [Module.End.mul_apply, Module.End.mul_apply, a, c]
    · rw [Module.End.mul_apply, d i (le_of_max_le_right hi), b i (le_of_max_le_left hi)]
abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ
variable {n m : ℕ}
noncomputable def col (A : O n) (j : Fin n) : V :=
  ∑ i : Fin n, A.val i j • e i
lemma ce (A : O n) (j : Fin n) : embedOrth n A (e j) = col A j := by
  simp [embedOrth,e,j.isLt,col]
lemma co (A : O n) {i : ℕ} (h : n ≤ i) : embedOrth n A (e i) = e i := by
  simp [embedOrth,e, Nat.not_lt.mpr h]
lemma ci (A : O n) (j i : Fin n) : col A j i = A.val i j := by
  simp [col, Finsupp.finsetSum_apply, e, single_apply, Fin.val_inj]
lemma cz (A : O n) (j : Fin n) {i : ℕ} (h : n ≤ i) : col A j i = 0 := by
  have hn : ∀ a : Fin n, (a : ℕ) ≠ i := fun a => ne_of_lt (lt_of_lt_of_le a.isLt h)
  simp [col, Finsupp.finsetSum_apply, e, hn]
lemma cd (A : O n) (i j : Fin n) : D (col A i) (col A j) = D (e i) (e j) := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp A.property)
  rw [de]
  change D (∑ k : Fin n, A.val k i • e k) (col A j) = e j i
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, de, ci, smul_eq_mul]
  simpa [Matrix.mul_apply, Matrix.one_apply, e, single_apply, Fin.val_inj, eq_comm] using h
lemma ciso (A : O n) : IsInfOrth (embedOrth n A) := by
  refine ⟨iso _ ?_,n,fun _ h => co A h⟩
  intro i j
  rcases lt_or_ge i n with hi|hi
  · let a : Fin n := ⟨i,hi⟩
    rw [ce A a]
    rcases lt_or_ge j n with hj|hj
    · let b : Fin n := ⟨j,hj⟩
      rw [ce A b]
      exact cd A a b
    · rw [co A hj, ed, ed, cz _ _ hj]
      simp [e, ne_of_lt (lt_of_lt_of_le hi hj)]
  · rw [co A hi, de, de]
    rcases lt_or_ge j n with hj|hj
    · let b : Fin n := ⟨j,hj⟩
      rw [ce A b, cz _ _ hi]
      simp [e, ne_of_lt (lt_of_lt_of_le hj hi)]
    · rw [co A hj]
lemma cone (n : ℕ) : embedOrth n 1 = 1 := by
  apply ex
  intro i
  rcases lt_or_ge i n with hi|hi
  · let a : Fin n := ⟨i,hi⟩
    rw [ce _ a, Module.End.one_apply]
    change (∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) k a • e k) = e a
    simp [Matrix.one_apply]
  · exact co _ hi
lemma cmul (A B : O n) : embedOrth n (A * B) = embedOrth n A * embedOrth n B := by
  apply ex
  intro i
  rw [Module.End.mul_apply]
  rcases lt_or_ge i n with hi|hi
  · let a : Fin n := ⟨i,hi⟩
    rw [ce _ a, ce _ a]
    change (∑ k : Fin n, (A.val * B.val) k a • e k) =
      embedOrth n A (∑ k : Fin n, B.val k a • e k)
    simp only [Matrix.mul_apply, Finset.sum_smul, map_sum, map_smul, ce, col,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [mul_comm]
  · rw [co _ hi, co _ hi, co _ hi]
lemma cinj (n : ℕ) : Function.Injective (embedOrth n) := by
  intro A B h
  apply Subtype.ext
  ext i j
  rw [← ci A j i, ← ci B j i, ← ce, ← ce, h]
open Matrix
lemma dcont (m n : ℕ) : Continuous (fun p : O m × O n => orthDirectSum p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.matrix_reindex
  apply Continuous.matrix_fromBlocks <;> fun_prop
lemma rcont (n : ℕ) : Continuous (blockRot n) := by
  apply Continuous.subtype_mk
  apply Continuous.matrix_reindex
  apply Continuous.matrix_fromBlocks <;> fun_prop
lemma done (m n : ℕ) : orthDirectSum (1 : O m) (1 : O n) = 1 := by
  apply Subtype.ext
  simp [orthDirectSum, reindex_apply, fromBlocks_one]
lemma dmul (A C : O m) (B D' : O n) :
    orthDirectSum (A*C) (B*D') = orthDirectSum A B * orthDirectSum C D' := by
  apply Subtype.ext
  simp only [orthDirectSum, Submonoid.coe_mul, reindex_apply]
  rw [submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, fromBlocks_multiply]
  simp
lemma dinj (m n : ℕ) : Function.Injective (orthStab m n) := by
  intro A B h
  have he := congrArg Subtype.val h
  unfold orthStab orthDirectSum at he
  exact Subtype.ext (fromBlocks_inj.mp ((Matrix.reindex finSumFinEquiv finSumFinEquiv).injective he)).1
lemma rzero (n : ℕ) : blockRot n 0 = 1 := by
  apply Subtype.ext
  simp [blockRot, reindex_apply, fromBlocks_one]
lemma swap (A B : O n) :
    blockRot n (Real.pi / 2) * orthDirectSum A B * (blockRot n (Real.pi / 2))⁻¹ =
      orthDirectSum B A := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  simp only [blockRot, orthDirectSum, Submonoid.coe_mul, reindex_apply,
    Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, neg_smul, one_smul]
  rw [submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
      submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, fromBlocks_multiply, fromBlocks_multiply]
  simp
lemma blocks (A : O m) (B : O n) :
    orthDirectSum A 1 * orthDirectSum 1 B = orthDirectSum A B ∧
    orthDirectSum 1 B * orthDirectSum A 1 = orthDirectSum A B := by
  simp [← dmul]

noncomputable def turn (t : unitInterval) (A B : O n) : O (n+n) :=
  blockRot n (t.val * (Real.pi / 2)) * orthDirectSum A B *
    (blockRot n (t.val * (Real.pi / 2)))⁻¹
lemma tzero (A B : O n) : turn 0 A B = orthDirectSum A B := by
  simp [turn, rzero]
lemma tone (A B : O n) : turn 1 A B = orthDirectSum B A := by
  simp [turn, swap]
lemma tc {X : Type} [TopologicalSpace X] {t : X → unitInterval} {a b : X → O n}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => turn (t x) (a x) (b x)) := by
  have hr : Continuous (fun x => blockRot n ((t x).val * (Real.pi / 2))) :=
    (rcont n).comp (ht.subtype_val.mul continuous_const)
  exact (hr.mul ((dcont n n).comp (ha.prodMk hb))).mul hr.inv
end OMA.Aux_mo_510134

open OMA.Aux_mo_510134 OMA.S_mo_510134

theorem OMA.solution : type_of% @OMA.S_mo_510134.main := by
  refine ⟨fun m n => ⟨dcont m n, done m n, dmul, blocks, ?_, dinj m n⟩,
    fun n => ⟨rcont n, rzero n, swap, ?_, ?_⟩,
    piso, pone, pmul, pid, pcomp, pcomm, ?_, fun n => ⟨ciso, cone n, cmul, cinj n⟩⟩
  · exact (dcont m n).comp (continuous_id.prodMk continuous_const)
  · refine ⟨fun p => orthDirectSum p.2.1 (1 : O n) * turn p.1 p.2.2 1, ?_, ?_, ?_⟩
    · exact ((dcont n n).comp (continuous_snd.fst.prodMk continuous_const)).mul
        (tc continuous_fst continuous_snd.snd continuous_const)
    · intro A B
      simp [tzero, ← dmul]
    · intro A B
      simp only [tone, (blocks A B).1]
  · exact ⟨fun p => turn p.1 p.2.1 p.2.2,
      tc continuous_fst continuous_snd.fst continuous_snd.snd, tzero, tone⟩
  · intro k φ T hd ht
    constructor
    · apply prodIso
      intro t h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact piso _ _ (ht i)
    · intro σ
      symm
      apply (σ.ofFn_comp_perm (fun i => pushOrth (φ i) (T i))).symm.prod_eq'
      exact List.pairwise_ofFn.mpr fun i j hij => pcomm _ _ _ _ (hd i j hij.ne)
