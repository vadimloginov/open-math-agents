import OMAStatements.S_mo_16417
-- mo-16417
-- 2026-12-21T04:52:56Z
-- 1f940a5b33be6dd8bee1a574ea86a3c477920318
-- Model: GPT-6
open OMA.S_mo_16417
open Finset Filter Topology Matrix
open scoped Classical
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_16417.main := by
  classical
  have general (A : Type) [Fintype A] (P : Law A) (k : ℕ) (ind : OMA.S_mo_16417.Independent P k)
      (fd : ∀ w, FiniteDimensional ℝ (future P w)) : Characterized P k := by
    have left (u w : List A) : P.p (u ++ w) ≤ P.p w := by
      induction u with
      | nil => simp
      | cons a u ih =>
        apply le_trans _ ih
        conv_rhs => rw [← P.left]
        exact single_le_sum (f := fun b => P.p (b :: (u ++ w))) (fun b _ => P.nonneg _) (mem_univ a)
    have right (u w : List A) : P.p (u ++ w) ≤ P.p u := by
      induction w using List.reverseRecOn with
      | nil => simp
      | append_singleton w a ih =>
        rw [← List.append_assoc]
        apply le_trans _ ih
        conv_rhs => rw [← P.right]
        exact single_le_sum (f := fun b => P.p ((u ++ w) ++ [b])) (fun b _ => P.nonneg _) (mem_univ a)
    have row (w u : List A) : (fun v => P.p (u ++ w ++ v)) ∈ future P w :=
      Submodule.subset_span ⟨u,rfl⟩
    have sub (w u : List A) : future P (u ++ w) ≤ future P w := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      simp only [← List.append_assoc]; exact row w (z ++ u)
    have rank (w : List A) (hw : 0 < P.p w) :
        Module.finrank ℝ (future P w) = 1 ↔ Renewal P w := by
      let g := fun v => P.p (w ++ v)
      have hg : g ∈ future P w := row w []
      have ng : g ≠ 0 := by
        intro e
        have := congrFun e []
        simp [g, hw.ne'] at this
      have le : Submodule.span ℝ {g} ≤ future P w := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)
      have dim := finrank_span_singleton (K := ℝ) ng
      constructor
      · intro h u v
        have same := Submodule.eq_of_le_of_finrank_eq le (dim.trans h.symm)
        have r := row w u
        rw [← same, Submodule.mem_span_singleton] at r
        obtain ⟨c,hc⟩ := r
        have e := congrFun hc []
        have t := congrFun hc v
        simp [g] at e t
        rw [List.append_assoc, ← e, ← t]
        ring
      · intro h
        suffices future P w ≤ Submodule.span ℝ {g} by rw [le.antisymm this |>.symm]; exact dim
        apply Submodule.span_le.mpr
        rintro _ ⟨u,rfl⟩
        apply Submodule.mem_span_singleton.mpr
        refine ⟨P.p (u ++ w) / P.p w, ?_⟩
        funext v
        change P.p (u ++ w) / P.p w * P.p (w ++ v) = _
        rw [div_mul_eq_mul_div, div_eq_iff hw.ne', h]
    have obtainRen (extn : ∀ v, 0 < P.p v → ∃ u, 0 < P.p (u ++ v) ∧ Memory P (u ++ v)) :
        ∃ w, 0 < P.p w ∧ Renewal P w := by
      let r := fun w => Module.finrank ℝ (future P w)
      have ex : ∃ n, ∃ w, 0 < P.p w ∧ r w = n := ⟨_,[],by rw [P.nil]; norm_num,rfl⟩
      obtain ⟨w,hw,he⟩ := Nat.find_spec ex
      refine ⟨w,hw,?_⟩
      intro u v
      induction v using List.reverseRecOn with
      | nil => simp
      | append_singleton v a ih =>
        rw [← List.append_assoc, ← List.append_assoc]
        by_cases hv : 0 < P.p (w ++ v)
        · obtain ⟨z,hz,hm⟩ := extn _ hv
          rw [← List.append_assoc] at hz hm
          have hzw := lt_of_lt_of_le hz (right _ _)
          have same : future P (z ++ w) = future P w :=
            Submodule.eq_of_le_of_finrank_eq (sub w z) (le_antisymm
              (Submodule.finrank_mono (sub w z))
              (show r w ≤ r (z ++ w) by rw [he]; exact Nat.find_min' ex ⟨_,hzw,rfl⟩))
          have lin (g : List A → ℝ) (hg : g ∈ future P w) :
              g (v ++ [a]) * P.p (z ++ w ++ v) = g v * P.p (z ++ w ++ v ++ [a]) := by
            rw [← same] at hg
            unfold future at hg
            induction hg using Submodule.span_induction with
            | mem x hx =>
              obtain ⟨t,rfl⟩ := hx
              simpa only [List.append_assoc] using hm t a
            | zero => simp
            | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul,hx,hy]
            | smul c x _ hx => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,hx]
          have e := lin _ (row w u)
          have t := lin _ (row w [])
          simp only [List.nil_append, ← List.append_assoc] at e t
          apply mul_right_cancel₀ hz.ne'
          linear_combination P.p w * e - P.p (u ++ w) * t + P.p (z ++ w ++ v ++ [a]) * ih
        · have e := right (w ++ v) [a]
          have t := left u (w ++ v ++ [a])
          simp only [← List.append_assoc] at t
          rw [show P.p (u ++ w ++ v ++ [a]) = 0 by linarith [P.nonneg (u ++ w ++ v ++ [a])],
            show P.p (w ++ v ++ [a]) = 0 by linarith [P.nonneg (w ++ v ++ [a])]]
          ring
    have succ (n : ℕ) (g : List A → ℝ) :
        ∑ w ∈ words A (n+1), g w = ∑ a, ∑ w ∈ words A n, g (a::w) := by
      rw [words, sum_biUnion]
      · congr 1
        ext a
        exact sum_image (by intro x _ y _ h; simpa using h)
      · intro a _ b _ h
        simp [disjoint_left, Ne.symm h]
    have splitW (n m : ℕ) (g : List A → ℝ) :
        ∑ w ∈ words A (n+m), g w = ∑ u ∈ words A n, ∑ v ∈ words A m, g (u ++ v) := by
      induction n generalizing g with
      | zero => simp [words]
      | succ n ih =>
        rw [Nat.succ_add,succ,succ]
        exact sum_congr rfl fun a _ => ih (fun w => g (a::w))
    have memW (w : List A) : w ∈ words A w.length := by
      induction w with
      | nil => simp [words]
      | cons a w ih => exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image_of_mem _ ih⟩
    have mass (n : ℕ) (v : List A) : ∑ u ∈ words A n, P.p (u ++ v) = P.p v := by
      induction n with
      | zero => simp [words]
      | succ n ih =>
        rw [succ, sum_comm]
        simpa only [List.cons_append,P.left] using
          (show ∑ w ∈ words A n, P.p (w ++ v) = P.p v from ih)
    have total (n : ℕ) : ∑ u ∈ words A n, P.p u = 1 := by simpa [P.nil] using mass n []
    let b := fun v => if Memory P v then (0 : ℝ) else P.p v
    have bn (v) : 0 ≤ b v := by unfold b; split <;> simp [P.nonneg]
    have bp (v) : b v ≤ P.p v := by unfold b; split <;> simp [P.nonneg]
    have bound (n) : bad P n ≤ 1 := (sum_le_sum fun u _ => bp u).trans_eq (total n)
    have good (v u) (hv : Memory P v) : b (u ++ v) = 0 := by
      by_cases h : 0 < P.p v
      · suffices Memory P (u ++ v) by simp [b,this]
        intro z a
        rw [← List.append_assoc z u v]
        apply mul_right_cancel₀ h.ne'
        linear_combination P.p (u ++ v) * hv (z ++ u) a - P.p (z ++ u ++ v) * hv u a
      · exact le_antisymm ((bp _).trans ((left _ _).trans (le_of_not_gt h))) (bn _)
    have mono : Antitone (bad P) := by
      intro i j hij
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Nat.add_comm]
      change (∑ w ∈ words A (m+i), b w) ≤ ∑ v ∈ words A i, b v
      rw [splitW,sum_comm]
      apply sum_le_sum
      intro v _
      by_cases h : Memory P v
      · simp [good v _ h,show b v = 0 by simp [b,h]]
      · exact (sum_le_sum fun u _ => bp (u ++ v)).trans_eq (by rw [mass]; simp [b,h])
    have extension (h : Finitary P) (v) (hv : 0 < P.p v) :
        ∃ u, 0 < P.p (u ++ v) ∧ Memory P (u ++ v) := by
      by_contra! hn
      obtain ⟨n,hn'⟩ := (h.eventually (gt_mem_nhds hv)).exists
      apply (not_le_of_gt hn')
      apply le_trans _ (mono (Nat.le_add_right n v.length))
      change P.p v ≤ ∑ w ∈ words A (n+v.length), b w
      rw [splitW,sum_comm]
      apply le_trans _ (single_le_sum (f := fun z => ∑ u ∈ words A n, b (u ++ z))
        (fun _ _ => sum_nonneg fun _ _ => bn _) (memW v))
      conv_lhs => rw [← mass n v]
      apply sum_le_sum
      intro u _
      by_cases hu : 0 < P.p (u ++ v)
      · simp [b,hn u hu]
      · exact (le_of_not_gt hu).trans (bn _)
    have one (w) : P.p w ≤ 1 := by simpa [P.nil] using left w []
    have geo (w) (hw : 0 < P.p w) (hr : Renewal P w) (n t : ℕ) :
        bad P (n+t*(k+w.length)) ≤ (1-P.p w)^t := by
      have zero (v) : b (w ++ v) = 0 := by
        suffices Memory P (w ++ v) by simp [b,this]
        intro u a
        simp only [← List.append_assoc]
        apply mul_right_cancel₀ hw.ne'
        have e := hr u (v ++ [a])
        simp only [← List.append_assoc] at e
        linear_combination P.p (w ++ v) * e - P.p (w ++ v ++ [a]) * hr u v
      have step (m) : bad P (m+(k+w.length)) ≤ (1-P.p w) * bad P m := by
        rw [show m+(k+w.length) = w.length+k+m by omega]
        change (∑ x ∈ words A (w.length+k+m), b x) ≤ _ * ∑ v ∈ words A m, b v
        rw [splitW,sum_comm,mul_sum]
        apply sum_le_sum
        intro v _
        by_cases hv : Memory P v
        · simp [good v _ hv,show b v = 0 by simp [b,hv]]
        rw [show b v = P.p v by simp [b,hv],sub_mul,one_mul,le_sub_iff_add_le]
        conv_rhs => rw [← mass (w.length+k) v]
        rw [← ind w v,splitW,splitW]
        let c := fun u => if u = w then ∑ z ∈ words A k, P.p (w ++ z ++ v) else 0
        have ec : ∑ u ∈ words A w.length, c u = ∑ z ∈ words A k, P.p (w ++ z ++ v) := by
          simp [c,memW]
        rw [← ec,← sum_add_distrib]
        apply sum_le_sum
        intro u _
        by_cases e : u = w
        · subst u
          simp [c,List.append_assoc,zero]
        · simp only [c,if_neg e,add_zero]
          exact sum_le_sum fun _ _ => bp _
      induction t with
      | zero => simpa using bound n
      | succ t ih =>
        rw [Nat.succ_mul,← Nat.add_assoc,pow_succ']
        exact (step _).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (one w)))
    have iffR : Finitary P ↔ ∃ w, 0 < P.p w ∧ Renewal P w := by
      refine ⟨fun h => obtainRen (extension h),?_⟩
      rintro ⟨w,hw,hr⟩
      apply tendsto_order.mpr
      constructor
      · intro a ha
        exact Eventually.of_forall fun n => ha.trans_le (sum_nonneg fun _ _ => bn _)
      · intro a ha
        obtain ⟨t,ht⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
          (sub_nonneg.mpr (one w)) (sub_lt_self 1 hw)).eventually (gt_mem_nhds ha)).exists
        exact (eventually_ge_atTop _).mono fun n hn => (mono hn).trans_lt ((geo w hw hr 0 t).trans_lt ht)
    refine ⟨iffR.trans ?_,iffR,⟨extension,fun h => iffR.mpr (obtainRen h)⟩,geo⟩
    exact exists_congr fun w => and_congr_right fun hw => (rank w hw).symm
  have sys (I A : Type) [Fintype I] [Fintype A] (S : OMA.S_mo_16417.System I A)
      (k : ℕ) (mix : S.Mixes k) :
      ∃ P : Law A, P.p = S.prob ∧ OMA.S_mo_16417.Independent P k ∧
        (∀ w, FiniteDimensional ℝ (future P w)) ∧ Characterized P k := by
    let M := fun w : List A => (w.map S.T).prod
    let e : I → ℝ := fun _ => 1
    let T := ∑ a, S.T a
    have app (u v) : M (u ++ v) = M u * M v := by simp [M]
    have cons (a w) : M (a::w) = S.T a * M w := by simp [M]
    have nn (w) (i : I) : 0 ≤ (M w *ᵥ e) i := by
      induction w generalizing i with
      | nil => simp [M,e]
      | cons a w ih =>
        rw [cons,← mulVec_mulVec]
        exact sum_nonneg fun j _ => mul_nonneg (S.T_nonneg a i j) (ih j)
    let P : Law A := {
      p := S.prob
      nil := by simpa [System.prob,dotProduct] using S.π_sum
      nonneg := fun w => sum_nonneg fun i _ => mul_nonneg (S.π_nonneg i) (nn w i)
      left := by
        intro w
        change ∑ a, S.π ⬝ᵥ (M (a::w) *ᵥ e) = S.π ⬝ᵥ (M w *ᵥ e)
        simp only [cons,← mulVec_mulVec,← dotProduct_sum,← sum_mulVec]
        rw [dotProduct_mulVec,S.stationary]
      right := by
        intro w
        change ∑ a, S.π ⬝ᵥ (M (w ++ [a]) *ᵥ e) = S.π ⬝ᵥ (M w *ᵥ e)
        have sing (a) : M [a] = S.T a := by simp [M]
        simp only [app,sing,← mulVec_mulVec,← dotProduct_sum,← mulVec_sum,← sum_mulVec]
        rw [show (∑ a, S.T a) *ᵥ e = e from S.stochastic] }
    have powers (n) : ∑ w ∈ words A n, M w = T^n := by
      induction n with
      | zero => simp [words,M]
      | succ n ih =>
        rw [words,sum_biUnion,pow_succ',← ih]
        · unfold T
          rw [Finset.sum_mul]
          apply sum_congr rfl
          intro a _
          rw [sum_image,Finset.mul_sum]
          · simp only [cons]
          · intro x _ y _ h; simpa using h
        · intro a _ b _ h
          simp [disjoint_left,Ne.symm h]
    have ind : OMA.S_mo_16417.Independent P k := by
      intro u v
      change ∑ z ∈ words A k, S.π ⬝ᵥ (M (u ++ z ++ v) *ᵥ e) =
        (S.π ⬝ᵥ (M u *ᵥ e)) * (S.π ⬝ᵥ (M v *ᵥ e))
      simp only [app,← mulVec_mulVec,← dotProduct_sum,← mulVec_sum,← sum_mulVec,powers]
      have h : T^k *ᵥ (M v *ᵥ e) = (S.π ⬝ᵥ (M v *ᵥ e)) • e := by
        funext i
        unfold System.Mixes at mix
        simp only [mulVec,dotProduct,T,mix,Pi.smul_apply,e,smul_eq_mul,mul_one]
      rw [h,mulVec_smul,dotProduct_smul,smul_eq_mul,mul_comm]
    have fd (w) : FiniteDimensional ℝ (future P w) := by
      let L : (I → ℝ) →ₗ[ℝ] (List A → ℝ) := {
        toFun := fun x v => x ⬝ᵥ (M v *ᵥ e)
        map_add' := by intro x y; funext v; exact add_dotProduct _ _ _
        map_smul' := by intro r x; funext v; exact smul_dotProduct _ _ _ }
      apply Submodule.finiteDimensional_of_le (S₂ := L.range)
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      refine ⟨S.π ᵥ* M (u ++ w),?_⟩
      funext v
      change (S.π ᵥ* M (u ++ w)) ⬝ᵥ (M v *ᵥ e) = S.π ⬝ᵥ (M (u ++ w ++ v) *ᵥ e)
      rw [app (u ++ w),← mulVec_mulVec, dotProduct_mulVec S.π]
    exact ⟨P,rfl,ind,fd,general _ P k ind fd⟩
  refine ⟨general,sys,?_⟩
  intro B A _ _ k p hp hs f
  let T := ∑ a, blockT p f a
  let π : (Fin k → B) → ℝ := blockπ p
  have ps : ∑ i, π i = 1 := by
    simpa [π,blockπ,hs] using
      (Fintype.prod_sum (κ := fun _ : Fin k => B) (fun _ b => p b)).symm
  have entries (i j : Fin k → B) :
      T i j = ∑ b, if pushReg b i = j then p b else 0 := by
    unfold T
    rw [Matrix.sum_apply]
    simp only [blockT,Matrix.of_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    by_cases h : pushReg b i = j <;> simp [h]
  have act (g : (Fin k → B) → ℝ) (i) :
      (T *ᵥ g) i = ∑ b, p b * g (pushReg b i) := by
    simp only [mulVec,dotProduct,entries,Finset.sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have stoch : T *ᵥ (fun _ => 1) = (fun _ => 1) := by
    funext i
    simp [act,hs]
  have stat (g : (Fin k → B) → ℝ) : π ⬝ᵥ (T *ᵥ g) = π ⬝ᵥ g := by
    let H := fun x : Fin (k+1) → B => blockπ p x * g (fun t => x t.castSucc)
    trans ∑ x, H x
    · rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => B)) H,Fintype.sum_prod_type]
      simp only [dotProduct,act,Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i _
      change π i * (p b * g (pushReg b i)) =
        (∏ t : Fin (k+1), p (Fin.cons (α := fun _ => B) b i t)) * g (pushReg b i)
      rw [Fin.prod_univ_succ]
      simp [π,blockπ,mul_assoc,mul_left_comm]
    · rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1) => B)) H,Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro i _
      trans ∑ b, p b * (π i * g i)
      · apply sum_congr rfl
        intro b _
        change (∏ t : Fin (k+1), p (Fin.snoc (α := fun _ => B) i b t)) *
          g (fun t => Fin.snoc (α := fun _ => B) i b t.castSucc) = _
        rw [Fin.prod_univ_castSucc]
        simp [π,blockπ,mul_assoc,mul_left_comm]
      · rw [← Finset.sum_mul,hs,one_mul]
  let delta := fun j i : Fin k → B => if i = j then (1 : ℝ) else 0
  have eval (x : (Fin k → B) → ℝ) (j) : x ⬝ᵥ delta j = x j := by
    simp [dotProduct,delta]
  have stationary : π ᵥ* T = π := by
    funext j
    have e := stat (delta j)
    rwa [dotProduct_mulVec,eval,eval] at e
  let S : OMA.S_mo_16417.System (Fin k → B) A := {
    T := blockT p f
    π := π
    π_nonneg := fun i => prod_nonneg fun t _ => hp _
    π_sum := ps
    T_nonneg := by
      intro a i j
      simp only [blockT,Matrix.of_apply]
      apply sum_nonneg
      intro b _
      split <;> simp [hp]
    stochastic := stoch
    stationary := stationary }
  letI : DecidableEq (Fin k → B) := fun x y => Classical.propDecidable (x = y)
  have forget (g : (Fin k → B) → ℝ) (n : ℕ) (i j : Fin k → B)
      (h : ∀ t : Fin k, t.val + n < k → i t = j t) :
      (T^n *ᵥ g) i = (T^n *ᵥ g) j := by
    induction n generalizing i j with
    | zero =>
      have : i = j := funext fun t => h t (by omega)
      rw [this]
    | succ n ih =>
      rw [pow_succ',← mulVec_mulVec,act,act]
      apply sum_congr rfl
      intro b _
      congr 1
      apply ih
      intro t ht
      unfold pushReg
      cases he : t.val with
      | zero =>
        rw [show t.castSucc = 0 from Fin.ext he]
        rfl
      | succ m =>
        let s : Fin k := ⟨m,by omega⟩
        rw [show t.castSucc = s.succ from Fin.ext he,Fin.cons_succ,Fin.cons_succ]
        exact h s (by dsimp [s]; omega)
  have inv (g : (Fin k → B) → ℝ) (n : ℕ) : π ⬝ᵥ (T^n *ᵥ g) = π ⬝ᵥ g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← mulVec_mulVec,stat,ih]
  have mix : S.Mixes k := by
    intro i j
    change (T^k) i j = π j
    have e : (T^k *ᵥ delta j) = fun _ => (T^k) i j := by
      funext x
      rw [forget _ k x i (by intro t ht; omega)]
      exact eval _ _
    have t := inv (delta j) k
    rw [e,eval] at t
    simpa only [dotProduct,← Finset.sum_mul,ps,one_mul] using t
  obtain ⟨P,hP,hi,hf,hc⟩ := sys _ _ S k mix
  exact ⟨S,P,rfl,rfl,mix,hP,hi,hf,hc⟩
