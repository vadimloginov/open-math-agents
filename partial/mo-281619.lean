import OMAStatements.S_mo_281619
import Mathlib
-- ID: mo-281619
-- UTC: 2026-12-23T01:08:56Z
-- SHA: cb2b3d8b5812adfe06fbd5c95586e45077b212f3
-- Upstream main: 4d353f8b8b56901b1013fe6e0658a379b47ed2fb
-- Model: GPT-6

open OMA.S_mo_281619

-- It remains to derive the growth comparison on arbitrarily small positive
-- offsets from the three defining conditions, or exhibit a pair violating it.
-- The polynomial degree and the unbounded sequence may depend on the offset.
theorem OMA.partial_1 (G H : ℂ → ℂ) (g : TetrationLike G) (h : TetrationLike H) :
    Set.EqOn G H slitDom ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 < x ∧ x < ε ∧ ∃ d : ℕ, ∀ N : ℕ, ∃ n : ℕ,
        N ≤ n ∧ (G (↑x + n)).re ≤ (H (↑x + n)).re ^ d ∧
        (H (↑x + n)).re ≤ (G (↑x + n)).re ^ d := by
  have mem (x : ℝ) (hx : -2 < x) : (x : ℂ) ∈ slitDom := by
    simpa [slitDom] using hx
  constructor
  · intro eq ε he
    refine ⟨ε/2,by linarith,by linarith,1,fun n => ⟨n,le_rfl,?_⟩⟩
    have m : (↑(ε/2) + (n : ℂ)) ∈ slitDom := by
      simpa using mem (ε/2+n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [eq m,pow_one]; exact ⟨le_rfl,le_rfl⟩
  intro growth
  have zero : (0 : ℂ) ∈ slitDom := by simp [slitDom]
  have star : StarConvex ℝ (0 : ℂ) slitDom := by
    intro z hz a b ha hb hab
    simp only [slitDom,Set.mem_ofPred_eq,smul_zero,zero_add,Complex.smul_im,
      Complex.smul_re,smul_eq_mul] at hz ⊢
    rintro ⟨e,l⟩
    rcases mul_eq_zero.mp e with rfl|e
    · norm_num at l
    · apply hz
      have bp : 0 < b := lt_of_le_of_ne hb (by intro h; rw [← h] at l; norm_num at l)
      exact ⟨e,by by_contra! h; linarith [mul_lt_mul_of_pos_left h bp]⟩
  apply g.1.eqOn_of_preconnected_of_mem_closure h.1
    (star.isPathConnected zero).isConnected.isPreconnected zero
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨x,hx,xe,d,bound⟩ := growth ε he
  refine ⟨↑x,⟨?_,by simp [hx.ne']⟩,by simpa [Real.norm_eq_abs,abs_of_pos hx] using xe⟩
  let seq := fun (F : ℂ → ℂ) (n : ℕ) => (F (↑x + n)).re
  have real (F) (hf : TetrationLike F) (z : ℝ) (hz : -2 < z) :
      ((F z).re : ℂ) = F z := by
    apply Complex.conj_eq_iff_re.mp
    rw [← hf.2.2.1 _ (mem _ hz)]
    simp
  have recu (F) (hf : TetrationLike F) (z : ℝ) (hz : -2 < z) :
      (F (↑z+1)).re = Real.exp (F z).re := by
    rw [hf.2.2.2 _ (mem _ hz)]
    exact congrArg Complex.re (congrArg Complex.exp (real F hf z hz).symm) |>.trans
      (by rw [← Complex.ofReal_exp,Complex.ofReal_re])
  have step (F) (hf : TetrationLike F) (n : ℕ) :
      seq F (n+1) = Real.exp (seq F n) := by
    simpa [seq,add_assoc] using recu F hf (x+n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have init (F) (hf : TetrationLike F) : 1 ≤ seq F 0 := by
    have p := recu F hf (x-2) (by linarith)
    have q := recu F hf (x-1) (by linarith)
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_add_cancel] at q
    rw [Complex.ofReal_sub,Complex.ofReal_ofNat,show (x : ℂ) - 2 + 1 = x - 1 by ring,
      ] at p
    simp only [seq,Nat.cast_zero,add_zero,q,p]
    exact Real.one_le_exp (Real.exp_pos _).le
  have lower (F) (hf : TetrationLike F) (n : ℕ) : 1 ≤ seq F n := by
    induction n with
    | zero => exact init F hf
    | succ n ih => rw [step F hf]; exact Real.one_le_exp (by linarith)
  have dominates (F J) (hf : TetrationLike F) (hj : TetrationLike J)
      (lt : seq J 0 < seq F 0) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → seq J n ^ d < seq F n := by
    let δ := seq F 0 - seq J 0
    have pd : 0 < δ := sub_pos.mpr lt
    have gap (n : ℕ) : (n+1 : ℝ)*δ ≤ seq F n - seq J n := by
      induction n with
      | zero => simp [δ]
      | succ n ih =>
        have ge : 2 ≤ Real.exp (seq J n) := by
          linarith [lower J hj n,Real.add_one_le_exp (seq J n)]
        have de : δ ≤ seq F n - seq J n := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have w := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (seq F n - seq J n))
          (Real.exp_pos (seq J n)).le
        rw [← Real.exp_add,sub_add_cancel] at w
        rw [step F hf,step J hj,Nat.cast_succ]
        nlinarith [mul_le_mul_of_nonneg_left ge (show 0 ≤ seq F n - seq J n by linarith)]
    obtain ⟨m,hm⟩ := exists_nat_gt ((d : ℝ) / δ)
    rw [div_lt_iff₀ pd] at hm
    refine ⟨m+2,?_⟩
    intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
    have mi : (m : ℝ) ≤ i := by exact_mod_cast (show m ≤ i by omega)
    have big : (d : ℝ) < Real.exp (seq F i - seq J i) := by
      nlinarith [gap i,Real.add_one_le_exp (seq F i - seq J i)]
    have w := mul_lt_mul_of_pos_right big (Real.exp_pos (seq J i))
    rw [← Real.exp_add,sub_add_cancel] at w
    rw [step F hf,step J hj,← Real.exp_nat_mul,Real.exp_lt_exp,step F hf,step J hj]
    exact w
  have eq : seq G 0 = seq H 0 := by
    rcases lt_trichotomy (seq G 0) (seq H 0) with l|l|l
    · obtain ⟨N,w⟩ := dominates H G h g l
      obtain ⟨n,hn,_,b⟩ := bound N
      exact (not_lt.mpr b (w n hn)).elim
    · exact l
    · obtain ⟨N,w⟩ := dominates G H g h l
      obtain ⟨n,hn,b,_⟩ := bound N
      exact (not_lt.mpr b (w n hn)).elim
  simp only [seq,Nat.cast_zero,add_zero] at eq
  exact (real G g x (by linarith)).symm.trans
    ((congrArg Complex.ofReal eq).trans (real H h x (by linarith)))
