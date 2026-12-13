import OMAStatements.S_mo_256770
import Mathlib

-- Problem: mo-256770
-- Upstream: https://mathoverflow.net/questions/256770
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators


open OMA.S_mo_256770 Finset
namespace OMA.Aux_mo_256770
variable {N : ℕ} {x y : Fin N → Bool} {k j : ℕ}
variable {f : (Fin N → Bool) → ℝ} {a : ℝ}

lemma mem (x : Fin N → Bool) (k : ℕ) : x ∈ cylinder k x := by
  simp [cylinder]

lemma pos (x : Fin N → Bool) (k : ℕ) : 0 < ((cylinder k x).card : ℝ) := by
  exact_mod_cast card_pos.mpr ⟨x, mem x k⟩

lemma same (h : y ∈ cylinder k x) (hj : j ≤ k) :
    cylinder j y = cylinder j x := by
  have H := (mem_filter.mp h).2
  ext z
  simp only [cylinder, mem_filter, mem_univ, true_and]
  exact ⟨fun hz i hi => (hz i hi).trans (H i (hi.trans_le hj)),
    fun hz i hi => (hz i hi).trans (H i (hi.trans_le hj)).symm⟩

lemma last (x : Fin N → Bool) : cylinder N x = {x} := by
  ext y
  rw [mem_singleton]
  exact ⟨fun h => funext fun i => (mem_filter.mp h).2 i i.isLt,
    fun h => h ▸ mem y N⟩

lemma hit (h : stoppingTime f a x ≤ N) :
    a < condExp (fun z => |f z|) (stoppingTime f a x) x := by
  classical
  unfold stoppingTime at *
  split at *
  · rename_i he
    rw [dif_pos he]
    exact (Nat.find_spec he).2
  · omega

lemma early (hk : k ≤ N) (h : a < condExp (fun z => |f z|) k x) :
    stoppingTime f a x ≤ k := by
  classical
  unfold stoppingTime
  split
  · exact Nat.find_min' _ ⟨hk, h⟩
  · rename_i he
    exact False.elim (he ⟨k, hk, h⟩)

noncomputable def C (f : (Fin N → Bool) → ℝ) (a : ℝ) (x : Fin N → Bool) :=
  cylinder (min (stoppingTime f a x) N) x

lemma stable (h : y ∈ C f a x) : stoppingTime f a y = stoppingTime f a x := by
  unfold C at h
  by_cases hx : stoppingTime f a x ≤ N
  · rw [min_eq_left hx] at h
    have hy : stoppingTime f a y ≤ stoppingTime f a x := by
      apply early hx
      unfold condExp
      rw [same h le_rfl]
      exact hit hx
    apply le_antisymm hy
    apply early (hy.trans hx)
    unfold condExp
    rw [← same h hy]
    exact hit (hy.trans hx)
  · rw [min_eq_right (by omega), last, mem_singleton] at h
    rw [h]

lemma cells (h : y ∈ C f a x) : C f a y = C f a x := by
  unfold C
  rw [stable h]
  exact same h le_rfl

lemma total (f u : (Fin N → Bool) → ℝ) (a : ℝ) :
    (∑ x, condExp u (min (stoppingTime f a x) N) x) = ∑ x, u x := by
  classical
  change (∑ x, (∑ y ∈ C f a x, u y) / ((C f a x).card : ℝ)) = _
  simp_rw [sum_div]
  have expand (s : Finset (Fin N → Bool)) (v : (Fin N → Bool) → ℝ) :
      ∑ y ∈ s, v y = ∑ y, if y ∈ s then v y else 0 := by
    rw [sum_ite_mem, univ_inter]
  calc
    _ = ∑ x, ∑ y, if y ∈ C f a x then u y / ((C f a x).card : ℝ) else 0 :=
      sum_congr rfl fun x _ => expand _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      calc
        _ = ∑ x, if x ∈ C f a y then u y / ((C f a y).card : ℝ) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          by_cases h : y ∈ C f a x
          · rw [if_pos h, cells h, if_pos (show x ∈ C f a x from mem x _)]
          · have hn : x ∉ C f a y := fun hx => h (by rw [cells hx]; exact mem y _)
            rw [if_neg h, if_neg hn]
        _ = u y := by
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_div_cancel₀]
          exact (pos y _).ne'


lemma size (x : Fin N → Bool) (hk : k < N) :
    (cylinder k x).card ≤ (cylinder (k+1) x).card * 2 := by
  let i : Fin N := ⟨k, hk⟩
  let F (z : Fin N → Bool) := (Function.update z i (x i), z i)
  have hc : (cylinder k x).card ≤ ((cylinder (k+1) x) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn F
    · intro z hz
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
      intro j hj
      change Function.update z i (x i) j = _
      by_cases e : j = i
      · simp [e]
      rw [Function.update_of_ne e]
      have ne : j.val ≠ k := fun he => e (Fin.ext he)
      exact (mem_filter.mp hz).2 j (by omega)
    · intro z _ w _ he
      funext j
      by_cases e : j = i
      · subst j
        exact congrArg Prod.snd he
      have hh := congrFun (congrArg Prod.fst he) j
      simpa [F, Function.update_of_ne e] using hh
  simpa using hc

lemma avgAbs (f : (Fin N → Bool) → ℝ) (k : ℕ) (x : Fin N → Bool) :
    |condExp f k x| ≤ condExp (fun z => |f z|) k x := by
  unfold condExp
  rw [abs_div, abs_of_pos (pos x k)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (pos x k).le

lemma bound (ha : 0 < a) (hf : expectation (fun z => |f z|) ≤ a) (x : Fin N → Bool) :
    |goodPart f a x| ≤ 2 * a := by
  apply (avgAbs f _ x).trans
  generalize he : min (stoppingTime f a x) N = m
  cases m with
  | zero =>
    have hz : cylinder 0 x = univ := by ext; simp [cylinder]
    unfold condExp
    rw [hz, card_univ]
    exact hf.trans (by linarith)
  | succ k =>
    have hk : k < N := by omega
    have H : condExp (fun z => |f z|) k x ≤ a := by
      by_contra! h
      have := early hk.le h
      omega
    have sub : cylinder (k+1) x ⊆ cylinder k x := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp hz).2 i (by omega)⟩
    unfold condExp at *
    apply (div_le_iff₀ (pos x _)).mpr
    refine (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => abs_nonneg (f z))).trans ?_
    apply ((div_le_iff₀ (pos x k)).mp H).trans
    have hc : ((cylinder k x).card : ℝ) ≤ ((cylinder (k+1) x).card : ℝ) * 2 := by
      exact_mod_cast size x hk
    exact (mul_le_mul_of_nonneg_left hc ha.le).trans (by apply le_of_eq; ring)

end OMA.Aux_mo_256770
open OMA.Aux_mo_256770

theorem OMA.solution : type_of% @OMA.S_mo_256770.main := by
  intro N f a ha hf τ g b B
  let u := fun x => |f x|
  let v := fun x => condExp u (min (τ x) N) x
  have hv : ∑ x, v x = ∑ x, u x := total f u a
  have hg (x) : |g x| ≤ v x := avgAbs f _ x
  have hs : ∑ x, |g x| ≤ ∑ x, u x :=
    (sum_le_sum fun x _ => hg x).trans_eq hv
  have hd : 0 ≤ (Fintype.card (Fin N → Bool) : ℝ) := by positivity
  refine ⟨fun x => ?_, bound ha hf, ?_, ?_, ?_, div_le_div_of_nonneg_right hs hd, ?_⟩
  · change f x = g x + (f x - g x)
    ring
  · intro x hx
    have hn : N < τ x := by simpa [B] using hx
    change f x - condExp f (min (τ x) N) x = 0
    simp [min_eq_right hn.le, condExp, last]
  · unfold expectation
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd
    change a * (B.card : ℝ) ≤ ∑ x, u x
    rw [← hv, mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun x _ _ => (abs_nonneg _).trans (hg x)))
    apply sum_le_sum
    intro x hx
    have h : τ x ≤ N := (mem_filter.mp hx).2
    dsimp only [v]
    rw [min_eq_left h]
    exact (hit h).le
  · intro x hx
    have h : τ x ≤ N := (mem_filter.mp hx).2
    have eq (y) (hy : y ∈ cylinder (τ x) x) : g y = condExp f (τ x) x := by
      have hy' : y ∈ C f a x := by
        change y ∈ cylinder (min (τ x) N) x
        rwa [min_eq_left h]
      have ht : τ y = τ x := stable hy'
      change condExp f (min (τ y) N) y = _
      rw [ht, min_eq_left h]
      unfold condExp
      rw [same hy le_rfl]
    change (∑ y ∈ cylinder (τ x) x, (f y - g y)) / _ = 0
    rw [sum_sub_distrib, sum_congr rfl eq, sum_const, nsmul_eq_mul]
    unfold condExp
    rw [mul_div_cancel₀ _ (pos x (τ x)).ne', sub_self, zero_div]
  · unfold expectation
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd
    calc
      _ ≤ ∑ x, (u x + |g x|) := sum_le_sum fun x _ => abs_sub _ _
      _ ≤ 2 * ∑ x, u x := by rw [sum_add_distrib, two_mul]; exact add_le_add_right hs _

