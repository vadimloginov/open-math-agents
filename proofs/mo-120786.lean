import OMAStatements.S_mo_120786
import Mathlib

-- Problem: mo-120786
-- Upstream: https://mathoverflow.net/questions/120786
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_120786
open OMA.S_mo_120786 HahnSeries

lemma bound {a b c d : Series} (ha : a ≠ 0) (e : a + b + c + d = 0) :
    ¬ (a.order < b.order ∧ a.order < c.order ∧ a.order < d.order) := by
  rintro ⟨h,i,j⟩
  have f := congrArg (fun z : Series => z.coeff a.order) e
  simp only [coeff_add, coeff_eq_zero_of_lt_order h, coeff_eq_zero_of_lt_order i,
    coeff_eq_zero_of_lt_order j, add_zero, coeff_zero] at f
  exact ha (coeff_order_eq_zero.mp f)

lemma forward {x y c : Series} (hc : c ≠ 0) (ht : 0 ≤ c.order)
    (hx : x ≠ 0) (hy : y ≠ 0) (e : c + x + y + x*y = 0) :
    (x.order,y.order) ∈ localSmoothing c.order := by
  have A := bound hc e
  have B := bound (b := c) (c := y) (d := x*y) hx (by linear_combination e)
  have C := bound (b := c) (c := x) (d := x*y) hy (by linear_combination e)
  have D := bound (b := c) (c := x) (d := y) (mul_ne_zero hx hy) (by linear_combination e)
  rw [order_mul hx hy] at A B C D
  simp only [localSmoothing, Set.mem_ofPred_eq]
  grind only

lemma mono (u v : ℝ) (r : ℂ) (hr : r ≠ 0) (hs : r + 1 ≠ 0) :
    let z : Series := single u r + single v 1
    z ≠ 0 ∧ z.order = min u v := by
  dsimp only
  suffices h : (single u r + single v 1).orderTop = ↑(min u v) by
    have hn := orderTop_ne_top.mp (h ▸ WithTop.coe_ne_top : (single u r + single v 1).orderTop ≠ ⊤)
    exact ⟨hn, WithTop.coe_injective ((order_eq_orderTop_of_ne_zero hn).trans h)⟩
  have a := (order_eq_orderTop_of_ne_zero (single_ne_zero (a := u) hr)).symm
  have b := (order_eq_orderTop_of_ne_zero (single_ne_zero (a := v) (one_ne_zero : (1 : ℂ) ≠ 0))).symm
  rw [order_single hr] at a
  rw [order_single one_ne_zero] at b
  rcases lt_trichotomy u v with h|h|h
  · rw [orderTop_add_eq_left (by rw [a,b]; exact WithTop.coe_lt_coe.mpr h), a, min_eq_left h.le]
  · subst v
    rw [← single_add, ← order_eq_orderTop_of_ne_zero (single_ne_zero hs), order_single hs, min_self]
  · rw [add_comm, orderTop_add_eq_left (by rw [b,a]; exact WithTop.coe_lt_coe.mpr h), b, min_eq_right h.le]

lemma liftPoint (t u v : ℝ) (hv : v = min t u - min 0 u) :
    (u,v) ∈ tropicalization (single t 2) := by
  let c : Series := single t 2
  let x : Series := single u 1
  let y := -(c+x) / (1+x)
  have hn : c+x ≠ 0 ∧ (c+x).order = min t u := mono t u 2 (by norm_num) (by norm_num)
  have hd : 1+x ≠ 0 ∧ (1+x).order = min 0 u := mono 0 u 1 one_ne_zero (by norm_num)
  have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn.1) hd.1
  have he : y * (1+x) = -(c+x) := div_mul_cancel₀ _ hd.1
  have ho := congrArg HahnSeries.order he
  rw [order_mul hy hd.1, hd.2, order_neg, hn.2] at ho
  refine ⟨x,y,single_ne_zero one_ne_zero,hy,?_,Prod.ext (order_single one_ne_zero) ?_⟩
  · change c+x+y+x*y = 0
    linear_combination he
  · change y.order = v
    linarith

lemma swap {c : Series} {u v : ℝ} (h : (u,v) ∈ tropicalization c) :
    (v,u) ∈ tropicalization c := by
  obtain ⟨x,y,hx,hy,e,hp⟩ := h
  exact ⟨y,x,hy,hx,by linear_combination e,congrArg Prod.swap hp⟩

lemma tropical (t : ℝ) (ht : 0 ≤ t) :
    tropicalization (single t 2) = localSmoothing t := by
  ext ⟨u,v⟩
  constructor
  · rintro ⟨x,y,hx,hy,e,hp⟩
    have hc : (single t (2 : ℂ)).order = t := order_single (by norm_num)
    rw [← hp, ← hc] -- replace the parameter
    exact forward (single_ne_zero (by norm_num)) (hc.symm ▸ ht) hx hy e
  · simp only [localSmoothing, Set.mem_ofPred_eq]
    rintro (h|h|h|h|h)
    · apply liftPoint
      grind
    · apply swap
      apply liftPoint
      grind
    · apply liftPoint
      grind
    · apply liftPoint
      grind
    · apply swap
      apply liftPoint
      grind

end OMA.Aux_mo_120786

open OMA.S_mo_120786 OMA.Aux_mo_120786

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120786.main) := by
  intro H
  have h := H (fun _ => 2) (by intros; norm_num) (by
    intro s _
    unfold complexCoeff
    fun_prop) tropical
  obtain ⟨x,y,_,_,e,hy,hx⟩ := h
  have ex : x = -1 := by linear_combination hx
  have ey : y = -1 := by linear_combination hy
  norm_num [ex,ey] at e
