import OMAStatements.S_mo_355250
import Mathlib

-- Problem: mo-355250
-- Upstream: https://mathoverflow.net/questions/355250
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux355250

structure E where
  p : ℚ
  q : ℚ
  r : ℚ
  s : ℚ

theorem E.ext' {a b : E} (hp : a.p = b.p) (hq : a.q = b.q) (hr : a.r = b.r) (hs : a.s = b.s) :
    a = b := by
  cases a; cases b; simp_all

instance : Zero E := ⟨⟨0, 0, 0, 0⟩⟩
instance : One E := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add E := ⟨fun x y => ⟨x.p + y.p, x.q + y.q, x.r + y.r, x.s + y.s⟩⟩
instance : Neg E := ⟨fun x => ⟨-x.p, -x.q, -x.r, -x.s⟩⟩
instance : Sub E := ⟨fun x y => ⟨x.p - y.p, x.q - y.q, x.r - y.r, x.s - y.s⟩⟩
instance : Mul E := ⟨fun x y => ⟨x.p * y.p, x.p * y.q + x.q * y.p, x.p * y.r + x.r * y.p,
  x.p * y.s + x.s * y.p + x.q * y.r - x.r * y.q⟩⟩

@[simp] lemma zero_p : (0 : E).p = 0 := rfl
@[simp] lemma zero_q : (0 : E).q = 0 := rfl
@[simp] lemma zero_r : (0 : E).r = 0 := rfl
@[simp] lemma zero_s : (0 : E).s = 0 := rfl
@[simp] lemma one_p : (1 : E).p = 1 := rfl
@[simp] lemma one_q : (1 : E).q = 0 := rfl
@[simp] lemma one_r : (1 : E).r = 0 := rfl
@[simp] lemma one_s : (1 : E).s = 0 := rfl
@[simp] lemma add_p (x y : E) : (x + y).p = x.p + y.p := rfl
@[simp] lemma add_q (x y : E) : (x + y).q = x.q + y.q := rfl
@[simp] lemma add_r (x y : E) : (x + y).r = x.r + y.r := rfl
@[simp] lemma add_s (x y : E) : (x + y).s = x.s + y.s := rfl
@[simp] lemma neg_p (x : E) : (-x).p = -x.p := rfl
@[simp] lemma neg_q (x : E) : (-x).q = -x.q := rfl
@[simp] lemma neg_r (x : E) : (-x).r = -x.r := rfl
@[simp] lemma neg_s (x : E) : (-x).s = -x.s := rfl
@[simp] lemma sub_p (x y : E) : (x - y).p = x.p - y.p := rfl
@[simp] lemma sub_q (x y : E) : (x - y).q = x.q - y.q := rfl
@[simp] lemma sub_r (x y : E) : (x - y).r = x.r - y.r := rfl
@[simp] lemma sub_s (x y : E) : (x - y).s = x.s - y.s := rfl
@[simp] lemma mul_p (x y : E) : (x * y).p = x.p * y.p := rfl
@[simp] lemma mul_q (x y : E) : (x * y).q = x.p * y.q + x.q * y.p := rfl
@[simp] lemma mul_r (x y : E) : (x * y).r = x.p * y.r + x.r * y.p := rfl
@[simp] lemma mul_s (x y : E) : (x * y).s = x.p * y.s + x.s * y.p + x.q * y.r - x.r * y.q := rfl

instance instRing : Ring E where
  add_assoc a b c := by apply E.ext' <;> simp <;> ring
  zero_add a := by apply E.ext' <;> simp
  add_zero a := by apply E.ext' <;> simp
  add_comm a b := by apply E.ext' <;> simp <;> ring
  mul_assoc a b c := by apply E.ext' <;> simp <;> ring
  one_mul a := by apply E.ext' <;> simp
  mul_one a := by apply E.ext' <;> simp
  zero_mul a := by apply E.ext' <;> simp
  mul_zero a := by apply E.ext' <;> simp
  left_distrib a b c := by apply E.ext' <;> simp <;> ring
  right_distrib a b c := by apply E.ext' <;> simp <;> ring
  neg_add_cancel a := by apply E.ext' <;> simp
  sub_eq_add_neg a b := by apply E.ext' <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

def ι : ℚ →+* E where
  toFun c := ⟨c, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply E.ext' <;> simp
  map_zero' := rfl
  map_add' a b := by apply E.ext' <;> simp

@[simp] lemma ι_p (c : ℚ) : (ι c).p = c := rfl
@[simp] lemma ι_q (c : ℚ) : (ι c).q = 0 := rfl
@[simp] lemma ι_r (c : ℚ) : (ι c).r = 0 := rfl
@[simp] lemma ι_s (c : ℚ) : (ι c).s = 0 := rfl

instance instAlg : Algebra ℚ E := ι.toAlgebra' (fun c x => by apply E.ext' <;> simp <;> ring)

lemma smul_def' (c : ℚ) (x : E) : c • x = ι c * x := rfl

def coords : (Fin 4 → ℚ) →ₗ[ℚ] E where
  toFun v := ⟨v 0, v 1, v 2, v 3⟩
  map_add' v w := by apply E.ext' <;> simp
  map_smul' c v := by apply E.ext' <;> simp [smul_def']

instance : Module.Finite ℚ E :=
  Module.Finite.of_surjective coords (fun x => ⟨![x.p, x.q, x.r, x.s], by apply E.ext' <;> rfl⟩)

def fE : E →ₗ[ℚ] ℚ where
  toFun x := x.s
  map_add' x y := rfl
  map_smul' c x := by simp [smul_def']

@[simp] lemma fE_apply (x : E) : fE x = x.s := rfl

instance : Nontrivial E := ⟨⟨0, 1, fun h => by simpa using congrArg E.p h⟩⟩

lemma isUnit_of_p (x : E) (hx : x.p ≠ 0) : IsUnit x := by
  let y : E := ⟨x.p⁻¹, -x.q / x.p ^ 2, -x.r / x.p ^ 2, -x.s / x.p ^ 2⟩
  refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩ <;> apply E.ext' <;> simp [y] <;> field_simp <;> ring

instance : IsLocalRing E := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases h : x.p = 0
  · right; apply isUnit_of_p; simp [h]
  · left; exact isUnit_of_p x h

end OMA.Aux355250

open OMA.Aux355250 in
theorem OMA.solution : type_of% @OMA.S_mo_355250.main := by
  refine ⟨E, inferInstance, inferInstance, inferInstance, fE, inferInstance, ?_, ?_⟩
  · intro I hI
    rw [eq_bot_iff]
    intro x hx
    have key : ∀ a : E, (x * a).s = 0 := by
      intro a
      have hm : (MulOpposite.op a) • x ∈ I := I.smul_mem _ hx
      exact hI _ hm
    have h1 := key 1
    have h2 := key ⟨0, 1, 0, 0⟩
    have h3 := key ⟨0, 0, 1, 0⟩
    have h4 := key ⟨0, 0, 0, 1⟩
    simp at h1 h2 h3 h4
    rw [Submodule.mem_bot]
    apply E.ext' <;> simp <;> linarith
  · refine ⟨⟨1, 1, 0, 0⟩, ⟨0, 0, 1, -1⟩, ?_, ?_⟩
    · simp
    · simp
      norm_num
