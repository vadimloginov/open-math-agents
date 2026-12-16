import OMAStatements.S_mo_227900
import Mathlib

-- Problem: mo-227900
-- Upstream: https://mathoverflow.net/questions/227900
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_227900
namespace OMA.Aux_mo_227900

lemma uniqueIso {E F : BinStruct} (w : WellFoundedStruct E) (e : Extensional F)
    (f g : StructIso E F) (x : ℕ) : f.toFun x = g.toFun x := by
  induction x using WellFounded.induction w with
  | h x ih =>
    apply e
    intro z
    have step (a b : StructIso E F)
        (eq : ∀ y, E y x = true → a.toFun y = b.toFun y)
        (hz : F z (a.toFun x) = true) : F z (b.toFun x) = true := by
      have hy : E (a.invFun z) x = true := by
        rw [a.map_rel, a.right_inv, hz]
      have he := eq _ hy
      rw [b.map_rel, ← he, a.right_inv] at hy
      exact hy
    exact Bool.eq_iff_iff.mpr ⟨step f g ih, step g f fun y h => (ih y h).symm⟩

lemma ack : IsCTMCode ackermannStruct := by
  refine ⟨Nat.lt_wfRel.wf.mono ?_, fun _ _ h => Nat.eq_of_testBit_eq h, 0, ?_⟩
  · intro a b h
    change a < b
    by_contra! hn
    have t := Nat.testBit_eq_false_of_lt (hn.trans_lt Nat.lt_two_pow_self)
    exact Bool.false_ne_true (t.symm.trans h)
  · simp [ackermannStruct]

lemma shift (k : ℕ) (E : BinStruct) :
    emptySetEvent 0 (logicAct (permSwap 0 k) E) ↔ emptySetEvent k E := by
  have t : (permSwap 0 k).invFun 0 = k := by simp [permSwap]
  unfold emptySetEvent logicAct
  rw [t]
  constructor
  · intro h y
    simpa only [PermNat.left_inv] using h ((permSwap 0 k).toFun y)
  · exact fun h y => h _

lemma uniq {E : BinStruct} (h : IsCTMCode E) {j k : ℕ}
    (a : emptySetEvent j E) (b : emptySetEvent k E) : j = k :=
  h.2.1 j k fun z => (a z).trans (b z).symm

lemma total (a : QNonneg) (f : ℕ → QNonneg) (h : ∀ i, qEq (f i) a) (n : ℕ) :
    let s := sumQ n (fun i => f i.val)
    s.num * a.den = n * a.num * s.den := by
  induction n with
  | zero => simp [sumQ, qZero]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [sumQ]
    generalize sumQ n (fun i => f i.val) = s at ih ⊢
    change (s.num * (f n).den + (f n).num * s.den) * a.den =
      (n+1) * a.num * (s.den * (f n).den)
    have t := h n
    unfold qEq at t
    linear_combination (f n).den * ih + s.den * t

lemma bound {a b c : QNonneg} (h : qLe a b) (t : qLe b c) : qLe a c := by
  unfold qLe at *
  apply Nat.le_of_mul_le_mul_right _ b.den_pos
  calc
    _ = a.num * b.den * c.den := by ring
    _ ≤ b.num * a.den * c.den := Nat.mul_le_mul_right _ h
    _ = b.num * c.den * a.den := by ring
    _ ≤ c.num * b.den * a.den := Nat.mul_le_mul_right _ t
    _ = _ := by ring

lemma impossible {X : BinStruct → Prop} (sub : ∀ E, X E → IsCTMCode E)
    (μ : ProbMeasure X) : ¬ IsPermInvariant μ := by
  intro hi
  let f := fun k => μ.val (emptySetEvent k)
  let a := f 0
  have eq (i : ℕ) : qEq (f i) a := by
    have t := hi (permSwap 0 i) (emptySetEvent 0)
    rw [show (fun E => emptySetEvent 0 (logicAct (permSwap 0 i) E)) =
      emptySetEvent i from funext fun E => propext (shift i E)] at t
    exact t
  let n := a.den + 1
  let s := sumQ n (fun i => f i.val)
  have hs : s.num ≤ s.den := by
    have d := μ.disjoint_fin_sum n emptySetEvent
      (fun _ _ E _ _ hx => uniq (sub E hx))
    have l : qLe s qOne := bound (le_of_eq (Eq.symm d) : qLe s
      (μ.val (fun E => ∃ k, k < n ∧ emptySetEvent k E)))
      (bound (μ.mono (B := X) fun _ hx _ => hx) (le_of_eq μ.val_X))
    simpa [qLe, qOne] using l
  have z : a.num = 0 := by
    by_contra! ha
    have t : n * a.num * s.den ≤ a.den * s.den := by
      rw [← total a f eq n, Nat.mul_comm a.den]
      exact Nat.mul_le_mul_right _ hs
    have u := Nat.le_of_mul_le_mul_right t s.den_pos
    exact Nat.not_succ_le_self a.den ((Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero ha)).trans u)
  have v := μ.countable_zero emptySetEvent (fun E hx => (sub E hx).2.2) (by
    intro i
    have t := eq i
    change (f i).num * a.den = a.num * (f i).den at t
    rw [z, zero_mul] at t
    have u := (Nat.mul_eq_zero.mp t).resolve_right a.den_pos.ne'
    change qEq (f i) qZero
    simp [qEq, qZero, u])
  have o := μ.val_X
  have p := (μ.val X).den_pos
  simp [qEq, qZero, qOne] at v o
  omega

open scoped Classical

noncomputable def point (A : BinStruct → Prop) : QNonneg :=
  if A ackermannStruct then qOne else qZero

lemma pointSum (A : ℕ → BinStruct → Prop) (n : ℕ)
    (d : ∀ j k, j < n → k < n → A j ackermannStruct → A k ackermannStruct → j = k) :
    sumQ n (fun i => point (A i.val)) = point (fun E => ∃ k, k < n ∧ A k E) := by
  induction n with
  | zero => simp [sumQ, point]
  | succ n ih =>
    rw [sumQ]
    have t := ih (fun j k hj hk => d j k (by omega) (by omega))
    change qAdd (sumQ n (fun i => point (A i.val))) (point (A n)) = _
    rw [t]
    have splitEx : (∃ k, k < n+1 ∧ A k ackermannStruct) ↔
        (∃ k, k < n ∧ A k ackermannStruct) ∨ A n ackermannStruct := by
      constructor
      · rintro ⟨k,hk,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l | rfl
        · exact Or.inl ⟨k,l,h⟩
        · exact Or.inr h
      · rintro (⟨k,hk,h⟩ | h)
        · exact ⟨k,by omega,h⟩
        · exact ⟨n,by omega,h⟩
    simp only [point, splitEx]
    by_cases h : ∃ k, k < n ∧ A k ackermannStruct
    · have hn : ¬ A n ackermannStruct := by
        obtain ⟨k,hk,hk'⟩ := h
        exact fun ha => hk.ne (d k n (by omega) (by omega) hk' ha)
      simp [h, hn]
      rfl
    · by_cases hn : A n ackermannStruct <;> simp [h, hn] <;> rfl

noncomputable def dirac : ProbMeasure IsCTMCode where
  val := point
  val_X := by simp [point, ack, qEq]
  mono := by
    intro A B h
    by_cases ha : A ackermannStruct
    · simp [point, ha, h _ ack ha, qLe]
    · simp [point, ha, qLe, qZero]
  disjoint_fin_sum := by
    intro n A h
    rw [pointSum A n (fun j k hj hk => h j k _ hj hk ack)]
    rfl
  countable_zero := by
    intro A cover h
    obtain ⟨k,hk⟩ := cover _ ack
    simpa [point, ack, hk] using h k

end OMA.Aux_mo_227900
open OMA.Aux_mo_227900

theorem OMA.solution : type_of% @OMA.S_mo_227900.main := by
  refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩, ⟨ack, ?_⟩, ?_, ?_, ?_⟩
  · intro E F
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨⟨g, fun m n => by simp [logicAct, g.left_inv]⟩⟩
    · rintro ⟨f⟩
      refine ⟨f.toPermNat, ?_⟩
      funext m n
      unfold logicAct
      rw [f.map_rel, f.right_inv, f.right_inv]
  · intro E w e f x
    exact uniqueIso w e f ⟨permId, fun _ _ => rfl⟩ x
  · exact fun _ _ w _ _ e => uniqueIso w e
  · rintro g E ⟨w,e,x,h⟩
    refine ⟨InvImage.wf g.invFun w, ?_, g.toFun x, ?_⟩
    · intro a b hab
      have t := e (g.invFun a) (g.invFun b) fun z => by
        simpa [logicAct, g.left_inv] using hab (g.toFun z)
      simpa only [g.right_inv] using congrArg g.toFun t
    · simp [logicAct, g.left_inv, h]
  · intro X sub _
    exact ⟨fun _ _ E hx => uniq (sub E hx), fun E hx => (sub E hx).2.2,
      shift, impossible sub⟩
  · intro μ h
    let a := μ.val IsCTMCode
    have l : qLe a (qPowHalf a.den) := by
      refine bound (μ.mono (A := IsCTMCode) ?_) (h a.den)
      intro E _ he i _
      exact Bool.eq_false_iff.mpr (he.1.irrefl.irrefl i)
    change qEq a qZero
    simp [qLe, qPowHalf] at l
    suffices a.num = 0 by simp [qEq, qZero, this]
    by_contra! hn
    exact Nat.not_lt_of_ge ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)).trans l)
      Nat.lt_two_pow_self
  · refine ⟨dirac, ?_, ?_, impossible (fun _ h => h) dirac⟩
    · have h : emptySetEvent 0 ackermannStruct := by simp [emptySetEvent, ackermannStruct]
      simp [dirac, point, h, qEq]
    · have h : ¬ emptySetEvent 1 ackermannStruct := fun t => Bool.false_ne_true (t 0).symm
      simp [dirac, point, h, qEq]
