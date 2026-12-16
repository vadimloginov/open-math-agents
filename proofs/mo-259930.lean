import OMAStatements.S_mo_259930
import Mathlib

-- Problem: mo-259930
-- Upstream: https://mathoverflow.net/questions/259930
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P259930
open OMA.S_mo_259930

instance iAdd (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance iZero (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance iNeg (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩

instance grp (A : AbGrp) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := (A.add_comm a A.zero).trans (A.zero_add a)
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem addE (A : AbGrp) (a b : A.Carrier) : A.add a b = a + b := rfl
theorem negE (A : AbGrp) (a : A.Carrier) : A.neg a = -a := rfl
theorem zeroE (A : AbGrp) : A.zero = (0 : A.Carrier) := rfl

def hom {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add
theorem fz {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := (hom f).map_zero
theorem fsub {A B : AbGrp} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (a - b) = f.toFun a - f.toFun b := (hom f).map_sub a b
theorem fs {A B : AbGrp} (f : AbHom A B) (z : ℤ) (a : A.Carrier) :
    f.toFun (z • a) = z • f.toFun a := map_zsmul (hom f) z a
theorem fsum {A B : AbGrp} (f : AbHom A B) {ι : Type} (s : Finset ι) (g : ι → A.Carrier) :
    f.toFun (∑ i ∈ s, g i) = ∑ i ∈ s, f.toFun (g i) := map_sum (hom f) g s

theorem signE (A : AbGrp) (k : ℕ) (x : A.Carrier) : signAct A k x = (-1 : ℤ) ^ k • x := by
  unfold signAct
  split
  · rename_i h
    rw [(Nat.even_iff.2 h).neg_one_pow, one_smul]
  · rename_i h
    rw [(Nat.odd_iff.2 (by omega)).neg_one_pow, neg_smul, one_smul]; rfl

theorem finSumE (A : AbGrp) (n : ℕ) (f : Fin n → A.Carrier) : finSum A n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum, zeroE]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    unfold finSum
    rw [ih]; rfl

theorem sgn0 {A : AbGrp} (m : ℕ) (a : A.Carrier) : (-1 : ℤ) ^ m • a = 0 ↔ a = 0 := by
  rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]

theorem sgn2 {A : AbGrp} (m : ℕ) (a : A.Carrier) : (-1 : ℤ) ^ m • ((-1 : ℤ) ^ m • a) = a := by
  rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]

theorem mkE (A : AbGrp) (S : SubgroupPred A) (x y : A.Carrier) :
    (Quot.mk (QuotientRel A S) x = Quot.mk (QuotientRel A S) y) ↔ S.mem (x - y) := by
  constructor
  · intro h
    have hw : ∀ y₁ y₂, QuotientRel A S y₁ y₂ → S.mem (x - y₁) = S.mem (x - y₂) := by
      intro y₁ y₂ h12
      have h12' : S.mem (y₁ - y₂) := by rw [sub_eq_add_neg]; exact h12
      apply propext
      constructor
      · intro h1
        have := S.mem_add h1 h12'
        rw [addE, sub_add_sub_cancel] at this; exact this
      · intro h1
        have := S.mem_add h1 (S.mem_neg h12')
        rw [addE, negE, neg_sub, sub_add_sub_cancel] at this; exact this
    have h2 := congrArg (Quot.lift (fun y => S.mem (x - y)) hw) h
    have h3 : S.mem (x - x) = S.mem (x - y) := h2
    rw [← h3, sub_self]; exact S.mem_zero
  · intro h
    apply Quot.sound
    rw [sub_eq_add_neg] at h; exact h

theorem isoOfSurj {A B : AbGrp} (S : SubgroupPred A) (f : AbHom A B)
    (hf : ∀ b, ∃ a, f.toFun a = b) (hS : ∀ x, S.mem x ↔ f.toFun x = B.zero) :
    Nonempty (AbIso (QuotientAbGrp A S) B) := by
  choose g hg using hf
  have hw : ∀ x y, QuotientRel A S x y → f.toFun x = f.toFun y := by
    intro x y h
    have h' : S.mem (x - y) := by rw [sub_eq_add_neg]; exact h
    have h2 := (hS _).1 h'
    rw [fsub] at h2
    exact sub_eq_zero.1 h2
  refine ⟨⟨⟨Quot.lift f.toFun hw, ?_⟩, ⟨fun b => Quot.mk _ (g b), ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨x⟩ ⟨y⟩
    exact f.map_add x y
  · intro x y
    refine (mkE A S (g (B.add x y)) (A.add (g x) (g y))).2 ((hS _).2 ?_)
    rw [fsub, hg, f.map_add, hg, hg]; exact sub_self _
  · rintro ⟨x⟩
    refine (mkE A S _ _).2 ((hS _).2 ?_)
    rw [fsub, hg]; exact sub_self _
  · intro y
    exact hg y

theorem isoQuot {A B : AbGrp} (S : SubgroupPred A) (S' : SubgroupPred B) (f : AbHom A B)
    (hf : ∀ b, ∃ a, f.toFun a = b) (hS : ∀ x, S.mem x ↔ S'.mem (f.toFun x)) :
    Nonempty (AbIso (QuotientAbGrp A S) (QuotientAbGrp B S')) := by
  refine isoOfSurj S ⟨fun x => Quot.mk _ (f.toFun x), fun x y => ?_⟩ ?_ ?_
  · rw [f.map_add]; rfl
  · rintro ⟨b⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, rfl⟩
  · intro x
    rw [hS]
    refine Iff.trans ?_ (mkE B S' (f.toFun x) B.zero).symm
    rw [zeroE, sub_zero]

theorem isoZero {A : AbGrp} (S : SubgroupPred A) (h : ∀ x, S.mem x) :
    Nonempty (AbIso (QuotientAbGrp A S) ZeroAbGrp) :=
  isoOfSurj S ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩ (fun _ => ⟨A.zero, rfl⟩)
    (fun x => ⟨fun _ => rfl, fun _ => h x⟩)

theorem isoSymm {A B : AbGrp} : Nonempty (AbIso A B) → Nonempty (AbIso B A) :=
  fun ⟨e⟩ => ⟨⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩⟩

theorem isoTrans {A B C : AbGrp} :
    Nonempty (AbIso A B) → Nonempty (AbIso B C) → Nonempty (AbIso A C) :=
  fun ⟨e⟩ ⟨f⟩ => ⟨⟨⟨fun x => f.toHom.toFun (e.toHom.toFun x),
      fun x y => by rw [e.toHom.map_add, f.toHom.map_add]⟩,
    ⟨fun x => e.invHom.toFun (f.invHom.toFun x),
      fun x y => by rw [f.invHom.map_add, e.invHom.map_add]⟩,
    fun x => by simp only [f.left_inv, e.left_inv],
    fun x => by simp only [f.right_inv, e.right_inv]⟩⟩

/-! Part 1 -/

theorem altSum {A : Type} [AddCommGroup A] (n : ℕ) (g : Fin (n + 2) → Fin (n + 1) → A)
    (hg : ∀ i j : Fin (n + 1), i.val ≤ j.val → g j.succ i = g i.castSucc j) :
    ∑ j : Fin (n + 2), ∑ i : Fin (n + 1), (-1 : ℤ) ^ (j.val + i.val) • g j i = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun x _ => if h : x.2.val < x.1.val then
      (⟨x.2.val, by omega⟩, ⟨x.1.val - 1, by omega⟩)
      else (⟨x.2.val + 1, by omega⟩, ⟨x.1.val, by omega⟩)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _
    by_cases h : i < j
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := hg ⟨i, hi⟩ ⟨j, by omega⟩ (by simp; omega)
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      simp only [h, dite_true, Nat.add_sub_cancel]
      rw [this, ← add_smul, show j + 1 + i = (i + j) + 1 by ring, pow_succ]
      simp
    · have := hg ⟨j, by omega⟩ ⟨i, hi⟩ (by simp; omega)
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      simp only [h, dite_false]
      rw [this, ← add_smul, show i + 1 + j = (j + i) + 1 by ring, pow_succ]
      simp
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _ _
    by_cases h : i < j
    · simp only [h, dite_true, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega
    · simp only [h, dite_false, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega
  · intro _ _; simp
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _
    by_cases h : i < j
    · have h2 : ¬ (j - 1 < i) := by omega
      simp [h, h2] <;> omega
    · have h2 : j < i + 1 := by omega
      simp [h, h2]

theorem depCast {α : Type} {B : α → AbGrp} (c : (a : α) → (B a).Carrier) {a b : α} (h : a = b) :
    (h ▸ c a : (B b).Carrier) = c b := by subst h; rfl

theorem deltaE (N : CoverNerve) (F : CechPresheaf N) (p : ℕ) (c : (CechCochainGrp N F p).Carrier)
    (s : N.Simplex (p + 1)) : (cechDelta N F p).toFun c s =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • (F.res j s).toFun (c (N.face j s)) := by
  refine (finSumE _ _ _).trans ?_
  exact Finset.sum_congr rfl fun j _ => signE _ _ _

theorem part1 (N : CoverNerve) (F : CechPresheaf N) (p : Nat)
    (c : (CechCochainGrp N F p).Carrier) :
    (cechDelta N F (p + 1)).toFun ((cechDelta N F p).toFun c) =
      (CechCochainGrp N F (p + 2)).zero := by
  funext s
  rw [deltaE]
  have h := altSum (p + 1) (fun (j : Fin (p + 3)) (i : Fin (p + 2)) =>
    (F.res j s).toFun ((F.res i (N.face j s)).toFun (c (N.face i (N.face j s))))) (by
      intro i j hij
      have := F.res_comp i j hij s (c _)
      rw [depCast c (N.face_face i j s hij)] at this
      exact this)
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deltaE, fsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fs, smul_smul, pow_add]

/-! Part 2 -/

def castHom {A B : AbGrp} (h : A = B) : AbHom A B :=
  ⟨fun x => h ▸ x, by subst h; intros; rfl⟩
theorem castcast {A B C : AbGrp} (e : A = B) (e1 : B = C) (e2 : A = C) (x : A.Carrier) :
    (castHom e1).toFun ((castHom e).toFun x) = (castHom e2).toFun x := by
  subst e; subst e1; rfl

def zeroHom (A B : AbGrp) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm⟩

section
variable (C : ℕ → AbGrp) (δ : (p : ℕ) → AbHom (C p) (C (p + 1)))
  (hδ : ∀ p x, (δ (p + 1)).toFun ((δ p).toFun x) = (C (p + 2)).zero) (n : ℕ)

def T (p q : ℕ) : AbGrp := if q = n then C p else ZeroAbGrp
theorem T_pos {p q : ℕ} (h : q = n) : T C n p q = C p := if_pos h

def ev {p q : ℕ} (h : q = n) : AbHom (T C n p q) (C p) := castHom (T_pos C n h)

variable {C n} in
theorem T_ext {p q : ℕ} {x y : (T C n p q).Carrier}
    (H : ∀ h : q = n, (ev C n h).toFun x = (ev C n h).toFun y) : x = y := by
  by_cases h : q = n
  · have := congrArg (castHom (T_pos C n h).symm).toFun (H h)
    unfold ev at this
    rwa [castcast _ _ rfl, castcast _ _ rfl] at this
  · have e : T C n p q = ZeroAbGrp := if_neg h
    clear H
    revert x y
    rw [e]
    intro x y; rfl

def dC (p q : ℕ) : AbHom (T C n p q) (T C n (p + 1) q) :=
  if h : q = n then
    ⟨fun x => (castHom (T_pos C n h).symm).toFun ((δ p).toFun ((ev C n h).toFun x)),
      fun x y => by rw [AbHom.map_add, AbHom.map_add, AbHom.map_add]⟩
  else zeroHom _ _

theorem ev_dC {p q : ℕ} (h : q = n) (x : (T C n p q).Carrier) :
    (ev C n h).toFun ((dC C δ n p q).toFun x) = (δ p).toFun ((ev C n h).toFun x) := by
  unfold dC
  rw [dif_pos h]
  exact castcast _ _ rfl _

include hδ in
theorem dC_sq (p q : ℕ) (x : (T C n p q).Carrier) :
    (dC C δ n (p + 1) q).toFun ((dC C δ n p q).toFun x) = 0 := by
  apply T_ext
  intro h
  rw [ev_dC, ev_dC, hδ, fz]; rfl

def X : CosimpChainComplex where
  term := T C n
  dInt _ _ := zeroHom _ _
  dCosimp := dC C δ n
  dInt_sq _ _ _ := rfl
  dCosimp_sq := dC_sq C δ hδ n
  d_comm _ _ _ := fz _

def E (k p : ℕ) (h : k + p = n) : AbHom (totalDegGrp (X C δ hδ n) k) (C p) :=
  ⟨fun x => (ev C n h).toFun (x p), fun x y => (ev C n h).map_add (x p) (y p)⟩

theorem tot_ext {k : ℕ} {x y : (totalDegGrp (X C δ hδ n) k).Carrier}
    (H : ∀ p h, (E C δ hδ n k p h).toFun x = (E C δ hδ n k p h).toFun y) : x = y :=
  funext fun p => T_ext fun h => H p h

theorem E_surj (k p : ℕ) (h : k + p = n) (c : (C p).Carrier) :
    ∃ x, (E C δ hδ n k p h).toFun x = c := by
  refine ⟨fun p' => if h' : k + p' = n then
    (castHom (T_pos C n h').symm).toFun
      ((castHom (congrArg C (show p = p' by omega))).toFun c) else (T C n p' (k + p')).zero, ?_⟩
  show (ev C n h).toFun (dite _ _ _) = c
  rw [dif_pos h]
  exact castcast _ _ rfl _

theorem ev_cast {p q q' : ℕ} (e : q = q') (x : (T C n p q).Carrier) (h : q' = n) :
    (ev C n h).toFun (e ▸ x) = (ev C n (e.trans h)).toFun x := by subst e; rfl

def D (k : ℕ) (x : (totalDegGrp (X C δ hδ n) (k + 1)).Carrier) :
    (totalDegGrp (X C δ hδ n) k).Carrier := totalDiffFun (X C δ hδ n) k x

theorem ED_zero (k : ℕ) (h : k + 0 = n) (x : (totalDegGrp (X C δ hδ n) (k + 1)).Carrier) :
    (E C δ hδ n k 0 h).toFun (D C δ hδ n k x) = 0 := fz (ev C n h)

theorem ED_succ (k m : ℕ) (h : k + (m + 1) = n)
    (x : (totalDegGrp (X C δ hδ n) (k + 1)).Carrier) :
    (E C δ hδ n k (m + 1) h).toFun (D C δ hδ n k x) =
      (-1 : ℤ) ^ (k + 1 + m) • (δ m).toFun ((E C δ hδ n (k + 1) m (by omega)).toFun x) := by
  show (ev C n h).toFun ((T C n (m + 1) (k + (m + 1))).add (T C n (m + 1) (k + (m + 1))).zero
    (signAct (T C n (m + 1) (k + (m + 1))) (k + 1 + m)
      ((dC C δ n m (k + (m + 1))).toFun ((Nat.add_right_comm k 1 m) ▸ x m)))) = _
  rw [AbGrp.zero_add, signE, fs, ev_dC]
  congr 2
  exact ev_cast C n (Nat.add_right_comm k 1 m) (x m) h

def DH (k : ℕ) : AbHom (totalDegGrp (X C δ hδ n) (k + 1)) (totalDegGrp (X C δ hδ n) k) :=
  ⟨D C δ hδ n k, fun x y => by
    apply tot_ext
    intro p h
    rw [AbHom.map_add]
    cases p with
    | zero => rw [ED_zero, ED_zero, ED_zero]; exact (add_zero _).symm
    | succ m => rw [ED_succ, ED_succ, ED_succ, AbHom.map_add, AbHom.map_add]; exact smul_add _ _ _⟩

theorem dED (k p : ℕ) (h : k + p = n) (x : (totalDegGrp (X C δ hδ n) (k + 1)).Carrier) :
    (δ p).toFun ((E C δ hδ n k p h).toFun (D C δ hδ n k x)) = 0 := by
  cases p with
  | zero => rw [ED_zero, fz]
  | succ m => rw [ED_succ, fs, hδ]; exact smul_zero _

theorem mem_tz (x : (totalDegGrp (X C δ hδ n) 0).Carrier) :
    (totalZeroSubgroup (X C δ hδ n)).mem x ↔
      (δ n).toFun ((E C δ hδ n 0 n (Nat.zero_add n)).toFun x) = 0 := by
  have hx' : (δ n).toFun ((E C δ hδ n 0 n (Nat.zero_add n)).toFun x) = 0 → ∀ m (h : m = n),
      (δ m).toFun ((E C δ hδ n 0 m (by omega)).toFun x) = 0 := by
    intro hx m h
    subst h
    exact hx
  have key : ∀ m (h : m = n), (ev C n h).toFun ((T C n (m + 1) m).add (T C n (m + 1) m).zero
      (signAct (T C n (m + 1) m) m ((dC C δ n m m).toFun
        ((castHom (congrArg (T C n m) (Nat.zero_add m))).toFun (x m))))) =
      (-1 : ℤ) ^ m • (δ m).toFun ((E C δ hδ n 0 m (by omega)).toFun x) := by
    intro m h
    rw [AbGrp.zero_add, signE, fs, ev_dC]
    congr 2
    exact castcast _ _ _ _
  constructor
  · intro hx
    have h1 := congrArg (ev C n rfl).toFun (hx n)
    have h2 := (key n rfl).symm.trans (h1.trans (fz _))
    exact (sgn0 _ _).1 h2
  · intro hx m
    apply T_ext
    intro h
    refine (key m h).trans ?_
    rw [hx' hx m h]
    exact (smul_zero _).trans (fz _).symm

def Tot : ChainComplex where
  deg := totalConnDegGrp (X C δ hδ n)
  d k := match k with
    | 0 => ⟨fun x => ⟨D C δ hδ n 0 x,(mem_tz C δ hδ n _).2 (dED C δ hδ n 0 n _ x)⟩,
        fun x y => Subtype.ext ((DH C δ hδ n 0).map_add x y)⟩
    | k + 1 => DH C δ hδ n (k + 1)
  d_sq k x := by
    have key : ∀ k (x : (totalDegGrp (X C δ hδ n) (k + 2)).Carrier),
        D C δ hδ n k (D C δ hδ n (k + 1) x) =
          (totalDegGrp (X C δ hδ n) k).zero := by
      intro k x
      apply tot_ext
      intro p h
      refine Eq.trans ?_ (fz _).symm
      cases p with
      | zero => exact ED_zero _ _ _ _ _ _ _
      | succ m => rw [ED_succ, dED]; exact smul_zero _
    cases k with
    | zero => exact Subtype.ext (key 0 x)
    | succ k => exact key (k + 1) x

def val (i : ℕ) : AbHom ((Tot C δ hδ n).deg i) (totalDegGrp (X C δ hδ n) i) :=
  match i with
  | 0 => ⟨fun x => x.val, fun _ _ => rfl⟩
  | _ + 1 => ⟨fun x => x, fun _ _ => rfl⟩

theorem val_inj (i : ℕ) {x y : ((Tot C δ hδ n).deg i).Carrier}
    (h : (val C δ hδ n i).toFun x = (val C δ hδ n i).toFun y) : x = y := by
  cases i with
  | zero => exact Subtype.ext h
  | succ i => exact h

theorem val_d (i : ℕ) (w : ((Tot C δ hδ n).deg (i + 1)).Carrier) :
    (val C δ hδ n i).toFun (((Tot C δ hδ n).d i).toFun w) =
      D C δ hδ n i ((val C δ hδ n (i + 1)).toFun w) := by
  cases i <;> rfl

theorem cyc (i p : ℕ) (h : i + p = n) (x : ((Tot C δ hδ n).deg i).Carrier)
    (hx : (cycleSubgroup (Tot C δ hδ n) i).mem x) :
    (δ p).toFun ((E C δ hδ n i p h).toFun ((val C δ hδ n i).toFun x)) = 0 := by
  cases i with
  | zero =>
    obtain rfl : p = n := by omega
    exact (mem_tz C δ hδ p _).1 x.2
  | succ j =>
    have h1 : ((Tot C δ hδ n).d j).toFun x = ((Tot C δ hδ n).deg j).zero := hx
    have h2 := congrArg (val C δ hδ n j).toFun h1
    rw [val_d] at h2
    have h3 := congrArg (E C δ hδ n j (p + 1) (by omega)).toFun (h2.trans (fz _))
    rw [ED_succ, fz] at h3
    exact (sgn0 _ _).1 h3

theorem cyc_surj (i p : ℕ) (h : i + p = n) (c : (C p).Carrier) (hc : (δ p).toFun c = 0) :
    ∃ x, (cycleSubgroup (Tot C δ hδ n) i).mem x ∧
      (E C δ hδ n i p h).toFun ((val C δ hδ n i).toFun x) = c := by
  obtain ⟨x, hx⟩ := E_surj C δ hδ n i p h c
  cases i with
  | zero =>
    obtain rfl : p = n := by omega
    exact ⟨⟨x, (mem_tz C δ hδ p _).2 (by rw [hx, hc])⟩, trivial, hx⟩
  | succ j =>
    refine ⟨x, ?_, hx⟩
    show ((Tot C δ hδ n).d j).toFun x = ((Tot C δ hδ n).deg j).zero
    apply val_inj
    refine (val_d C δ hδ n j x).trans ?_
    refine Eq.trans ?_ (fz _).symm
    show D C δ hδ n j x = 0
    apply tot_ext
    intro p' h'
    rw [fz]
    cases p' with
    | zero => exact ED_zero _ _ _ _ _ _ _
    | succ m =>
      obtain rfl : m = p := by omega
      rw [ED_succ, hx, hc]; exact smul_zero _

theorem tot_big (i : ℕ) (h : n < i) (x : ((Tot C δ hδ n).deg i).Carrier) :
    x = ((Tot C δ hδ n).deg i).zero :=
  val_inj C δ hδ n i (tot_ext C δ hδ n fun p h' => by omega)

end

section
variable (N : CoverNerve) (F : CechPresheaf N) (n : ℕ)

abbrev TT : ChainComplex := Tot (CechCochainGrp N F) (cechDelta N F) (part1 N F) n

theorem homIso (i p : ℕ) (h : i + p = n) :
    Nonempty (AbIso (HomologyGrp (TT N F n) i) (CechCohomGrp N F p)) := by
  refine isoQuot _ _ ⟨fun z => ⟨(E _ _ (part1 N F) n i p h).toFun ((val _ _ (part1 N F) n i).toFun z.val),
    cyc _ _ (part1 N F) n i p h z.val z.2⟩, ?_⟩ ?_ ?_
  · intro x y
    apply Subtype.ext
    show (E _ _ (part1 N F) n i p h).toFun ((val _ _ (part1 N F) n i).toFun
      (((TT N F n).deg i).add x.val y.val)) = _
    rw [AbHom.map_add, AbHom.map_add]; rfl
  · rintro ⟨c, hc⟩
    obtain ⟨x, hx, hxc⟩ := cyc_surj _ _ (part1 N F) n i p h c hc
    exact ⟨⟨x, hx⟩, Subtype.ext hxc⟩
  · rintro ⟨x, hx⟩
    constructor
    · rintro ⟨w, hw⟩
      have h1 := congrArg (val _ _ (part1 N F) n i).toFun hw
      rw [val_d] at h1
      have h2 := congrArg (E _ _ (part1 N F) n i p h).toFun h1
      cases p with
      | zero =>
        rw [ED_zero] at h2
        exact h2.symm
      | succ m =>
        rw [ED_succ, ← fs] at h2
        exact ⟨_, h2⟩
    · intro hb
      have aux : ∀ w : ((TT N F n).deg (i + 1)).Carrier,
          (E _ _ (part1 N F) n i p h).toFun (D _ _ (part1 N F) n i
            ((val _ _ (part1 N F) n (i + 1)).toFun w)) =
          (E _ _ (part1 N F) n i p h).toFun ((val _ _ (part1 N F) n i).toFun x) →
          (boundarySubgroup (TT N F n) i).mem ⟨x, hx⟩ := by
        intro w hw
        refine ⟨w, val_inj _ _ (part1 N F) n i ?_⟩
        rw [val_d]
        apply tot_ext
        intro p' h'
        obtain rfl : p' = p := by omega
        exact hw
      cases p with
      | zero =>
        apply aux ((TT N F n).deg (i + 1)).zero
        refine (ED_zero _ _ _ _ _ _ _).trans ?_
        exact Eq.symm hb
      | succ m =>
        obtain ⟨b, hb⟩ := hb
        obtain ⟨w, hw⟩ := E_surj _ _ (part1 N F) n (i + 1) m (by omega)
          ((-1 : ℤ) ^ (i + 1 + m) • b)
        apply aux w
        refine (ED_succ _ _ _ _ _ _ _ _).trans ?_
        refine (congrArg (fun t => (-1 : ℤ) ^ (i + 1 + m) • (cechDelta N F m).toFun t) hw).trans ?_
        show (-1 : ℤ) ^ (i + 1 + m) • (cechDelta N F m).toFun ((-1 : ℤ) ^ (i + 1 + m) • b) = _
        rw [fs, sgn2]; exact hb

theorem homZero (i : ℕ) (h : n < i) :
    Nonempty (AbIso (HomologyGrp (TT N F n) i) ZeroAbGrp) := by
  refine isoZero _ ?_
  rintro ⟨x, hx⟩
  obtain rfl := tot_big _ _ (part1 N F) n i h x
  exact (boundarySubgroup (TT N F n) i).mem_zero

end

theorem loopIso (C : ChainComplex) (i : ℕ) :
    Nonempty (AbIso (HomologyGrp (loopComplex C) i) (HomologyGrp C (i + 1))) := by
  cases i with
  | zero =>
    refine isoQuot _ _ ⟨fun z => z.val, fun _ _ => rfl⟩ (fun b => ⟨⟨b, trivial⟩, rfl⟩) ?_
    intro x
    exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  | succ m =>
    have hc : ∀ x : (C.deg (m + 2)).Carrier, (cycleSubgroup (loopComplex C) (m + 1)).mem x ↔
        (cycleSubgroup C (m + 2)).mem x := by
      intro x
      cases m with
      | zero => exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      | succ m => exact Iff.rfl
    refine isoQuot _ _ ⟨fun z => ⟨z.val, (hc _).1 z.2⟩, fun _ _ => rfl⟩
      (fun b => ⟨⟨b.val, (hc _).2 b.2⟩, rfl⟩) ?_
    intro x
    exact Iff.rfl

/-! Part 3 -/

abbrev ap {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : ℤ := x i

abbrev cZ : CechPresheaf circleNerve := constPresheaf circleNerve IntAbGrp
abbrev sZ : CechPresheaf sphereNerve := constPresheaf sphereNerve IntAbGrp

theorem c0 (c : Fin 3 → ℤ) (b : Fin 3 → ℤ) : (cechDelta circleNerve cZ 0).toFun c = b ↔
    (c 1 - c 0 = b 0 ∧ c 2 - c 0 = b 1 ∧ c 2 - c 1 = b 2) := by
  have key : (cechDelta circleNerve cZ 0).toFun c =
      (![0 + c 1 + -(c 0), 0 + c 2 + -(c 0), 0 + c 2 + -(c 1)] : Fin 3 → ℤ) := by
    funext s
    change Fin 3 at s
    fin_cases s <;> rfl
  rw [key]
  constructor
  · intro h
    have h0 : 0 + c 1 + -(c 0) = b 0 := congrFun h (0 : Fin 3)
    have h1 : 0 + c 2 + -(c 0) = b 1 := congrFun h (1 : Fin 3)
    have h2 : 0 + c 2 + -(c 1) = b 2 := congrFun h (2 : Fin 3)
    omega
  · rintro ⟨e0, e1, e2⟩
    funext s
    change Fin 3 at s
    fin_cases s
    · show 0 + c 1 + -(c 0) = b 0
      omega
    · show 0 + c 2 + -(c 0) = b 1
      omega
    · show 0 + c 2 + -(c 1) = b 2
      omega

theorem s0 (c : Fin 4 → ℤ) (b : Fin 6 → ℤ) : (cechDelta sphereNerve sZ 0).toFun c = b ↔
    (c 1 - c 0 = b 0 ∧ c 2 - c 0 = b 1 ∧ c 3 - c 0 = b 2 ∧ c 2 - c 1 = b 3 ∧ c 3 - c 1 = b 4 ∧
      c 3 - c 2 = b 5) := by
  have key : (cechDelta sphereNerve sZ 0).toFun c =
      (![0 + c 1 + -(c 0), 0 + c 2 + -(c 0), 0 + c 3 + -(c 0), 0 + c 2 + -(c 1),
        0 + c 3 + -(c 1), 0 + c 3 + -(c 2)] : Fin 6 → ℤ) := by
    funext s
    change Fin 6 at s
    fin_cases s <;> rfl
  rw [key]
  constructor
  · intro h
    have h0 : 0 + c 1 + -(c 0) = b 0 := congrFun h (0 : Fin 6)
    have h1 : 0 + c 2 + -(c 0) = b 1 := congrFun h (1 : Fin 6)
    have h2 : 0 + c 3 + -(c 0) = b 2 := congrFun h (2 : Fin 6)
    have h3 : 0 + c 2 + -(c 1) = b 3 := congrFun h (3 : Fin 6)
    have h4 : 0 + c 3 + -(c 1) = b 4 := congrFun h (4 : Fin 6)
    have h5 : 0 + c 3 + -(c 2) = b 5 := congrFun h (5 : Fin 6)
    omega
  · rintro ⟨e0, e1, e2, e3, e4, e5⟩
    funext s
    change Fin 6 at s
    fin_cases s
    · show 0 + c 1 + -(c 0) = b 0
      omega
    · show 0 + c 2 + -(c 0) = b 1
      omega
    · show 0 + c 3 + -(c 0) = b 2
      omega
    · show 0 + c 2 + -(c 1) = b 3
      omega
    · show 0 + c 3 + -(c 1) = b 4
      omega
    · show 0 + c 3 + -(c 2) = b 5
      omega

theorem s1 (c : Fin 6 → ℤ) (b : Fin 4 → ℤ) : (cechDelta sphereNerve sZ 1).toFun c = b ↔
    (c 3 - c 1 + c 0 = b 0 ∧ c 4 - c 2 + c 0 = b 1 ∧ c 5 - c 2 + c 1 = b 2 ∧
      c 5 - c 4 + c 3 = b 3) := by
  have key : (cechDelta sphereNerve sZ 1).toFun c =
      (![0 + c 3 + -(c 1) + c 0, 0 + c 4 + -(c 2) + c 0, 0 + c 5 + -(c 2) + c 1,
        0 + c 5 + -(c 4) + c 3] : Fin 4 → ℤ) := by
    funext s
    change Fin 4 at s
    fin_cases s <;> rfl
  rw [key]
  constructor
  · intro h
    have h0 : 0 + c 3 + -(c 1) + c 0 = b 0 := congrFun h (0 : Fin 4)
    have h1 : 0 + c 4 + -(c 2) + c 0 = b 1 := congrFun h (1 : Fin 4)
    have h2 : 0 + c 5 + -(c 2) + c 1 = b 2 := congrFun h (2 : Fin 4)
    have h3 : 0 + c 5 + -(c 4) + c 3 = b 3 := congrFun h (3 : Fin 4)
    omega
  · rintro ⟨e0, e1, e2, e3⟩
    funext s
    change Fin 4 at s
    fin_cases s
    · show 0 + c 3 + -(c 1) + c 0 = b 0
      omega
    · show 0 + c 4 + -(c 2) + c 0 = b 1
      omega
    · show 0 + c 5 + -(c 2) + c 1 = b 2
      omega
    · show 0 + c 5 + -(c 4) + c 3 = b 3
      omega

theorem circ1 : Nonempty (AbIso (CechCohomGrp circleNerve cZ 1) IntAbGrp) := by
  refine isoOfSurj _ ⟨fun z => (@ap 3 z.val 0 - @ap 3 z.val 1 + @ap 3 z.val 2 : ℤ), ?_⟩ ?_ ?_
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    change Fin 3 → ℤ at x y
    show ((x 0 + y 0) - (x 1 + y 1) + (x 2 + y 2) : ℤ) = (x 0 - x 1 + x 2) + (y 0 - y 1 + y 2)
    ring
  · intro t
    change ℤ at t
    refine ⟨⟨(![t, 0, 0] : Fin 3 → ℤ), funext fun s => Empty.elim s⟩, ?_⟩
    show (t - 0 + 0 : ℤ) = t
    ring
  · rintro ⟨x, hx⟩
    change Fin 3 → ℤ at x
    show (∃ b : Fin 3 → ℤ, (cechDelta circleNerve cZ 0).toFun b = x) ↔ (x 0 - x 1 + x 2 : ℤ) = 0
    constructor
    · rintro ⟨b, hb⟩
      have := (c0 b x).1 hb
      omega
    · intro h
      refine ⟨![0, x 0, x 1], (c0 _ x).2 ?_⟩
      show (x 0 - 0 : ℤ) = x 0 ∧ (x 1 - 0 : ℤ) = x 1 ∧ (x 1 - x 0 : ℤ) = x 2
      omega

theorem circ0 : Nonempty (AbIso (CechCohomGrp circleNerve cZ 0) IntAbGrp) := by
  refine isoOfSurj _ ⟨fun z => @ap 3 z.val 0,fun _ _ => rfl⟩ ?_ ?_
  · intro t
    change ℤ at t
    refine ⟨⟨(fun _ => t : Fin 3 → ℤ), (c0 _ (fun _ => 0)).2 ?_⟩, rfl⟩
    simp
  · rintro ⟨x, hx⟩
    change Fin 3 → ℤ at x
    have hx' := (c0 x (fun _ => 0)).1 hx
    show x = (fun _ => (0 : ℤ)) ↔ x 0 = 0
    constructor
    · intro h; rw [h]
    · intro h
      funext s
      fin_cases s
      · exact h
      · show x 1 = 0
        omega
      · show x 2 = 0
        omega

theorem circ2 : Nonempty (AbIso (CechCohomGrp circleNerve cZ 2) ZeroAbGrp) := by
  refine isoZero _ ?_
  rintro ⟨x, hx⟩
  exact ⟨(CechCochainGrp circleNerve cZ 1).zero, funext fun s => Empty.elim s⟩

theorem sph2 : Nonempty (AbIso (CechCohomGrp sphereNerve sZ 2) IntAbGrp) := by
  refine isoOfSurj _ ⟨fun z => (@ap 4 z.val 3 - @ap 4 z.val 2 + @ap 4 z.val 1 -
    @ap 4 z.val 0 : ℤ), ?_⟩ ?_ ?_
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    change Fin 4 → ℤ at x y
    show ((x 3 + y 3) - (x 2 + y 2) + (x 1 + y 1) - (x 0 + y 0) : ℤ) =
      (x 3 - x 2 + x 1 - x 0) + (y 3 - y 2 + y 1 - y 0)
    ring
  · intro t
    change ℤ at t
    refine ⟨⟨(![0, 0, 0, t] : Fin 4 → ℤ), funext fun s => Empty.elim s⟩, ?_⟩
    show (t - 0 + 0 - 0 : ℤ) = t
    ring
  · rintro ⟨x, hx⟩
    change Fin 4 → ℤ at x
    show (∃ b : Fin 6 → ℤ, (cechDelta sphereNerve sZ 1).toFun b = x) ↔
      (x 3 - x 2 + x 1 - x 0 : ℤ) = 0
    constructor
    · rintro ⟨b, hb⟩
      have := (s1 b x).1 hb
      omega
    · intro h
      refine ⟨![0, 0, 0, x 0, x 1, x 2], (s1 _ x).2 ?_⟩
      show (x 0 - 0 + 0 : ℤ) = x 0 ∧ (x 1 - 0 + 0 : ℤ) = x 1 ∧ (x 2 - 0 + 0 : ℤ) = x 2 ∧
        (x 2 - x 1 + x 0 : ℤ) = x 3
      omega

theorem sph1 : Nonempty (AbIso (CechCohomGrp sphereNerve sZ 1) ZeroAbGrp) := by
  refine isoZero _ ?_
  rintro ⟨x, hx⟩
  change Fin 6 → ℤ at x
  have hx' := (s1 x (fun _ => 0)).1 hx
  refine ⟨(![0, x 0, x 1, x 2] : Fin 4 → ℤ), (s0 _ x).2 ?_⟩
  show (x 0 - 0 : ℤ) = x 0 ∧ (x 1 - 0 : ℤ) = x 1 ∧ (x 2 - 0 : ℤ) = x 2 ∧
    (x 1 - x 0 : ℤ) = x 3 ∧ (x 2 - x 0 : ℤ) = x 4 ∧ (x 2 - x 1 : ℤ) = x 5
  omega

theorem sph0 : Nonempty (AbIso (CechCohomGrp sphereNerve sZ 0) IntAbGrp) := by
  refine isoOfSurj _ ⟨fun z => @ap 4 z.val 0,fun _ _ => rfl⟩ ?_ ?_
  · intro t
    change ℤ at t
    refine ⟨⟨(fun _ => t : Fin 4 → ℤ), (s0 _ (fun _ => 0)).2 ?_⟩, rfl⟩
    simp
  · rintro ⟨x, hx⟩
    change Fin 4 → ℤ at x
    have hx' := (s0 x (fun _ => 0)).1 hx
    show x = (fun _ => (0 : ℤ)) ↔ x 0 = 0
    constructor
    · intro h; rw [h]
    · intro h
      funext s
      fin_cases s
      · exact h
      · show x 1 = 0
        omega
      · show x 2 = 0
        omega
      · show x 3 = 0
        omega

theorem dC_self (C : ℕ → AbGrp) (δ : (p : ℕ) → AbHom (C p) (C (p + 1))) (n p : ℕ)
    (c : (C p).Carrier) :
    (dC C δ n p n).toFun ((castHom (T_pos C n rfl).symm).toFun c) =
      (castHom (T_pos C n rfl).symm).toFun ((δ p).toFun c) := by
  apply T_ext
  intro h
  rw [ev_dC]
  unfold ev
  rw [castcast _ _ rfl, castcast _ _ rfl]; rfl

theorem final : type_of% @OMA.S_mo_259930.main := by
  refine ⟨part1, fun N F => ⟨fun n => X _ _ (part1 N F) n, fun n => TT N F n,
    fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    circ1, circ0, circ2, sph2, sph1, sph0⟩
  · intro n p c
    exact dC_self _ _ n p c
  · intro n x p
    rfl
  · intro n k x p
    rfl
  · intro n i h
    exact homIso N F n i (n - i) (by omega)
  · intro n i h
    exact homZero N F n i h
  · intro n i
    refine isoTrans (loopIso _ i) ?_
    by_cases h : i ≤ n
    · exact isoTrans (homIso N F (n + 1) (i + 1) (n - i) (by omega))
        (isoSymm (homIso N F n i (n - i) (by omega)))
    · exact isoTrans (homZero N F (n + 1) (i + 1) (by omega))
        (isoSymm (homZero N F n i (by omega)))

end P259930

theorem OMA.solution : type_of% @OMA.S_mo_259930.main := P259930.final
