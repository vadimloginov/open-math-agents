import OMAStatements.S_mo_425985
import Mathlib

-- Problem: mo-425985
-- Upstream: https://mathoverflow.net/questions/425985
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_425985
open OMA.S_mo_425985
variable (M : MixedComplex) {i j l : ℤ}

lemma cz (h : i = j) : mCast M h (M.obj i).zero = (M.obj j).zero := by
  subst j
  rfl

lemma ca (h : i = j) (x y : (M.obj i).carrier) :
    mCast M h ((M.obj i).add x y) = (M.obj j).add (mCast M h x) (mCast M h y) := by
  subst j
  rfl

lemma cc (h : i = j) (g : j = l) (x : (M.obj i).carrier) :
    mCast M g (mCast M h x) = mCast M (h.trans g) x := by
  subst j l
  rfl

lemma cd (h : i = j) (g : j - 1 = l) (x : (M.obj i).carrier) :
    mCast M g (M.d j (mCast M h x)) = mCast M (by omega : i - 1 = l) (M.d i x) := by
  subst j
  rfl

lemma cb (h : i = j) (g : j + 1 = l) (x : (M.obj i).carrier) :
    mCast M g (M.B j (mCast M h x)) = mCast M (by omega : i + 1 = l) (M.B i x) := by
  subst j
  rfl

lemma cross (h : i + 1 - 1 = j) (g : i - 1 + 1 = j) (x : (M.obj i).carrier) :
    (M.obj j).add (mCast M h (M.d _ (M.B i x))) (mCast M g (M.B _ (M.d i x))) =
      (M.obj j).zero := by
  have e : j = i := by omega
  subst e
  exact M.dB_anticomm j x

lemma az (G : AbGrp) (x : G.carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

lemma square (n : ℤ) (x : TateChain M n) :
    tateDiff M (n-1) (tateDiff M n x) = tateZero M (n-1-1) := by
  funext k
  simp only [tateDiff, tateZero, M.d_add, M.B_add, ca, cd, cb, M.d_sq, M.B_sq,
    cz, AbGrp.zero_add, az, cross]

variable (H : HasTrivialAction M)
include H

lemma td (n : ℤ) (x : TateChain M n) (k : ℤ) :
    tateDiff M n x k = mCast M (by omega : n + 2*k - 1 = n-1 + 2*k)
      (M.d _ (x k)) := by
  unfold tateDiff
  rw [H, cz, az]

omit H in
lemma ce (h : i = j) (x : (M.obj i).carrier) :
    mCast M h x = (M.obj j).zero ↔ x = (M.obj i).zero := by
  subst j
  rfl

lemma cyc (n : ℤ) (x : TateChain M n) (k : ℤ) :
    tateDiff M n x k = (M.obj _).zero ↔ M.d _ (x k) = (M.obj _).zero := by
  rw [td M H, ce M]

def proj (n k : ℤ) : TateHomology M n → ChainHomology M (n+2*k) :=
  Quot.lift (fun x : TateCycle M n => Quot.mk (ChainHomRel M (n+2*k))
    ⟨x.val k, (cyc M H n x.val k).mp (congrFun x.property k)⟩) (by
      rintro x y ⟨b,hb⟩
      apply Quot.sound
      refine ⟨mCast M (by omega : n+1+2*k = n+2*k+1) (b k), ?_⟩
      have e := congrFun hb k
      simp only [td M H, cc, tateAdd, tateNeg] at e
      rw [cd]
      exact e)

omit H in
lemma dz (n : ℤ) : M.d n (M.obj n).zero = (M.obj _).zero := by
  have e := M.d_add n (M.obj n).zero (M.obj n).zero
  rw [AbGrp.zero_add] at e
  have a := congrArg (fun z => (M.obj (n-1)).add z ((M.obj (n-1)).neg (M.d n (M.obj n).zero))) e
  rw [AbGrp.add_neg_cancel, AbGrp.add_assoc, AbGrp.add_neg_cancel, az] at a
  exact a.symm

def spike (n k : ℤ) (x : (M.obj (n+2*k)).carrier) : TateChain M n :=
  fun j => if h : j = k then h.symm ▸ x else (M.obj _).zero

lemma sc (n k : ℤ) (x : ChainCycle M (n+2*k)) :
    tateDiff M n (spike M n k x.val) = tateZero M (n-1) := by
  funext j
  apply (cyc M H _ _ _).mpr
  by_cases h : j = k
  · subst j
    rw [spike, dif_pos rfl]
    exact x.property
  · rw [spike, dif_neg h, dz]

lemma liftClass (n k : ℤ) (c : ChainHomology M (n+2*k)) :
    ∃ b, proj M H n k b = c ∧
      ∀ j, j ≠ k → proj M H n j b = chainHomZero M (n+2*j) := by
  induction c using Quot.inductionOn with
  | _ x =>
    refine ⟨Quot.mk _ ⟨_, sc M H n k x⟩, ?_, ?_⟩
    · unfold proj
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      change spike M n k x.val k = x.val
      simp [spike]
    · intro j hj
      unfold proj chainHomZero
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      change spike M n k x.val j = _
      rw [spike, dif_neg hj]

omit H in
lemma cancel (G : AbGrp) (x y : G.carrier) (h : G.zero = G.add x (G.neg y)) :
    x = y := by
  have e := congrArg (fun z => G.add z y) h
  rw [G.zero_add, G.add_assoc, G.add_comm (G.neg y), G.add_neg_cancel, az] at e
  exact e.symm

omit H
variable (A : AbGrp)

lemma emz (n : ℤ) (x : TateChain (emMixed A) n) :
    tateDiff (emMixed A) n x = tateZero (emMixed A) (n-1) := by
  funext k
  apply (cyc _ (fun _ _ => rfl) _ _ _).mpr
  rfl

def readEm (n : ℤ) : TateHomology (emMixed A) n → TateChain (emMixed A) n :=
  Quot.lift (fun x : TateCycle (emMixed A) n => x.val) (by
    rintro x y ⟨b,h⟩
    funext j
    have e := congrFun h j
    simp only [emz, tateZero, cz, tateAdd, tateNeg] at e
    exact cancel _ _ _ e)

def writeEm (n : ℤ) (x : TateChain (emMixed A) n) : TateHomology (emMixed A) n :=
  Quot.mk _ ⟨x, emz A n x⟩

lemma uniq (i : ℤ) (h : i ≠ 0) : Subsingleton ((emMixed A).obj i).carrier := by
  change Subsingleton (emObj A i).carrier
  rw [emObj, if_neg h]
  exact inferInstanceAs (Subsingleton Unit)

def pairG : AbGrp where
  carrier := ℤ × ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel

def W : MixedComplex where
  obj _ := pairG
  d _ _ := (0,0)
  d_add _ _ _ := rfl
  d_sq _ _ := rfl
  B _ x := (0,x.1)
  B_add _ _ _ := rfl
  B_sq _ _ := rfl
  dB_anticomm n _ := by
    have aux (i j : ℤ) (e : i = j) :
        (e ▸ (pairG.zero : (fun _ : ℤ => pairG.carrier) i) :
          (fun _ : ℤ => pairG.carrier) j) = pairG.zero := by subst j; rfl
    erw [aux _ _ (Int.add_sub_cancel n 1), aux _ _ (Int.sub_add_cancel n 1)]
    rfl

lemma wc (h : i = j) (x : (W.obj i).carrier) : mCast W h x = (x : ℤ × ℤ) := by
  subst j
  rfl

lemma wd (n : ℤ) (x : TateChain W n) (k : ℤ) :
    tateDiff W n x k = (0, (x (k-1)).1) := by
  unfold tateDiff
  rw [wc, wc]
  exact zero_add (0, (x (k-1)).1)

def detect : ChainHomology W 0 → ℤ × ℤ :=
  Quot.lift (fun x : ChainCycle W 0 => x.val) (by
    rintro x y ⟨b,h⟩
    rw [wc] at h
    exact cancel pairG _ _ h)

lemma vanish (n : ℤ) (c : TateHomology W n) : c = tateHomZero W n := by
  induction c using Quot.inductionOn with
  | _ x =>
    apply Quot.sound
    refine ⟨fun j => ((x.val (j+1)).2, 0), ?_⟩
    funext j
    have e := congrFun x.property (j+1)
    rw [wd, Int.add_sub_cancel] at e
    have a : (x.val j).1 = 0 := congrArg Prod.snd e
    erw [wc, wd]
    let v : ℤ × ℤ := x.val j
    change (0, (x.val (j-1+1)).2) = v + -0
    rw [Int.sub_add_cancel, neg_zero, add_zero]
    exact Prod.ext a.symm rfl

lemma emEven (k : ℤ) :
    ∃ (f : TateHomology (emMixed A) (2*k) → A.carrier)
      (g : A.carrier → TateHomology (emMixed A) (2*k)),
      (∀ a, f (g a) = a) ∧ (∀ c, g (f c) = c) := by
  let E : ((emMixed A).obj (2*k+2*(-k))).carrier ≃ A.carrier :=
    Equiv.cast (by rw [show 2*k+2*(-k) = 0 by omega]; rfl)
  refine ⟨fun c => E (readEm A _ c (-k)),
    fun a => writeEm A _ (spike _ _ (-k) (E.symm a)), ?_, ?_⟩
  · intro a
    change E (spike (emMixed A) (2*k) (-k) (E.symm a) (-k)) = a
    rw [spike, dif_pos rfl]
    exact E.apply_symm_apply a
  · intro c
    induction c using Quot.inductionOn with
    | _ x =>
      unfold writeEm
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      change spike (emMixed A) (2*k) (-k) (E.symm (E (x.val (-k)))) = x.val
      rw [E.symm_apply_apply]
      funext j
      by_cases h : j = -k
      · subst j
        rw [spike, dif_pos rfl]
      · exact (uniq A _ (by omega)).elim _ _

end OMA.Aux_mo_425985

open OMA.S_mo_425985 OMA.Aux_mo_425985

theorem OMA.solution : type_of% @OMA.S_mo_425985.main := by
  refine ⟨square, ?_, ?_, ?_⟩
  · intro M H
    constructor
    · intro n p x hx
      let z : ChainCycle M (n+2*p) :=
        ⟨x p, (cyc M H n x p).mp (hx.2 p (by omega))⟩
      have hf : InFilt M n p (spike M n p z.val) := by
        intro j hj
        rw [spike, dif_neg (ne_of_lt hj)]
      refine ⟨_, hf, ?_, sc M H n p z, ?_⟩
      · intro j hj
        unfold tateAdd tateNeg
        rcases lt_or_eq_of_le (show j ≤ p by omega) with h|h
        · rw [hf j h, hx.1 j h, AbGrp.add_neg_cancel]
        · subst j
          rw [spike, dif_pos rfl]
          exact AbGrp.add_neg_cancel _ _
      · intro r
        refine ⟨hf, ?_⟩
        rw [sc M H n p z]
        exact fun _ _ => rfl
    · intro n k
      choose g hg using liftClass M H n k
      exact ⟨proj M H n k, g, fun c => (hg c).1,
        fun j c hj => ⟨proj M H n j, (hg c).2 j hj⟩⟩
  · intro A k
    refine ⟨emEven A k, ?_⟩
    intro c
    induction c using Quot.inductionOn with
    | _ x =>
      unfold tateHomZero
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      funext j
      exact (uniq A _ (by omega)).elim _ _
  · refine ⟨W, ?_, ?_, vanish⟩
    · intro h
      have e : (1 : ℤ) = 0 := congrArg Prod.snd (h 0 (1,0))
      contradiction
    · refine ⟨Quot.mk _ ⟨(1,0), rfl⟩, ?_⟩
      intro h
      have e : (1 : ℤ) = 0 := congrArg Prod.fst (congrArg detect h)
      contradiction
