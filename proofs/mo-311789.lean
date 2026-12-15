import OMAStatements.S_mo_311789
import Mathlib

-- Problem: mo-311789
-- Upstream: https://mathoverflow.net/questions/311789
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_311789
namespace OMA.Aux_mo_311789
variable {C : Cat} {I : TransfiniteIndex} {X Z : C.Obj} {u : C.Hom Z X}

def Factors {A : C.Obj} (u : C.Hom Z X) (f : C.Hom A X) :=
  ∃ g : C.Hom A Z, C.comp u g = f

lemma limitLift (m : IsMono C u) {V : TransfiniteSeq C I} {a : I.Idx}
    (L : IsLimitColimit C I V a) (f : C.Hom (V.obj a) X)
    (ih : ∀ b (h : I.lt b a), Factors u (C.comp f (V.trans (I.le_of_lt h)))) :
    Factors u f := by
  unfold Factors at ih
  choose g hg using ih
  have hn : ∀ {b d} (h : I.le b d) (k : I.lt d a),
      C.comp (g d k) (V.trans h) = g b (I.lt_of_le_of_lt h k) := by
    intro b d h k
    apply m
    rw [← C.comp_assoc, hg, hg, C.comp_assoc, V.trans_comp]
  refine ⟨L.desc g hn, L.uniq _ _ ?_⟩
  intro b h
  rw [C.comp_assoc, L.fac g hn b h, hg]

lemma isoLift {A B : C.Obj} {t : C.Hom A B} (i : C.Hom B A)
    (hi : C.comp t i = C.id B) {f : C.Hom B X}
    (h : Factors u (C.comp f t)) : Factors u f := by
  obtain ⟨g, hg⟩ := h
  exact ⟨C.comp g i, by rw [← C.comp_assoc, hg, C.comp_assoc, hi, C.comp_id]⟩

lemma pushLift (m : IsMono C u) {A B D P : C.Obj}
    {s : C.Hom A B} {t : C.Hom A D} {l : C.Hom B P} {r : C.Hom D P}
    (p : PushoutSquare C s t l r) {f : C.Hom P X}
    (hl : Factors u (C.comp f l)) (hr : Factors u (C.comp f r)) : Factors u f := by
  obtain ⟨g, hg⟩ := hl
  obtain ⟨k, hk⟩ := hr
  have e : C.comp g s = C.comp k t := by
    apply m
    rw [← C.comp_assoc, hg, ← C.comp_assoc u, hk, C.comp_assoc, p.comm, C.comp_assoc]
  exact ⟨p.desc g k e, p.uniq _ _ (by rw [C.comp_assoc, p.fac_left, hg])
    (by rw [C.comp_assoc, p.fac_right, hk])⟩

lemma inner (m : IsMono C u) {A B D E F : C.Obj}
    {t : C.Hom A B} {j : C.Hom D A} {k : C.Hom E B} {p : C.Hom F B}
    (P : InnerICellPresentation C t j k p) (r : C.Hom B X)
    (base : Factors u (C.comp r (C.comp t j))) (cell : Factors u (C.comp r p)) :
    Factors u (C.comp r k) := by
  let f := fun a => C.comp r (C.comp (C.comp P.xtEnd (P.xtSeq.trans (P.le_top a))) (P.incl a))
  have nat : ∀ {a b} (h : P.J.le a b), C.comp (f b) (P.vSeq.trans h) = f a := by
    intro a b h
    simp only [f, C.comp_assoc, P.incl_nat, ← C.comp_assoc (P.xtSeq.trans _),
      P.xtSeq.trans_comp]
  have allF : ∀ a, Factors u (f a) := by
    intro a
    induction a using P.J.wf.induction with
    | h a ih =>
      cases hc : P.J.classify a with
      | zero e =>
        subst a
        apply isoLift P.startIsoV_inv P.startIsoV_lr
        simpa only [f, C.comp_assoc, P.start_compat] using base
      | limit =>
        apply limitLift m (P.limitColimit a hc)
        intro b h
        rw [nat]
        exact ih b h
      | succ b h =>
        have prev := ih b h
        rw [← nat (P.J.le_of_lt h)] at prev
        cases P.step a b h hc with
        | skipped i _ hi => exact isoLift i hi prev
        | attached _ _ _ _ _ po d _ hd =>
          apply pushLift m po prev
          obtain ⟨g, hg⟩ := cell
          refine ⟨C.comp g d, ?_⟩
          unfold f
          rw [← C.comp_assoc, hg, C.comp_assoc, ← hd]
          simp only [C.comp_assoc]
  obtain ⟨g, hg⟩ := allF P.top
  refine ⟨C.comp g P.endIsoV_inv, ?_⟩
  rw [← C.comp_assoc, hg]
  simp only [f, P.xtSeq.trans_refl, C.id_comp, C.comp_assoc, P.end_compat]

variable (S : HirschhornSystem C I)
lemma natural {a b} (h : I.le a b) :
    C.comp (C.comp (S.retr b) (S.j b)) (S.V.trans h) =
    C.comp (S.X.trans h) (C.comp (S.retr a) (S.j a)) := by
  rw [C.comp_assoc, S.j_nat, ← C.comp_assoc, S.retr_nat, C.comp_assoc]

lemma outer (cov : CoversUsedCells C I S) (a : I.Idx) :
    Factors (S.u a) (C.comp (S.retr a) (S.j a)) := by
  induction a using I.wf.induction with
  | h a ih =>
    have prev (b) (h : I.lt b a) :
        Factors (S.u a) (C.comp (C.comp (S.retr a) (S.j a)) (S.V.trans (I.le_of_lt h))) := by
      obtain ⟨g, hg⟩ := ih b h
      exact ⟨C.comp (S.Z.trans (I.le_of_lt h)) g, by
        rw [← C.comp_assoc, S.u_nat, C.comp_assoc, hg, natural]⟩
    cases hc : I.classify a with
    | zero e =>
      subst a
      exact ⟨C.comp S.zeroIsoZ _, by rw [← C.comp_assoc, S.zeroIsoZ_compat, C.id_comp]⟩
    | limit => exact limitLift (S.u_mono a) (S.vLimit a hc) _ prev
    | succ b h =>
      have hp := prev b h
      cases he : S.vStep a b h hc with
      | noCells i _ hi => exact isoLift i hi hp
      | hasCells P =>
        apply inner (S.u_mono a) P
        · rwa [C.comp_assoc, S.j_nat] at hp
        · have hz := cov a b h hc (by rw [he]; trivial)
          exact ⟨C.comp (S.zCellMap a b h hc hz) (S.rStep a b h hc).q, by
            rw [← C.comp_assoc, S.zCellMap_compat, (S.rStep a b h hc).retr_cell]⟩

def square {A B : C.Obj} (t : C.Hom A B) :
    PushoutSquare C (C.id A) t t (C.id B) where
  comm := by rw [C.id_comp, C.comp_id]
  desc _ v _ := v
  fac_left u v h := by rw [← h, C.comp_id]
  fac_right _ v _ := C.comp_id v
  uniq _ _ _ h := by rwa [C.comp_id, C.comp_id] at h

def size (a : Fin 3) := min a.val 1
def seq : TransfiniteSeq FinSetCat fin3Index where
  obj := size
  trans := fun {_ _} h => Fin.castLE (min_le_min_right 1 h)
  trans_refl _ := rfl
  trans_comp _ _ := rfl

def emptySeq : TransfiniteSeq FinSetCat fin3Index where
  obj _ := (0 : Nat)
  trans _ := id
  trans_refl _ := rfl
  trans_comp _ _ := rfl

def pres : InnerICellPresentation FinSetCat
    (seq.trans (a := ⟨0, by decide⟩) (b := ⟨1, by decide⟩) (Nat.zero_le 1))
    (FinSetCat.id _) (FinSetCat.id _) (FinSetCat.id _) where
  J := fin3Index
  top := ⟨2, by decide⟩
  le_top := by intro a; exact Nat.le_of_lt_succ a.isLt
  xtSeq := seq
  vSeq := seq
  incl _ := id
  incl_nat _ := rfl
  startIsoV := id
  startIsoV_inv := id
  startIsoV_lr := rfl
  startIsoV_rl := rfl
  endIsoV := id
  endIsoV_inv := id
  endIsoV_lr := rfl
  endIsoV_rl := rfl
  xtEnd := id
  start_compat := rfl
  end_compat := rfl
  step a b h _ := .attached _ _ _ _ _ (square (C := FinSetCat)
    (seq.trans (fin3Index.le_of_lt h))) (seq.trans (a := a) (b := ⟨2, by decide⟩)
      (Nat.le_of_lt_succ a.isLt)) rfl rfl
  limitColimit := by
    intro a h
    change Fin 3 at a
    exfalso
    fin_cases a <;> contradiction

def system : HirschhornSystem FinSetCat fin3Index where
  X := seq
  Xtilde := seq
  V := seq
  Z := emptySeq
  sect _ := id
  retr _ := id
  retr_sect _ := rfl
  retr_nat _ := rfl
  u _ := Fin.elim0
  u_mono := by
    intro a W f g _
    funext x
    exact Fin.elim0 (f x)
  u_nat := by intro a b h; funext x; exact Fin.elim0 x
  j _ := id
  j_nat _ := rfl
  zeroIsoZ := id
  zeroIsoZ_compat := by funext x; exact Fin.elim0 x
  kStep a b h _ := ⟨_, _, _, _, _, square (C := FinSetCat) (seq.trans (fin3Index.le_of_lt h))⟩
  rStep a b _ _ := ⟨seq.obj a, id, id, rfl⟩
  inZ _ _ _ _ := False
  zCellMap _ _ _ _ e := False.elim e
  zCellMap_compat _ _ _ _ e := False.elim e
  vStep := by
    intro a b h hc
    change Fin 3 at a b
    change b.val < a.val at h
    rcases a with ⟨_ | _ | _ | n, ha⟩ <;> rcases b with ⟨_ | _ | _ | n, hb⟩ <;>
      try solve | exfalso; simp only at h; omega
    · exact .hasCells pres
    · exfalso
      simp [fin3Index] at hc
    · exact .noCells id rfl rfl
  vLimit := by
    intro a h
    change Fin 3 at a
    exfalso
    fin_cases a <;> contradiction

end OMA.Aux_mo_311789

open OMA.Aux_mo_311789

theorem OMA.solution : type_of% @OMA.S_mo_311789.main := by
  constructor
  · intro C I S cov
    have H := outer S cov
    unfold Factors at H
    choose f hf using H
    refine ⟨f, hf, ?_, ?_⟩
    · intro a b h
      apply S.u_mono b
      rw [← C.comp_assoc, hf, natural, ← C.comp_assoc (S.u b), S.u_nat,
        C.comp_assoc, hf]
    · intro a g hg
      exact S.u_mono a _ _ (hg.trans (hf a).symm)
  · refine ⟨OMA.Aux_mo_311789.system, ?_, ?_⟩
    · intro h
      exact h ⟨1, by decide⟩ ⟨0, by decide⟩ Nat.zero_lt_one rfl True.intro
    · rintro ⟨f, _⟩
      exact Fin.elim0 (f (0 : Fin 1))
