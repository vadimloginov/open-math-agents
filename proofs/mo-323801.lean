import OMAStatements.S_mo_323801
import Mathlib

-- Problem: mo-323801
-- Upstream: https://mathoverflow.net/questions/323801
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_323801.Pf

section gen
variable {C D : Cat}

theorem rlp_fib (M : ModelCategory C) {X Y : C.Obj} (p : C.Hom X Y)
    (h : ∀ (A B : C.Obj) (i : C.Hom A B), M.cof i → M.weq i → HasLLP C i p) : M.fib p := by
  obtain ⟨Z, i, q, hi, wi, hq, e⟩ := M.factor_acycCof_fib p
  obtain ⟨r, h1, h2⟩ := h _ _ i hi wi (C.id X) q (by rw [C.id_comp, e])
  exact M.fib_retract ⟨i, r, C.id Y, C.id Y, h1, C.id_comp _, by rw [C.comp_id, e],
    by rw [C.comp_id, h2]⟩ hq

theorem rlp_acyc (M : ModelCategory C) {X Y : C.Obj} (p : C.Hom X Y)
    (h : ∀ (A B : C.Obj) (i : C.Hom A B), M.cof i → HasLLP C i p) : M.fib p ∧ M.weq p := by
  obtain ⟨Z, i, q, hi, hq, wq, e⟩ := M.factor_cof_acycFib p
  obtain ⟨r, h1, h2⟩ := h _ _ i hi (C.id X) q (by rw [C.id_comp, e])
  have hr : IsRetract C p q := ⟨i, r, C.id Y, C.id Y, h1, C.id_comp _, by rw [C.comp_id, e],
    by rw [C.comp_id, h2]⟩
  exact ⟨M.fib_retract hr hq, M.weq_retract hr wq⟩

theorem weq_iso (M : ModelCategory C) {X Y : C.Obj} (f : C.Hom X Y) (g : C.Hom Y X)
    (h1 : C.comp f g = C.id X) (h2 : C.comp g f = C.id Y) : M.weq f :=
  M.weq_retract (g := C.id Y) ⟨f, g, C.id Y, C.id Y, h1, C.id_comp _, rfl,
    by rw [C.comp_id, h2]⟩ (M.weq_id Y)

variable {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)

def toLeft {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) : D.Hom (L.obj X) Y :=
  D.comp (L.map g) (adj.counit Y)

theorem right_left {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    adj.toRight (toLeft adj g) = g := by
  unfold Adjunction.toRight toLeft
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc, adj.right_triangle, C.comp_id]

theorem left_right {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    toLeft adj (adj.toRight f) = f := by
  unfold Adjunction.toRight toLeft
  rw [L.map_comp, D.comp_assoc, adj.counit_nat, ← D.comp_assoc, adj.left_triangle, D.id_comp]

theorem right_inj {X : C.Obj} {Y : D.Obj} {f g : D.Hom (L.obj X) Y}
    (h : adj.toRight f = adj.toRight g) : f = g := by
  rw [← left_right adj f, h, left_right]

theorem right_comp {X : C.Obj} {Y Z : D.Obj} (f : D.Hom (L.obj X) Y) (h : D.Hom Y Z) :
    adj.toRight (D.comp f h) = C.comp (adj.toRight f) (R.map h) := by
  unfold Adjunction.toRight
  rw [R.map_comp, C.comp_assoc]

theorem right_precomp {W X : C.Obj} {Y : D.Obj} (a : C.Hom W X) (f : D.Hom (L.obj X) Y) :
    adj.toRight (D.comp (L.map a) f) = C.comp a (adj.toRight f) := by
  unfold Adjunction.toRight
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc]

theorem cancel {X Y Z : C.Obj} {f g : C.Hom X Y} {i : C.Hom Y Z} {i' : C.Hom Z Y}
    (h : C.comp f i = C.comp g i) (hi : C.comp i i' = C.id Y) : f = g := by
  have h' := congrArg (fun z => C.comp z i') h
  simp only [C.comp_assoc, hi, C.comp_id] at h'
  exact h'

theorem back {X Y Z : C.Obj} (g : C.Hom X Z) {i : C.Hom Y Z} {i' : C.Hom Z Y}
    (hi : C.comp i' i = C.id Z) : C.comp (C.comp g i') i = g := by
  rw [C.comp_assoc, hi, C.comp_id]

include adj in
theorem llp_right {A B : C.Obj} {X Y : D.Obj} {i : C.Hom A B} {p : D.Hom X Y}
    (H : HasLLP D (L.map i) p) : HasLLP C i (R.map p) := by
  intro u v e
  obtain ⟨h, h1, h2⟩ := H (toLeft adj u) (toLeft adj v) (by
    apply right_inj adj
    rw [right_comp, right_precomp, right_left, right_left, e])
  refine ⟨adj.toRight h, ?_, ?_⟩
  · rw [← right_precomp, h1, right_left]
  · rw [← right_comp, h2, right_left]

include adj in
theorem llp_left {A B : C.Obj} {X Y : D.Obj} {i : C.Hom A B} {p : D.Hom X Y}
    (H : HasLLP C i (R.map p)) : HasLLP D (L.map i) p := by
  intro u v e
  obtain ⟨h, h1, h2⟩ := H (adj.toRight u) (adj.toRight v) (by
    rw [← right_comp, ← right_precomp, e])
  refine ⟨toLeft adj h, ?_, ?_⟩
  · apply right_inj adj
    rw [right_precomp, right_left, h1]
  · apply right_inj adj
    rw [right_comp, right_left, h2]

theorem R_fib {M : ModelCategory C} {N : ModelCategory D} (q : IsLeftQuillen M N L R adj)
    {X Y : D.Obj} {p : D.Hom X Y} (hp : N.fib p) : M.fib (R.map p) :=
  rlp_fib M _ fun _ _ i hi wi =>
    llp_right adj (N.llp_acycCof_fib (q.2 i hi wi).1 (q.2 i hi wi).2 hp)

theorem R_acyc {M : ModelCategory C} {N : ModelCategory D} (q : IsLeftQuillen M N L R adj)
    {X Y : D.Obj} {p : D.Hom X Y} (hp : N.fib p) (wp : N.weq p) :
    M.fib (R.map p) ∧ M.weq (R.map p) :=
  rlp_acyc M _ fun _ _ i hi => llp_right adj (N.llp_cof_acycFib (q.1 i hi) hp wp)

theorem cofib_lift {M : ModelCategory C} {Q : C.Obj} (hQ : IsCofibrant M Q) {X Y : C.Obj}
    (p : C.Hom X Y) (hp : M.fib p) (wp : M.weq p) (v : C.Hom Q Y) :
    ∃ h : C.Hom Q X, C.comp h p = v := by
  obtain ⟨h, -, h2⟩ := M.llp_cof_acycFib hQ hp wp (M.fromInit X) v
    ((M.fromInit_uniq _ _).trans (M.fromInit_uniq _ _).symm)
  exact ⟨h, h2⟩

theorem cofib_of_lift {M : ModelCategory C} {Q : C.Obj}
    (H : ∀ (X Y : C.Obj) (p : C.Hom X Y), M.fib p → M.weq p → ∀ v : C.Hom Q Y,
      ∃ h : C.Hom Q X, C.comp h p = v) : IsCofibrant M Q := by
  apply M.cof_of_llp
  intro X Y p hp wp u v _
  obtain ⟨h, hh⟩ := H X Y p hp wp v
  exact ⟨h, (M.fromInit_uniq _ _).trans (M.fromInit_uniq _ _).symm, hh⟩

theorem fib_repl (M : ModelCategory C) (X : C.Obj) :
    ∃ (Z : C.Obj) (j : C.Hom X Z), IsFibrant M Z ∧ M.weq j := by
  obtain ⟨Z, j, p, _, wj, fp, _⟩ := M.factor_acycCof_fib (M.toTerm X)
  refine ⟨Z, j, ?_, wj⟩
  unfold IsFibrant
  rw [← M.toTerm_uniq Z p]
  exact fp

theorem reflect {M : ModelCategory C} {N : ModelCategory D}
    (q : IsQuillenEquivalence M N L R adj) {A B : C.Obj} (hA : IsCofibrant M A)
    (hB : IsCofibrant M B) (f : C.Hom A B) (hf : N.weq (L.map f)) : M.weq f := by
  obtain ⟨Z, j, hZ, wj⟩ := fib_repl N (L.obj B)
  have h1 := (q.2 B Z hB hZ j).1 wj
  have h2 := (q.2 A Z hA hZ _).1 (N.weq_comp hf wj)
  rw [right_precomp] at h2
  exact M.weq_of_comp_left h2 h1

theorem iso_of_rep {B B' : D.Obj} (S : D.Obj → Type)
    (act : ∀ {Y Z : D.Obj}, S Y → D.Hom Y Z → S Z)
    (F : ∀ Y, D.Hom B Y → S Y) (F' : ∀ Y, D.Hom B' Y → S Y)
    (nF : ∀ Y Z (h : D.Hom B Y) (k : D.Hom Y Z), F Z (D.comp h k) = act (F Y h) k)
    (nF' : ∀ Y Z (h : D.Hom B' Y) (k : D.Hom Y Z), F' Z (D.comp h k) = act (F' Y h) k)
    (bF : ∀ Y, Function.Bijective (F Y)) (bF' : ∀ Y, Function.Bijective (F' Y)) :
    ∃ (t : D.Hom B' B) (s : D.Hom B B'), D.comp t s = D.id _ ∧ D.comp s t = D.id _ ∧
      ∀ Y h, F' Y (D.comp t h) = F Y h := by
  obtain ⟨t, ht⟩ := (bF' B).2 (F B (D.id B))
  obtain ⟨s, hs⟩ := (bF B').2 (F' B' (D.id B'))
  have key : ∀ Y h, F' Y (D.comp t h) = F Y h := by
    intro Y h
    rw [nF', ht, ← nF, D.id_comp]
  refine ⟨t, s, ?_, ?_, key⟩
  · apply (bF' _).1
    rw [key, hs]
  · apply (bF _).1
    rw [nF, hs, ← nF', D.id_comp, ht]

end gen

theorem sext {X Y : SigmaSet} {f g : SigmaSetHom X Y} (h : ∀ n x, f.app n x = g.app n x) :
    f = g := by
  cases f; cases g
  congr
  funext n x
  exact h n x

theorem ssext {X Y : SSet} {f g : SSetHom X Y} (h : ∀ n x, f.app n x = g.app n x) :
    f = g := by
  cases f; cases g
  congr
  funext n x
  exact h n x

def sumS (P Q : SigmaSet) : SigmaSet where
  obj := fun n => P.obj n ⊕ Q.obj n
  map := fun f => Sum.map (P.map f) (Q.map f)
  map_id := fun x => by cases x <;> simp [P.map_id, Q.map_id]
  map_comp := fun f g x => by cases x <;> simp [P.map_comp, Q.map_comp]

def inlS (P Q : SigmaSet) : sigmaSetCat.Hom P (sumS P Q) :=
  SigmaSetHom.mk (fun _ x => Sum.inl x) (fun _ _ => rfl)

def inrS (P Q : SigmaSet) : sigmaSetCat.Hom Q (sumS P Q) :=
  SigmaSetHom.mk (fun _ x => Sum.inr x) (fun _ _ => rfl)

def descS {P Q X : SigmaSet} (u : SigmaSetHom P X) (v : SigmaSetHom Q X) :
    sigmaSetCat.Hom (sumS P Q) X :=
  SigmaSetHom.mk (fun n x => Sum.elim (u.app n) (v.app n) x) (fun f x => by
    cases x with
    | inl x => exact u.natural f x
    | inr x => exact v.natural f x)

theorem sum_ext {P Q X : SigmaSet} {f g : sigmaSetCat.Hom (sumS P Q) X}
    (h1 : sigmaSetCat.comp (inlS P Q) f = sigmaSetCat.comp (inlS P Q) g)
    (h2 : sigmaSetCat.comp (inrS P Q) f = sigmaSetCat.comp (inrS P Q) g) : f = g := by
  apply sext
  intro n x
  cases x with
  | inl x => exact congrFun (congrFun (congrArg SigmaSetHom.app h1) n) x
  | inr x => exact congrFun (congrFun (congrArg SigmaSetHom.app h2) n) x

theorem cof_inl (M : ModelCategory sigmaSetCat) (P Q : SigmaSet) (hQ : IsCofibrant M Q) :
    M.cof (inlS P Q) := by
  apply M.cof_of_llp
  intro X Y p hp wp u v e
  obtain ⟨h, hh⟩ := cofib_lift hQ p hp wp (sigmaSetCat.comp (inrS P Q) v)
  exact ⟨descS u h, rfl, sum_ext e hh⟩

theorem cof_inr (M : ModelCategory sigmaSetCat) (P Q : SigmaSet) (hP : IsCofibrant M P) :
    M.cof (inrS P Q) := by
  apply M.cof_of_llp
  intro X Y p hp wp u v e
  obtain ⟨h, hh⟩ := cofib_lift hP p hp wp (sigmaSetCat.comp (inlS P Q) v)
  exact ⟨descS h u, rfl, sum_ext hh e⟩

theorem brown {D : Cat} {M : ModelCategory sigmaSetCat} {N : ModelCategory D}
    {L : Functor sigmaSetCat D} {R : Functor D sigmaSetCat} {adj : Adjunction L R}
    (q : IsLeftQuillen M N L R adj) {P Q : SigmaSet} (hP : IsCofibrant M P)
    (hQ : IsCofibrant M Q) (w : sigmaSetCat.Hom P Q) (hw : M.weq w) : N.weq (L.map w) := by
  obtain ⟨Z, c, r, hc, _, wr, e⟩ := M.factor_cof_acycFib (descS w (sigmaSetCat.id Q))
  have e1 : sigmaSetCat.comp (sigmaSetCat.comp (inlS P Q) c) r = w :=
    (sigmaSetCat.comp_assoc _ _ _).trans
      ((congrArg (fun z => sigmaSetCat.comp (inlS P Q) z) e).trans rfl)
  have e2 : sigmaSetCat.comp (sigmaSetCat.comp (inrS P Q) c) r = sigmaSetCat.id Q :=
    (sigmaSetCat.comp_assoc _ _ _).trans
      ((congrArg (fun z => sigmaSetCat.comp (inrS P Q) z) e).trans rfl)
  have c1 := M.cof_comp (cof_inl M P Q hQ) hc
  have c2 := M.cof_comp (cof_inr M P Q hP) hc
  have w1 := M.weq_of_comp_left (Eq.mpr (congrArg (fun z => M.weq z) e1) hw) wr
  have w2 := M.weq_of_comp_left (Eq.mpr (congrArg (fun z => M.weq z) e2) (M.weq_id Q)) wr
  have n1 := (q.2 _ c1 w1).2
  have n2 := (q.2 _ c2 w2).2
  have n3 : N.weq (L.map r) :=
    N.weq_of_comp_right (Eq.mpr (congrArg (fun z => N.weq z)
      ((L.map_comp _ r).symm.trans ((congrArg (fun z => L.map z) e2).trans (L.map_id Q))))
      (N.weq_id _)) n2
  exact Eq.mpr (congrArg (fun z => N.weq z)
    ((congrArg (fun z => L.map z) e1).symm.trans (L.map_comp _ r))) (N.weq_comp n1 n3)

/-! Kan part -/

theorem horn_fill (m k : Nat) (Y : Nat → Nat → Bool)
    (H : ∀ i j, i ≠ k → j ≠ k → i < j → j < m + 3 → ∀ t, t < m + 1 →
      xor (Y j (if t < i then t else t + 1)) (Y j (if 0 < i then 0 else 1)) =
      xor (Y i (if t < j - 1 then t else t + 1)) (Y i (if 0 < j - 1 then 0 else 1)))
    (hk : k < m + 3) :
    ∃ w : Nat → Bool, ∀ i, i < m + 3 → i ≠ k → ∀ t, t < m + 2 →
      xor (w (if t < i then t else t + 1)) (w (if 0 < i then 0 else 1)) =
        xor (Y i t) (Y i 0) := by
  have E0 : ∀ i i', i < i' → i' < m + 3 → i ≠ k → i' ≠ k → ∀ j, j < m + 3 → j ≠ i → j ≠ i' →
      xor (Y i (if j < i then j else j - 1)) (Y i (if k < i then k else k - 1)) =
      xor (Y i' (if j < i' then j else j - 1)) (Y i' (if k < i' then k else k - 1)) := by
    intro i i' hl hi' hik hik' j hj hji hji'
    have aux : ∀ j, j < m + 3 → j ≠ i → j ≠ i' → ∃ t, t < m + 1 ∧
        (if t < i then t else t + 1) = (if j < i' then j else j - 1) ∧
        (if t < i' - 1 then t else t + 1) = (if j < i then j else j - 1) := by
      intro j hj h1 h2
      refine ⟨if j < i then j else if j < i' then j - 1 else j - 2, ?_, ?_, ?_⟩ <;>
        split_ifs <;> omega
    obtain ⟨t, ht, a1, a2⟩ := aux j hj hji hji'
    obtain ⟨s, hs, b1, b2⟩ := aux k hk (Ne.symm hik) (Ne.symm hik')
    have h1 := H i i' hik hik' hl hi' t ht
    have h2 := H i i' hik hik' hl hi' s hs
    rw [a1, a2] at h1
    rw [b1, b2] at h2
    revert h1 h2
    generalize Y i' (if j < i' then j else j - 1) = x1
    generalize Y i (if j < i then j else j - 1) = x2
    generalize Y i' (if k < i' then k else k - 1) = x3
    generalize Y i (if k < i then k else k - 1) = x4
    generalize Y i' (if 0 < i then 0 else 1) = x5
    generalize Y i (if 0 < i' - 1 then 0 else 1) = x6
    revert x1 x2 x3 x4 x5 x6
    decide
  have E : ∀ i i', i < m + 3 → i' < m + 3 → i ≠ k → i' ≠ k → ∀ j, j < m + 3 → j ≠ i → j ≠ i' →
      xor (Y i (if j < i then j else j - 1)) (Y i (if k < i then k else k - 1)) =
      xor (Y i' (if j < i' then j else j - 1)) (Y i' (if k < i' then k else k - 1)) := by
    intro i i' hi hi' h1 h2 j hj h3 h4
    rcases lt_trichotomy i i' with h | h | h
    · exact E0 i i' h hi' h1 h2 j hj h3 h4
    · subst h; rfl
    · exact (E0 i' i h hi h2 h1 j hj h4 h3).symm
  have ch : ∀ j, ∃ i, i < 3 ∧ i ≠ k ∧ i ≠ j := by
    intro j
    by_cases h0 : 0 ≠ k ∧ 0 ≠ j
    · exact ⟨0, by omega, h0⟩
    by_cases h1 : 1 ≠ k ∧ 1 ≠ j
    · exact ⟨1, by omega, h1⟩
    exact ⟨2, by omega, by omega, by omega⟩
  choose c c1 c2 c3 using ch
  refine ⟨fun j => xor (Y (c j) (if j < c j then j else j - 1))
    (Y (c j) (if k < c j then k else k - 1)), ?_⟩
  intro i hi hik t ht
  have F : ∀ t, t < m + 2 →
      xor (Y (c (if t < i then t else t + 1)) (if (if t < i then t else t + 1) <
        c (if t < i then t else t + 1) then (if t < i then t else t + 1) else
          (if t < i then t else t + 1) - 1))
        (Y (c (if t < i then t else t + 1)) (if k < c (if t < i then t else t + 1) then k
          else k - 1)) =
      xor (Y i t) (Y i (if k < i then k else k - 1)) := by
    intro t ht
    have a1 : (if t < i then t else t + 1) < m + 3 := by split_ifs <;> omega
    have a2 : (if t < i then t else t + 1) ≠ i := by split_ifs <;> omega
    have a3 : (if (if t < i then t else t + 1) < i then (if t < i then t else t + 1) else
      (if t < i then t else t + 1) - 1) = t := by split_ifs <;> omega
    have := c1 (if t < i then t else t + 1)
    have h := E (c (if t < i then t else t + 1)) i (by omega) hi (c2 _) hik _ a1
      (Ne.symm (c3 _)) a2
    rw [a3] at h
    exact h
  have f1 := F t ht
  have f2 := F 0 (by omega)
  simp only [Nat.zero_add] at f2
  show xor (xor _ _) (xor _ _) = _
  rw [f1, f2]
  cases Y i t <;> cases Y i 0 <;> cases Y i (if k < i then k else k - 1) <;> rfl

theorem face_val {n : Nat} (i : Fin (n + 2)) (t : Fin (n + 1)) :
    ((deltaFace i).fn t).val = if t.val < i.val then t.val else t.val + 1 := by
  unfold deltaFace
  dsimp only
  split_ifs <;> rfl

theorem kanB : IsKanComplex BZ2 := by
  refine ⟨fun k x => ⟨⟨fun _ => false, rfl⟩, fun i _ => ?_⟩, ?_⟩
  · apply Subtype.ext
    funext j
    have : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (show j.val = 0 by omega)
    rw [this, x.property]
    rfl
  · intro m k h
    let Y : Nat → Nat → Bool := fun i n =>
      if hh : ∃ (h1 : i < m + 3) (_ : (⟨i, h1⟩ : Fin (m + 3)) ≠ k), n < m + 2 then
        (h.face ⟨i, hh.1⟩ hh.2.1).val ⟨n, hh.2.2⟩ else false
    have hY : ∀ (i : Fin (m + 3)) (hi : i ≠ k) (n : Fin (m + 2)),
        (h.face i hi).val n = Y i.val n.val := by
      intro i hi n
      have hh : ∃ (h1 : i.val < m + 3) (_ : (⟨i.val, h1⟩ : Fin (m + 3)) ≠ k), n.val < m + 2 :=
        ⟨i.2, hi, n.2⟩
      show _ = dite _ _ _
      rw [dif_pos hh]
    obtain ⟨w, hw⟩ := horn_fill m k.val Y (by
      intro i j hi hj hij hjm t ht
      have hi' : (⟨i, by omega⟩ : Fin (m + 3)) ≠ k := fun e => hi (congrArg Fin.val e)
      have hj' : (⟨j, hjm⟩ : Fin (m + 3)) ≠ k := fun e => hj (congrArg Fin.val e)
      have hc := congrFun (congrArg Subtype.val (h.compat ⟨i, by omega⟩ ⟨j, hjm⟩ hi' hj' hij))
        ⟨t, ht⟩
      change xor ((h.face _ hj').val _) ((h.face _ hj').val _) =
        xor ((h.face _ hi').val _) ((h.face _ hi').val _) at hc
      simp only [hY, face_val] at hc
      exact hc) k.2
    refine ⟨⟨fun j => xor (w j.val) (w 0), Bool.xor_self _⟩, fun i hi => ?_⟩
    apply Subtype.ext
    funext t
    change xor (xor (w ((deltaFace i).fn t).val) (w 0))
      (xor (w ((deltaFace i).fn ⟨0, _⟩).val) (w 0)) = _
    have h1 := hw i.val i.2 (fun e => hi (Fin.ext e)) t.val t.2
    have h2 : false = Y i.val 0 := (h.face i hi).property.symm.trans (hY i hi ⟨0, by omega⟩)
    rw [← h2, ← hY i hi t] at h1
    simp only [face_val, Nat.zero_add]
    revert h1
    generalize w (if t.val < i.val then t.val else t.val + 1) = a
    generalize w (if 0 < i.val then 0 else 1) = b
    generalize w 0 = c
    generalize (h.face i hi).val t = d
    revert a b c d
    decide

def inv1 : KanPi1 BZ2 BZ2.basepoint → Bool :=
  Quot.lift (fun e => e.val.val ⟨1, by omega⟩) (by
    rintro e1 e2 ⟨s, h2, h1, h0⟩
    have a2 := congrFun (congrArg Subtype.val h2) ⟨1, by omega⟩
    have a1 := congrFun (congrArg Subtype.val h1) ⟨1, by omega⟩
    have a0 := congrFun (congrArg Subtype.val h0) ⟨1, by omega⟩
    change xor (s.val ⟨1, by omega⟩) (s.val ⟨0, by omega⟩) = _ at a2
    change xor (s.val ⟨2, by omega⟩) (s.val ⟨0, by omega⟩) = _ at a1
    change xor (s.val ⟨2, by omega⟩) (s.val ⟨1, by omega⟩) = false at a0
    refine a2.symm.trans (Eq.trans ?_ a1)
    revert a0
    generalize s.val ⟨1, _⟩ = a
    generalize s.val ⟨2, _⟩ = b
    generalize s.val ⟨0, _⟩ = c
    revert a b c
    decide)

def lp (b : Bool) : KanLoop BZ2 BZ2.basepoint :=
  ⟨⟨fun i => if i.val = 0 then false else b, rfl⟩, by
    constructor <;>
    · apply Subtype.ext
      funext j
      have : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (show j.val = 0 by omega)
      rw [this]
      cases b <;> rfl⟩

theorem piB : ∃ a b : KanPi1 BZ2 BZ2.basepoint, a ≠ b :=
  ⟨Quot.mk _ (lp true), Quot.mk _ (lp false), fun e => by
    have h : true = false := congrArg inv1 e
    exact absurd h (by decide)⟩

def b2f (b : Bool) : Fin 2 := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
def f2b (b : Fin 2) : Bool := if b.val = 0 then false else true

def toS : sSetCat.Hom BZ2 (vStar Sigma1ModSwap) :=
  SSetHom.mk (fun _ g => Quot.mk _ (fun i => b2f (g.val i))) (by
    intro m n f g
    change Quot.mk _ (fun i => b2f (xor (g.val (f.fn i))
        (g.val (f.fn ⟨0, Nat.zero_lt_succ m⟩)))) =
      Quot.mk _ (fun i => b2f (g.val (f.fn i)))
    cases h : g.val (f.fn ⟨0, Nat.zero_lt_succ m⟩) with
    | false => simp only [Bool.xor_false]
    | true =>
      symm
      apply Quot.sound
      funext i
      show b2f (xor (g.val (f.fn i)) true) = swapFin2 (b2f (g.val (f.fn i)))
      cases g.val (f.fn i) <;> rfl)

def ofS : sSetCat.Hom (vStar Sigma1ModSwap) BZ2 :=
  SSetHom.mk (fun n => Quot.lift
    (fun h : SigmaHom n 1 => (⟨fun i => xor (f2b (h i)) (f2b (h ⟨0, Nat.zero_lt_succ n⟩)),
      Bool.xor_self _⟩ : BZ2.obj n)) (by
      intro a b h
      apply Subtype.ext
      funext i
      have h' : b = fun i => swapFin2 (a i) := h
      subst h'
      dsimp only
      generalize a i = x
      generalize a ⟨0, _⟩ = y
      revert x y
      decide)) (by
    intro m n f x
    induction x using Quot.ind with
    | _ h =>
      apply Subtype.ext
      funext i
      change xor (f2b (h (f.fn i))) (f2b (h (f.fn ⟨0, Nat.zero_lt_succ m⟩))) =
        xor (xor (f2b (h (f.fn i))) (f2b (h ⟨0, Nat.zero_lt_succ n⟩)))
          (xor (f2b (h (f.fn ⟨0, Nat.zero_lt_succ m⟩))) (f2b (h ⟨0, Nat.zero_lt_succ n⟩)))
      generalize f2b (h (f.fn i)) = a
      generalize f2b (h (f.fn ⟨0, _⟩)) = b
      generalize f2b (h ⟨0, _⟩) = c
      revert a b c
      decide)

theorem to_of : sSetCat.comp toS ofS = sSetCat.id BZ2 := by
  apply ssext
  intro n g
  apply Subtype.ext
  funext i
  change xor (f2b (b2f (g.val i))) (f2b (b2f (g.val ⟨0, Nat.zero_lt_succ n⟩))) = g.val i
  rw [g.property]
  cases g.val i <;> rfl

theorem of_to : sSetCat.comp ofS toS = sSetCat.id (vStar Sigma1ModSwap) := by
  apply ssext
  intro n x
  induction x using Quot.ind with
  | _ h =>
    have key : ∀ y : Fin 2,
        (Quot.mk SwapRel (fun i => b2f (xor (f2b (h i)) (f2b y))) : Quot (@SwapRel n)) =
          Quot.mk _ h := by
      intro y
      have hy : y = 0 ∨ y = 1 := by revert y; decide
      rcases hy with rfl | rfl
      · congr 1
        funext i
        generalize h i = x
        revert x
        decide
      · symm
        apply Quot.sound
        funext i
        generalize h i = x
        revert x
        decide
    exact key (h ⟨0, Nat.zero_lt_succ n⟩)

theorem kan0 : IsKanComplex (vStar Sigma0) :=
  ⟨fun _ _ => ⟨(), fun _ _ => rfl⟩, fun _ _ _ => ⟨(), fun _ _ => rfl⟩⟩

theorem not_weq_term (kq : KanQuillenStructure) :
    ¬ kq.model.weq (vStarMap (sigmaToTerm Sigma1ModSwap)) := by
  intro h
  have h2 := kq.model.weq_comp (weq_iso kq.model toS ofS to_of of_to) h
  obtain ⟨a, b, hab⟩ := piB
  apply hab
  apply kq.weq_kan_pi1_inj _ kanB kan0 h2 BZ2.basepoint
  have key : ∀ x y : KanPi1 (vStar Sigma0) (), x = y := by
    intro x y
    induction x using Quot.ind with
    | _ x =>
      induction y using Quot.ind with
      | _ y =>
        have hxy : x = y := Subtype.ext rfl
        rw [hxy]
  exact key _ _

/-! Assembly -/

section asm
variable {kq : KanQuillenStructure} (can : CanonicalSigmaStructure kq)

theorem eps_weq (X : SigmaSet) : can.model.weq (vCounit X) := by
  obtain ⟨Z, j, hZ, wj⟩ := fib_repl can.model X
  have h := (can.v_quillen_equiv.2 (vStar X) Z (kq.all_cofibrant _) hZ
    (sigmaSetCat.comp (vCounit X) j)).2 (by
      have e : vAdjunction.toRight (X := vStar X) (Y := Z) (sigmaSetCat.comp (vCounit X) j) =
          vStarFunctor.map j := by
        refine (right_comp vAdjunction (X := vStar X) (Y := X) (vCounit X) j).trans ?_
        exact (congrArg (fun z => sSetCat.comp z (vStarFunctor.map j))
          (vAdjunction.right_triangle X)).trans (sSetCat.id_comp _)
      rw [e]
      exact (can.weq_iff j).1 wj)
  exact can.model.weq_of_comp_left h wj

theorem cof_shriek (A : SSet) : IsCofibrant can.model (vShriek A) := by
  apply cofib_of_lift
  intro X Y p hp wp v
  obtain ⟨h, hh⟩ := cofib_lift (kq.all_cofibrant A) (vStarFunctor.map p)
    ((can.fib_iff p).1 hp) ((can.weq_iff p).1 wp) (vAdjunction.toRight (X := A) (Y := Y) v)
  refine ⟨toLeft vAdjunction (X := A) (Y := X) h, ?_⟩
  apply right_inj vAdjunction (X := A) (Y := Y)
  rw [← hh]
  refine (right_comp vAdjunction (X := A) _ p).trans ?_
  exact congrArg (fun z => sSetCat.comp z (vStarFunctor.map p))
    (right_left vAdjunction (X := A) (Y := X) h)

theorem cof_zero : IsCofibrant can.model Sigma0 := by
  apply cofib_of_lift
  intro X Y p hp wp v
  obtain ⟨h, hh⟩ := cofib_lift (kq.all_cofibrant (vStar Sigma0)) (vStarFunctor.map p)
    ((can.fib_iff p).1 hp) ((can.weq_iff p).1 wp) (vStarFunctor.map v)
  have h0 : p.app 0 (h.app 0 ()) = v.app 0 () :=
    congrFun (congrFun (congrArg SSetHom.app hh) 0) ()
  refine ⟨SigmaSetHom.mk (fun n _ => X.map (fun _ => 0 : SigmaHom n 0) (h.app 0 ())) ?_, ?_⟩
  · intro m n f x
    exact X.map_comp f (fun _ => 0 : SigmaHom n 0) (h.app 0 ())
  · apply sext
    intro n x
    change p.app n (X.map (fun _ => 0 : SigmaHom n 0) (h.app 0 ())) = v.app n x
    exact (SigmaSetHom.natural p (fun _ => 0 : SigmaHom n 0) (h.app 0 ())).trans
      ((congrArg (SigmaSet.map Y (fun _ => 0 : SigmaHom n 0)) h0).trans
        (SigmaSetHom.natural v (fun _ => 0 : SigmaHom n 0) ()).symm)

variable (S : NaturalRealizationSetup kq)

theorem sing_retract {X Y : S.topCat.Obj} (p : S.topCat.Hom X Y) :
    IsRetract sSetCat (vStarFunctor.map (S.symSing.map p)) (S.classicalSing.map p) := by
  refine ⟨S.singCompat.hom X, S.singCompat.inv X, S.singCompat.hom Y, S.singCompat.inv Y,
    S.singCompat.hom_inv X, S.singCompat.hom_inv Y, S.singCompat.natural p, ?_⟩
  have n := S.singCompat.natural p
  have a := S.singCompat.inv_hom X
  have b := S.singCompat.hom_inv Y
  calc sSetCat.comp (S.classicalSing.map p) (S.singCompat.inv Y)
      = sSetCat.comp (sSetCat.comp (sSetCat.comp (S.singCompat.inv X) (S.singCompat.hom X))
          (S.classicalSing.map p)) (S.singCompat.inv Y) := by rw [a, sSetCat.id_comp]
    _ = sSetCat.comp (S.singCompat.inv X) (sSetCat.comp (sSetCat.comp (S.singCompat.hom X)
          (S.classicalSing.map p)) (S.singCompat.inv Y)) := by simp only [sSetCat.comp_assoc]
    _ = sSetCat.comp (S.singCompat.inv X) (sSetCat.comp
          ((compFunctor S.symSing vStarFunctor).map p)
          (sSetCat.comp (S.singCompat.hom Y) (S.singCompat.inv Y))) := by
          rw [← n, sSetCat.comp_assoc]
    _ = _ := by rw [b, sSetCat.comp_id]; rfl

theorem natLQ : IsLeftQuillen can.model S.serre S.natReal S.symSing S.natAdj := by
  constructor
  · intro X Y f hf
    apply S.serre.cof_of_llp
    intro U V p hp wp
    apply llp_left S.natAdj
    have h := R_acyc S.classicalAdj S.classicalQE.1 hp wp
    exact can.model.llp_cof_acycFib hf
      ((can.fib_iff _).2 (kq.model.fib_retract (sing_retract S p) h.1))
      ((can.weq_iff _).2 (kq.model.weq_retract (sing_retract S p) h.2))
  · intro X Y f hf wf
    apply S.serre.acycCof_of_llp
    intro U V p hp
    apply llp_left S.natAdj
    have h := R_fib S.classicalAdj S.classicalQE.1 hp
    exact can.model.llp_acycCof_fib hf wf
      ((can.fib_iff _).2 (kq.model.fib_retract (sing_retract S p) h))

def Phi (A : SSet) (Y : S.topCat.Obj) (h : S.topCat.Hom (S.natReal.obj (vShriek A)) Y) :
    sSetCat.Hom A (S.classicalSing.obj Y) :=
  sSetCat.comp (vAdjunction.toRight (X := A) (Y := S.symSing.obj Y) (S.natAdj.toRight h))
    (S.singCompat.hom Y)

theorem Phi_nat (A : SSet) (Y Z : S.topCat.Obj)
    (h : S.topCat.Hom (S.natReal.obj (vShriek A)) Y) (k : S.topCat.Hom Y Z) :
    Phi S A Z (S.topCat.comp h k) = sSetCat.comp (Phi S A Y h) (S.classicalSing.map k) := by
  unfold Phi
  refine (congrArg (fun z => sSetCat.comp (vAdjunction.toRight (X := A)
    (Y := S.symSing.obj Z) z) (S.singCompat.hom Z)) (right_comp S.natAdj h k)).trans ?_
  have e :=right_comp vAdjunction (X := A) (S.natAdj.toRight h) (S.symSing.map k)
  refine (congrArg (fun z => sSetCat.comp z (S.singCompat.hom Z)) e).trans ?_
  refine (sSetCat.comp_assoc _ _ _).trans (Eq.trans ?_ (sSetCat.comp_assoc _ _ _).symm)
  exact congrArg _ (S.singCompat.natural k)

theorem Phi_bij (A : SSet) (Y : S.topCat.Obj) : Function.Bijective (Phi S A Y) := by
  constructor
  · intro a b h
    apply right_inj S.natAdj
    apply right_inj vAdjunction (X := A) (Y := S.symSing.obj Y)
    exact cancel (C := sSetCat) h (S.singCompat.hom_inv Y)
  · intro g
    refine ⟨toLeft S.natAdj (toLeft vAdjunction (X := A) (Y := S.symSing.obj Y)
      (sSetCat.comp g (S.singCompat.inv Y))), ?_⟩
    unfold Phi
    refine (congrArg (fun z => sSetCat.comp (vAdjunction.toRight (X := A)
      (Y := S.symSing.obj Y) z) (S.singCompat.hom Y)) (right_left S.natAdj _)).trans ?_
    refine (congrArg (fun z => sSetCat.comp z (S.singCompat.hom Y))
      (right_left vAdjunction (X := A) (Y := S.symSing.obj Y) _)).trans ?_
    exact back (C := sSetCat) g (S.singCompat.inv_hom Y)

theorem natQE : IsQuillenEquivalence can.model S.serre S.natReal S.symSing S.natAdj := by
  refine ⟨natLQ can S, ?_⟩
  intro X Y hX hY f
  have we := brown (natLQ can S) (cof_shriek can (vStar X)) hX (vCounit X) (eps_weq can X)
  obtain ⟨t, s, ts, st, key⟩ := iso_of_rep (D := S.topCat)
    (B := S.natReal.obj (vShriek (vStar X))) (B' := S.classicalReal.obj (vStar X))
    (fun Y => sSetCat.Hom (vStar X) (S.classicalSing.obj Y))
    (fun a k => sSetCat.comp a (S.classicalSing.map k))
    (fun Y h => Phi S (vStar X) Y h) (fun Y h => S.classicalAdj.toRight h)
    (fun Y Z h k => Phi_nat S (vStar X) Y Z h k)
    (fun Y Z h k => right_comp S.classicalAdj h k)
    (fun Y => Phi_bij S (vStar X) Y)
    (fun Y => ⟨fun a b h => right_inj S.classicalAdj h,
      fun g => ⟨toLeft S.classicalAdj g, right_left S.classicalAdj g⟩⟩)
  have wt := weq_iso S.serre t s ts st
  have e0 : vAdjunction.toRight (X := vStar X) (Y := S.symSing.obj Y)
      (S.natAdj.toRight (S.topCat.comp (S.natReal.map (vCounit X)) f)) =
      vStarFunctor.map (S.natAdj.toRight f) := by
    have e1 := right_precomp S.natAdj (vCounit X) f
    refine (congrArg (fun z => vAdjunction.toRight (X := vStar X) (Y := S.symSing.obj Y) z)
      e1).trans ?_
    refine (right_comp vAdjunction (X := vStar X) (Y := X) (vCounit X)
      (S.natAdj.toRight f)).trans ?_
    exact (congrArg (fun z => sSetCat.comp z (vStarFunctor.map (S.natAdj.toRight f)))
      (vAdjunction.right_triangle X)).trans (sSetCat.id_comp _)
  have e : S.classicalAdj.toRight (S.topCat.comp t (S.topCat.comp (S.natReal.map (vCounit X)) f))
      = sSetCat.comp (vStarFunctor.map (S.natAdj.toRight f)) (S.singCompat.hom Y) :=
    (key Y _).trans (congrArg (fun z => sSetCat.comp z (S.singCompat.hom Y)) e0)
  have q := S.classicalQE.2 (vStar X) Y (kq.all_cofibrant _) hY
    (S.topCat.comp t (S.topCat.comp (S.natReal.map (vCounit X)) f))
  rw [e] at q
  have wh : kq.model.weq (S.singCompat.hom Y) :=
    weq_iso kq.model _ _ (S.singCompat.hom_inv Y) (S.singCompat.inv_hom Y)
  constructor
  · intro hf
    exact (can.weq_iff _).2 (kq.model.weq_of_comp_left
      (q.1 (S.serre.weq_comp wt (S.serre.weq_comp we hf))) wh)
  · intro hg
    exact S.serre.weq_of_comp_right (S.serre.weq_of_comp_right
      (q.2 (kq.model.weq_comp ((can.weq_iff _).1 hg) wh)) wt) we

include can in
theorem not_eps : ¬ S.serre.weq (S.natReal.map (vCounit Sigma1ModSwap)) := by
  intro h
  have h1 : S.serre.weq (S.natReal.map (sigmaSetCat.comp (vCounit Sigma1ModSwap)
      (sigmaToTerm Sigma1ModSwap))) :=
    Eq.mpr (congrArg (fun z => S.serre.weq z) (S.natReal.map_comp _ _))
      (S.serre.weq_comp h S.quotSimplexContractible)
  have h2 := reflect S.natAdj (natQE can S) (cof_shriek can _) (cof_zero can) _ h1
  have h3 := can.model.weq_of_comp_right h2 (eps_weq can _)
  exact not_weq_term kq ((can.weq_iff _).1 h3)

def emptyS : SigmaSet where
  obj := fun _ => Empty
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

theorem cis_cof (cis : CisinskiSigmaStructure kq) (X : SigmaSet) :
    IsCofibrant cis.model X := by
  refine (cis.cof_iff _).2 ?_
  intro n x
  exact ((cis.model.fromInit emptyS).app n x).elim

include can in
theorem not_cis (cis : CisinskiSigmaStructure kq) :
    ¬ IsLeftQuillen cis.model S.serre S.natReal S.symSing S.natAdj := by
  intro q
  exact not_eps can S (brown q (cis_cof cis _) (cis_cof cis _) _
    ((cis.weq_iff _).2 ((can.weq_iff _).1 (eps_weq can Sigma1ModSwap))))

end asm

end OMA.S_mo_323801.Pf

theorem OMA.solution : type_of% @OMA.S_mo_323801.main := by
  refine ⟨⟨OMA.S_mo_323801.Pf.kanB, OMA.S_mo_323801.Pf.piB⟩, fun kq can cis S => ?_⟩
  exact ⟨OMA.S_mo_323801.Pf.natQE can S,
    ⟨OMA.S_mo_323801.Pf.eps_weq can _, OMA.S_mo_323801.Pf.not_eps can S⟩,
    fun h => OMA.S_mo_323801.Pf.not_eps can S (h _ _ _ (OMA.S_mo_323801.Pf.eps_weq can _)),
    OMA.S_mo_323801.Pf.not_cis can S cis,
    fun h => OMA.S_mo_323801.Pf.not_cis can S cis h.1⟩
