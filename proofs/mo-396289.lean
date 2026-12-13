import OMAStatements.S_mo_396289
import Mathlib

-- Problem: mo-396289
-- Upstream: https://mathoverflow.net/questions/396289
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_396289
open OMA.S_mo_396289
variable {L : Type} (Q : IntQuadForm L)

lemma az (x : L) : Q.add x Q.zero = x := by rw [Q.add_comm, Q.zero_add]
lemma sz (k : Int) : Q.smul k Q.zero = Q.zero := by
  simpa only [mul_zero, Q.zero_smul] using (Q.mul_smul k 0 Q.zero).symm
lemma qz : Q.q Q.zero = 0 := by
  simpa only [Q.zero_smul, zero_mul] using Q.q_smul 0 Q.zero
lemma mz (s : OrthIso Q) : s.toFun Q.zero = Q.zero := by
  simpa only [Q.zero_smul] using s.map_smul 0 Q.zero
lemma ba (x y z : L) : bilin Q (Q.add x y) z = bilin Q x z + bilin Q y z :=
  Q.bilin_add_left x y z
lemma bs (k : Int) (x y : L) : bilin Q (Q.smul k x) y = k * bilin Q x y :=
  Q.bilin_smul_left k x y
lemma bc (x y : L) : bilin Q x y = bilin Q y x := by
  unfold bilin
  rw [Q.add_comm]
  ring
lemma qa (x y : L) : Q.q (Q.add x y) = Q.q x + Q.q y + bilin Q x y := by
  unfold bilin
  ring
lemma bm (s : OrthIso Q) (x y : L) : bilin Q (s.toFun x) (s.toFun y) = bilin Q x y := by
  simp only [bilin, ← s.map_add, s.map_q]

lemma ez (p : L × Int × Int) : eichlerEFun Q Q.zero p = p := by
  simp [eichlerEFun, sz, az, bilin, qz]
lemma ec (x y : L) (p : L × Int × Int) :
    eichlerEFun Q x (eichlerEFun Q y p) = eichlerEFun Q (Q.add x y) p := by
  simp only [eichlerEFun, Q.add_assoc, Q.smul_add, ba, bs, qa]
  rw [Q.add_comm (Q.smul _ y), bc Q p.1 (Q.add x y), ba, bc Q x p.1,
    bc Q y p.1, bc Q y x]
  congr 2; ring

def E (x : L) : OrthIso (addHyp Q) where
  toFun := eichlerEFun Q x
  invFun := eichlerEFun Q (Q.neg x)
  left_inv p := by rw [ec, Q.neg_add_cancel, ez]
  right_inv p := by rw [ec, Q.add_comm, Q.neg_add_cancel, ez]
  map_add p r := by
    simp only [addHyp, eichlerEFun, Q.add_smul, ba, Q.add_assoc]
    rw [← Q.add_assoc r.1, Q.add_comm r.1, Q.add_assoc]
    congr 2; ring
  map_smul k p := by
    simp only [addHyp, eichlerEFun, Q.smul_add, Q.mul_smul, bs]
    congr 2; ring
  map_q p := by
    simp only [addHyp, eichlerEFun, qa, Q.q_smul]
    rw [bc, bs, bc Q x]
    ring

def F : L × Int × Int := (Q.zero, 0, 1)
lemma be (p : L × Int × Int) : bilin (addHyp Q) p (hypE Q) = p.2.2 := by
  simp [bilin, addHyp, hypE, az, qz]
  ring
lemma bf (p : L × Int × Int) : bilin (addHyp Q) p (F Q) = p.2.1 := by
  simp [bilin, addHyp, F, az, qz]
  ring

variable {Q}
lemma basis (s : OrthIso (addHyp Q)) (v : L) (a b : Int) :
    s.toFun (v,a,b) = (addHyp Q).add (s.toFun (v,0,0))
      ((addHyp Q).add ((addHyp Q).smul a (s.toFun (hypE Q)))
        ((addHyp Q).smul b (s.toFun (F Q)))) := by
  rw [← s.map_smul, ← s.map_smul, ← s.map_add, ← s.map_add]
  simp [addHyp, hypE, F, sz, az]

lemma coords (s : OrthIso (addHyp Q)) (h : s.toFun (hypE Q) = hypE Q)
    (k : s.toFun (F Q) = F Q) (p : L × Int × Int) :
    (s.toFun p).2 = p.2 := by
  have u := bm _ s p (hypE Q)
  have w := bm _ s p (F Q)
  rw [h, be, be] at u
  rw [k, bf, bf] at w
  exact Prod.ext w u

lemma restrictIso (s : OrthIso (addHyp Q)) (h : s.toFun (hypE Q) = hypE Q)
    (k : s.toFun (F Q) = F Q) : ∃ t : OrthIso Q, OrthEq s (embedOrth Q t) := by
  have hs (v : L) : s.toFun (v,0,0) = ((s.toFun (v,0,0)).1,0,0) :=
    Prod.ext rfl (coords s h k (v,0,0))
  have hi (v : L) : s.invFun (v,0,0) = ((s.invFun (v,0,0)).1,0,0) := by
    have d := coords s h k (s.invFun (v,0,0))
    rw [s.right_inv] at d
    exact Prod.ext rfl d.symm
  refine ⟨{
    toFun := fun v => (s.toFun (v,0,0)).1
    invFun := fun v => (s.invFun (v,0,0)).1
    left_inv := fun v => by rw [← hs, s.left_inv]
    right_inv := fun v => by rw [← hi, s.right_inv]
    map_add := fun x y => by
      simpa [addHyp] using congrArg Prod.fst (s.map_add (x,0,0) (y,0,0))
    map_smul := fun a x => by
      simpa [addHyp] using congrArg Prod.fst (s.map_smul a (x,0,0))
    map_q := fun x => by
      have d := s.map_q (x,0,0)
      rw [hs] at d
      simpa [addHyp] using d
    }, ?_⟩
  rintro ⟨v,a,b⟩
  rw [basis, h, k, hs]
  simp [embedOrth, addHyp, hypE, F, sz, az]

lemma stab (s : OrthIso (addHyp Q)) (h : s.toFun (hypE Q) = hypE Q) :
    ∃ x t, OrthEq s (orthComp (E Q x) (embedOrth Q t)) := by
  let x := (s.toFun (F Q)).1
  have b := bm _ s (F Q) (hypE Q)
  rw [h, be, be] at b
  change (s.toFun (F Q)).2.2 = 1 at b
  have a := s.map_q (F Q)
  change Q.q x + (s.toFun (F Q)).2.1 * (s.toFun (F Q)).2.2 = Q.q Q.zero + 0 * 1 at a
  rw [b, mul_one, qz] at a
  have d : s.toFun (F Q) = (E Q x).toFun (F Q) := by
    simp [E, eichlerEFun, F, Q.one_smul, Q.zero_add, bilin, qz] at *
    refine Prod.ext rfl (Prod.ext ?_ b)
    change (s.toFun (Q.zero,0,1)).2.1 = -Q.q x
    omega
  have e : (E Q x).toFun (hypE Q) = hypE Q := by
    simp [E, eichlerEFun, hypE, Q.zero_smul, Q.zero_add, bilin, qz]
  have fix (p) (hp : s.toFun p = (E Q x).toFun p) :
      (orthComp (orthInv (E Q x)) s).toFun p = p := by
    change (E Q x).invFun (s.toFun p) = p
    rw [hp, OrthIso.left_inv]
  obtain ⟨t, ht⟩ := restrictIso _ (fix _ (h.trans e.symm)) (fix _ d)
  refine ⟨x,t,fun p => ?_⟩
  change s.toFun p = (E Q x).toFun ((embedOrth Q t).toFun p)
  rw [← ht]
  exact ((E Q x).right_inv _).symm

lemma genE (x : L) : WallGen Q (E Q x) := .of_eichlerE x _ (fun _ => rfl)

lemma genInv {s : OrthIso (addHyp Q)} (h : WallGen Q s) : WallGen Q (orthInv s) := by
  induction h with
  | of_embed t => exact .of_eq (.of_embed (orthInv t)) (fun _ => rfl)
  | of_swap => exact .of_eq .of_swap (fun _ => rfl)
  | of_neg => exact .of_eq .of_neg (fun _ => rfl)
  | of_comp _ _ i j => exact .of_eq (.of_comp j i) (fun _ => rfl)
  | of_eichlerE x s hs =>
    apply WallGen.of_eq (genE (Q.neg x))
    intro p
    change (E Q x).invFun p = s.invFun p
    exact (congrArg (E Q x).invFun ((hs (s.invFun p)).symm.trans (s.right_inv p))).symm.trans ((E Q x).left_inv _)
  | @of_eq f g _ he i =>
    apply WallGen.of_eq i
    intro p
    change f.invFun p = g.invFun p
    exact (congrArg f.invFun ((he (g.invFun p)).trans (g.right_inv p))).symm.trans
      (f.left_inv _)

lemma generated {s : OrthIso (addHyp Q)} {x : L} {t : OrthIso Q}
    (h : OrthEq s (orthComp (E Q x) (embedOrth Q t))) : WallGen Q s :=
  .of_eq (.of_comp (genE x) (.of_embed t)) (fun p => (h p).symm)

lemma uniq {s : OrthIso (addHyp Q)} {x y : L} {t u : OrthIso Q}
    (h : OrthEq s (orthComp (E Q x) (embedOrth Q t)))
    (k : OrthEq s (orthComp (E Q y) (embedOrth Q u))) : x = y ∧ OrthEq t u := by
  have d (p) := congrArg Prod.fst ((h p).symm.trans (k p))
  constructor
  · simpa [orthComp, E, embedOrth, eichlerEFun, F, mz, Q.one_smul, Q.zero_add] using d (F Q)
  · intro v
    simpa [orthComp, E, embedOrth, eichlerEFun, Q.zero_smul, az] using d (v,0,0)

abbrev Z := zeroQuadForm
lemma planeEq (s t : OrthIso (addHyp Z)) (h : s.toFun (hypE Z) = t.toFun (hypE Z)) :
    OrthEq s t := by
  have d : (orthComp (orthInv t) s).toFun (hypE Z) = hypE Z := by
    change t.invFun (s.toFun _) = _
    rw [h, t.left_inv]
  obtain ⟨x,u,k⟩ := stab _ d
  intro p
  have w : t.invFun (s.toFun p) = p := by
    refine (k p).trans ?_
    change eichlerEFun Z x ((embedOrth Z u).toFun p) = p
    rw [Subsingleton.elim x Z.zero, ez]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  exact (t.right_inv _).symm.trans (congrArg t.toFun w)

lemma plane (s : OrthIso (addHyp Z)) :
    OrthEq s (orthId (addHyp Z)) ∨ OrthEq s (hypNeg Z) ∨ OrthEq s (hypSwap Z) ∨
    OrthEq s (orthComp (hypNeg Z) (hypSwap Z)) := by
  have a := s.map_q (hypE Z)
  have b := bm _ s (hypE Z) (F Z)
  obtain ⟨v,x,y,hp⟩ : ∃ v x y, s.toFun (hypE Z) = (v,x,y) :=
    ⟨_,_,_,rfl⟩
  rw [hp] at a b
  simp [bilin, addHyp, Z, zeroQuadForm, hypE, F] at a b
  rcases a with hx | hy
  · subst x
    simp only [zero_add, zero_mul] at b
    have d : y * (s.toFun (F Z)).2.1 = 1 := by
      unfold F Z
      linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one d with rfl | rfl
    · exact .inr (.inr (.inl (planeEq _ _ hp)))
    · exact .inr (.inr (.inr (planeEq _ _ hp)))
  · subst y
    have d : x * (s.toFun (F Z)).2.2 = 1 := by
      unfold F Z
      linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one d with rfl | rfl
    · exact .inl (planeEq _ _ hp)
    · exact .inr (.inl (planeEq _ _ hp))

lemma conj (t : OrthIso Q) (x : L) :
    OrthEq (orthComp (embedOrth Q t) (orthComp (E Q x) (orthInv (embedOrth Q t))))
      (E Q (t.toFun x)) := by
  intro p
  have d := bm Q t (t.invFun p.1) x
  rw [t.right_inv] at d
  simp only [orthComp, embedOrth, orthInv, E, eichlerEFun, t.map_add,
    t.map_smul, t.right_inv, t.map_q, d]

end OMA.Aux_mo_396289

open OMA.S_mo_396289 OMA.Aux_mo_396289

theorem OMA.solution : type_of% @OMA.S_mo_396289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L Q
    constructor
    · refine ⟨E Q, fun x => orthComp (hypSwap Q) (orthComp (E Q x) (hypSwap Q)),
        fun _ _ => rfl, fun _ _ => rfl, ez Q, ec Q, fun _ _ => rfl,
        fun x => .of_comp .of_swap (.of_comp (genE x) .of_swap),
        OMA.Aux_mo_396289.conj, ?_⟩
      intro s h
      obtain ⟨x,t,k⟩ := stab s h
      exact ⟨x,t,k,generated k,fun _ _ d => uniq d k⟩
    · intro s
      constructor
      · intro h
        exact ⟨orthInv s, genInv h, s.left_inv _⟩
      · rintro ⟨g,hg,h⟩
        obtain ⟨x,t,k⟩ := stab (orthComp g s) h
        exact WallGen.of_eq (.of_comp (genInv hg) (generated k)) (fun p => g.left_inv _)
  · intro s
    refine ⟨?_, plane s⟩
    rcases plane s with h | h | h | h
    · exact WallGen.of_eq (.of_embed (orthId zeroQuadForm)) (fun p => (h p).symm)
    · exact WallGen.of_eq .of_neg (fun p => (h p).symm)
    · exact WallGen.of_eq .of_swap (fun p => (h p).symm)
    · exact WallGen.of_eq (.of_comp .of_neg .of_swap) (fun p => (h p).symm)
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;>
      have d := h (hypE zeroQuadForm) <;>
      simp [orthId, orthComp, hypNeg, hypSwap, hypE] at d
