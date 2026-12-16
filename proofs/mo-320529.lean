import OMAStatements.S_mo_320529
import Mathlib

-- Problem: mo-320529
-- Upstream: https://mathoverflow.net/questions/320529
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_320529
open OMA.S_mo_320529

variable {X F : Type} {p : X → F}

def extra (s : F → X) (hs : ∀ y, p (s y) = y) (n : Nat) (v : CechObj p n) :
    CechObj p (n+1) := by
  let w : Fin (n+2) → X := Fin.cons (s (cechAug v)) v.val
  have hw : ∀ i, p (w i) = cechAug v := by
    intro i
    cases i using Fin.cases with
    | zero => exact hs _
    | succ k => exact v.property k 0
  exact ⟨w, fun i j => (hw i).trans (hw j).symm⟩

lemma shiftFace {n : Nat} (i : Fin (n+2)) (k : Fin (n+1)) :
    faceIdx i.succ k.succ = (faceIdx i k).succ := by
  apply Fin.ext
  unfold faceIdx
  simp only [Fin.val_succ]
  split_ifs <;> simp only <;> omega

lemma shiftDegen {n : Nat} (i : Fin (n+1)) (k : Fin (n+2)) :
    degenIdx i.succ k.succ = (degenIdx i k).succ := by
  apply Fin.ext
  unfold degenIdx
  simp only [Fin.val_succ]
  split_ifs <;> simp only <;> omega

variable {A B C : Grpd} {q : GrpdFun A B}

lemma glueMap (D : DescentData q C) {x y} (f : A.Hom x y) :
    D.glue x y (q.onHom f) = D.funX.onHom f := by
  have h := D.glue_nat (A.id x) f (B.id _) (q.onHom f) (by rw [q.map_id])
  rw [D.funX.map_id, C.comp_id, D.glue_id, C.comp_id] at h
  exact h

def liftArrow (e : EssSurj q) {x y} (f : B.Hom x y) :=
  B.comp (B.inv (e.liftIso y)) (B.comp f (e.liftIso x))

lemma square (e : EssSurj q) {x y} (f : B.Hom x y) :
    B.comp (e.liftIso y) (liftArrow e f) = B.comp f (e.liftIso x) := by
  unfold liftArrow
  rw [← B.comp_assoc, B.comp_inv, B.id_comp]

def recover (e : EssSurj q) (D : DescentData q C) : GrpdFun B C where
  onObj x := D.funX.onObj (e.liftObj x)
  onHom f := D.glue _ _ (liftArrow e f)
  map_id x := by unfold liftArrow; rw [B.id_comp, B.inv_comp, D.glue_id]
  map_comp g f := by
    have h : liftArrow e (B.comp g f) = B.comp (liftArrow e g) (liftArrow e f) := by
      unfold liftArrow
      simp only [B.comp_assoc]
      rw [← B.comp_assoc (e.liftIso _) (B.inv _) _, B.comp_inv, B.id_comp]
    rw [h, D.glue_comp]

def comparison (e : EssSurj q) (D : DescentData q C) :
    DescentIso (restrictToDescent q (recover e D)) D where
  app x := D.glue _ _ (e.liftIso (q.onObj x))
  natX f := by
    simp only [restrictToDescent, recover]
    rw [← glueMap D f, ← D.glue_comp, ← D.glue_comp, square]
  compat_glue x y g := by
    simp only [restrictToDescent, recover]
    rw [← D.glue_comp, ← D.glue_comp, square]

end OMA.Aux_mo_320529

open OMA.S_mo_320529 OMA.Aux_mo_320529 in
theorem OMA.solution : type_of% @OMA.S_mo_320529.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X F p
    constructor
    · intro n i j hij v
      apply Subtype.ext
      funext k
      simp only [cechFace]
      apply congrArg v.val
      apply Fin.ext
      unfold faceIdx
      simp only [apply_ite Fin.val]
      split_ifs <;> omega
    intro s hs
    refine ⟨extra s hs, ?_, ?_, ?_, ?_⟩
    · intro n v
      apply Subtype.ext
      funext k
      change (extra s hs n v).val k.succ = v.val k
      simp [extra]
    · intro n i v
      apply Subtype.ext
      funext k
      cases k using Fin.cases with
      | zero =>
        change s (cechAug v) = s (cechAug (cechFace i v))
        exact congrArg s (v.property 0 (faceIdx i 0))
      | succ k =>
        change (extra s hs _ v).val (faceIdx i.succ k.succ) = _
        rw [shiftFace]
        simp [extra, cechFace]
    · intro n i v
      apply Subtype.ext
      funext k
      cases k using Fin.cases with
      | zero =>
        change s (cechAug v) = s (cechAug (cechDegen i v))
        exact congrArg s (v.property 0 (degenIdx i 0))
      | succ k =>
        change (extra s hs _ v).val (degenIdx i.succ k.succ) = _
        rw [shiftDegen]
        simp [extra, cechDegen]
    · intro v
      rfl
  · intro X U F p u
    refine ⟨fun n z =>
      ⟨fun i => ⟨(z.val.1.val i, z.val.2), (z.val.1.property i 0).trans z.property⟩,
       fun _ _ => rfl⟩,
      fun n w =>
        ⟨(⟨fun i => (w.val i).val.1, fun i j =>
          (w.val i).property.trans ((congrArg u (w.property i j)).trans (w.val j).property.symm)⟩,
          (w.val 0).val.2), (w.val 0).property⟩, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · intro n w
      apply Subtype.ext
      funext i
      exact Subtype.ext (Prod.ext rfl (w.property 0 i))
    · intros
      rfl
    · intros
      rfl
  · intro X F G p e
    refine ⟨recover e, ?_, fun D => ⟨comparison e D⟩⟩
    intro Φ
    refine ⟨⟨fun x => Φ.onHom (e.liftIso x), ?_⟩⟩
    intro x y f
    simp only [recover, restrictToDescent]
    rw [← Φ.map_comp, ← Φ.map_comp, square]
  · intro G H
    refine ⟨⟨⟨fun _ => (), fun _ => G.one⟩⟩, ?_⟩
    intro D
    refine ⟨D.glue_id (), fun g h => D.glue_comp () () () g h, ?_⟩
    let Φ : GrpdFun (deloopGrpd G) H :=
      { onObj := fun _ => D.funX.onObj ()
        onHom := fun g => D.glue () () g
        map_id := fun _ => D.glue_id ()
        map_comp := fun g f => D.glue_comp () () () f g }
    refine ⟨Φ, rfl, fun _ => rfl, ⟨⟨fun _ => H.id _, ?_, ?_⟩⟩⟩
    · intro x y f
      exact (H.comp_id (D.funX.onHom f)).trans ((glueMap D f).symm.trans (H.id_comp _).symm)
    · intro x y g
      exact (H.comp_id (D.glue x y g)).trans (H.id_comp _).symm
