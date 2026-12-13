import OMAStatements.S_mo_431009
import Mathlib

-- Problem: mo-431009
-- Upstream: https://mathoverflow.net/questions/431009
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_431009
open OMA.S_mo_431009
variable {O : Type} (B : BicatOn O) {A C D E : O}

lemma post {f g h : B.Hom A C} (i : TwoIso B.TwoMor B.id₂ B.vcomp g h)
    {x y : B.TwoMor f g} (e : B.vcomp i.to x = B.vcomp i.to y) : x = y := by
  simpa only [← B.vcomp_assoc, i.inv_to, B.vcomp_id_left] using
    congrArg (fun z => B.vcomp i.inv z) e

lemma pre {f g h : B.Hom A C} (i : TwoIso B.TwoMor B.id₂ B.vcomp f g)
    {x y : B.TwoMor g h} (e : B.vcomp x i.to = B.vcomp y i.to) : x = y := by
  simpa only [B.vcomp_assoc, i.to_inv, B.vcomp_id_right] using
    congrArg (fun z => B.vcomp z i.inv) e

lemma fl {f g : B.Hom A C} {x y : B.TwoMor f g}
    (e : B.hcomp₂ (B.id₂ (B.id₁ C)) x = B.hcomp₂ (B.id₂ (B.id₁ C)) y) : x = y := by
  apply pre B (B.lunit f)
  rw [← B.lunit_nat, ← B.lunit_nat y, e]

lemma fr {f g : B.Hom A C} {x y : B.TwoMor f g}
    (e : B.hcomp₂ x (B.id₂ (B.id₁ A)) = B.hcomp₂ y (B.id₂ (B.id₁ A))) : x = y := by
  apply pre B (B.runit f)
  rw [← B.runit_nat, ← B.runit_nat y, e]

lemma wl (k : B.Hom C D) {f g h : B.Hom A C} (x : B.TwoMor g h) (y : B.TwoMor f g) :
    B.hcomp₂ (B.id₂ k) (B.vcomp x y) =
      B.vcomp (B.hcomp₂ (B.id₂ k) x) (B.hcomp₂ (B.id₂ k) y) := by
  simpa only [B.vcomp_id_left] using B.interchange (B.id₂ k) (B.id₂ k) x y

lemma wr {f g h : B.Hom C D} (x : B.TwoMor g h) (y : B.TwoMor f g) (k : B.Hom A C) :
    B.hcomp₂ (B.vcomp x y) (B.id₂ k) =
      B.vcomp (B.hcomp₂ x (B.id₂ k)) (B.hcomp₂ y (B.id₂ k)) := by
  simpa only [B.vcomp_id_left] using B.interchange x y (B.id₂ k) (B.id₂ k)

def whisk {g h : B.Hom C D} (i : TwoIso B.TwoMor B.id₂ B.vcomp g h) (f : B.Hom A C) :
    TwoIso B.TwoMor B.id₂ B.vcomp (B.hcomp g f) (B.hcomp h f) where
  «to» := B.hcomp₂ i.to (B.id₂ f)
  inv := B.hcomp₂ i.inv (B.id₂ f)
  to_inv := by rw [← wr, i.to_inv, B.hcomp₂_id]
  inv_to := by rw [← wr, i.inv_to, B.hcomp₂_id]

lemma left (g : B.Hom C D) (f : B.Hom A C) :
    B.vcomp (B.lunit (B.hcomp g f)).to (B.assoc (B.id₁ D) g f).to =
      B.hcomp₂ (B.lunit g).to (B.id₂ f) := by
  apply fl B
  let k := B.id₁ D
  apply pre B (B.assoc k (B.hcomp (B.id₁ D) g) f)
  apply pre B (whisk B (B.assoc k (B.id₁ D) g) f)
  unfold whisk
  dsimp only
  rw [wl, B.vcomp_assoc, B.vcomp_assoc, B.pentagon, ← B.vcomp_assoc, B.triangle]
  have n := B.assoc_nat (B.runit k).to (B.id₂ g) (B.id₂ f)
  rw [B.hcomp₂_id] at n
  rw [← n, ← B.triangle k g, wr, ← B.vcomp_assoc, B.assoc_nat, B.vcomp_assoc]

lemma right (g : B.Hom C D) (f : B.Hom A C) :
    B.vcomp (B.hcomp₂ (B.id₂ g) (B.runit f).to) (B.assoc g f (B.id₁ A)).to =
      (B.runit (B.hcomp g f)).to := by
  apply fr B
  let k := B.id₁ A
  apply post B (B.assoc g f k)
  have n := B.assoc_nat (B.id₂ g) (B.id₂ f) (B.lunit k).to
  rw [B.hcomp₂_id] at n
  rw [wr, ← B.vcomp_assoc, B.assoc_nat, B.vcomp_assoc, ← B.triangle (B.hcomp g f) k,
    ← B.vcomp_assoc _ _ (B.assoc (B.hcomp g f) (B.id₁ A) k).to, n,
    B.vcomp_assoc, ← B.pentagon, ← B.vcomp_assoc, ← B.vcomp_assoc, ← wl, B.triangle, B.vcomp_assoc]

lemma same (A : O) : (B.lunit (B.id₁ A)).to = (B.runit (B.id₁ A)).to := by
  let i := B.id₁ A
  have n := post B (B.lunit i) (B.lunit_nat (B.lunit i).to)
  apply fr B
  rw [← left, ← n, B.triangle]

variable (U : AltUnit B A)

def phi : TwoIso B.TwoMor B.id₂ B.vcomp (B.id₁ A) U.e where
  «to» := B.vcomp (B.lunit U.e).to (U.runit' (B.id₁ A)).inv
  inv := B.vcomp (U.runit' (B.id₁ A)).to (B.lunit U.e).inv
  to_inv := by
    rw [B.vcomp_assoc, ← B.vcomp_assoc (U.runit' _).inv, (U.runit' (B.id₁ A)).inv_to,
      B.vcomp_id_left, (B.lunit U.e).to_inv]
  inv_to := by
    rw [B.vcomp_assoc, ← B.vcomp_assoc (B.lunit _).inv, (B.lunit U.e).inv_to,
      B.vcomp_id_left, (U.runit' (B.id₁ A)).to_inv]

lemma base :
    B.vcomp (U.runit' (B.id₁ A)).to (B.hcomp₂ (B.id₂ (B.id₁ A)) (phi B U).to) =
      (B.runit (B.id₁ A)).to := by
  apply post B (phi B U)
  rw [← same B A, ← B.lunit_nat (phi B U).to, ← B.vcomp_assoc]
  have h : B.vcomp (phi B U).to (U.runit' (B.id₁ A)).to = (B.lunit U.e).to := by
    change B.vcomp (B.vcomp _ (U.runit' (B.id₁ A)).inv) _ = _
    rw [B.vcomp_assoc, (U.runit' (B.id₁ A)).inv_to, B.vcomp_id_right]
  rw [h]

lemma transfer (g : B.Hom A D) (f : B.Hom C A) :
    B.vcomp (B.hcomp₂ (B.id₂ g)
      (B.vcomp (U.lunit' f).to (B.hcomp₂ (phi B U).to (B.id₂ f))))
      (B.assoc g (B.id₁ A) f).to =
    B.hcomp₂ (B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) (phi B U).to)) (B.id₂ f) := by
  rw [wl, B.vcomp_assoc, ← B.assoc_nat, ← B.vcomp_assoc, U.triangle', ← wr]

lemma compatL (f : B.Hom C A) :
    B.vcomp (U.lunit' f).to (B.hcomp₂ (phi B U).to (B.id₂ f)) = (B.lunit f).to := by
  apply fl B
  apply pre B (B.assoc (B.id₁ A) (B.id₁ A) f)
  rw [transfer, base, B.triangle]

lemma compatR (g : B.Hom A D) :
    B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) (phi B U).to) = (B.runit g).to := by
  apply fr B
  rw [← transfer, compatL, B.triangle]

def weak : BicatOn Unit where
  Hom := fun _ _ => Bool
  TwoMor := fun _ _ => Unit
  id₂ := fun _ => ()
  vcomp := fun _ _ => ()
  vcomp_id_left := by intros; rfl
  vcomp_id_right := by intros; rfl
  vcomp_assoc := by intros; rfl
  id₁ := fun _ => false
  hcomp := fun _ _ => true
  hcomp₂ := fun _ _ => ()
  hcomp₂_id := by intros; rfl
  interchange := by intros; rfl
  assoc := fun _ _ _ => ⟨(), (), rfl, rfl⟩
  assoc_nat := by intros; rfl
  pentagon := by intros; rfl
  lunit := fun _ => ⟨(), (), rfl, rfl⟩
  runit := fun _ => ⟨(), (), rfl, rfl⟩
  lunit_nat := by intros; rfl
  runit_nat := by intros; rfl
  triangle := by intros; rfl

def exampleD : DoubleBicat where
  Obj := Unit
  H := weak
  V := weak
  Sq := fun _ _ _ _ => Unit
  hSqComp := fun _ _ => ()
  vSqComp := fun _ _ => ()
  hSqId := fun _ => ()
  vSqId := fun _ => ()
  act := fun _ _ _ _ _ => ()
  act_id := by intros; rfl
  act_comp := by intros; rfl
  sq_interchange := by intros; rfl
  hSq_lunit := by intros; rfl
  hSq_runit := by intros; rfl
  vSq_lunit := by intros; rfl
  vSq_runit := by intros; rfl
  id_sq_compat := by intros; rfl

end OMA.Aux_mo_431009

open OMA.Aux_mo_431009 OMA.S_mo_431009 in
theorem OMA.solution : type_of% @OMA.S_mo_431009.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro O B
    exact ⟨fun g f => left B g f, fun g f => right B g f, same B⟩
  · intro O B A U
    refine ⟨phi B U, fun f => compatL B U f, fun g => compatR B U g, ?_⟩
    intro ψ h
    apply fr B
    apply post B (U.lunit' (B.id₁ A))
    rw [h, compatL]
  · intro D
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A B C E h k v w σ
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [D.hSq_lunit, D.act_comp, (D.H.lunit h).to_inv, (D.H.lunit k).to_inv,
          D.V.vcomp_id_left, D.V.vcomp_id_left, D.act_id]
      · rw [D.hSq_runit, D.act_comp, (D.H.runit h).to_inv, (D.H.runit k).to_inv,
          D.V.vcomp_id_left, D.V.vcomp_id_left, D.act_id]
      · rw [D.vSq_lunit, D.act_comp, (D.V.lunit v).to_inv, (D.V.lunit w).to_inv,
          D.H.vcomp_id_left, D.H.vcomp_id_left, D.act_id]
      · rw [D.vSq_runit, D.act_comp, (D.V.runit v).to_inv, (D.V.runit w).to_inv,
          D.H.vcomp_id_left, D.H.vcomp_id_left, D.act_id]
    · intro A
      rw [D.id_sq_compat]
    · intro A B h
      exact D.act_id _
    · intro A B h k l β α
      unfold embedH
      rw [D.act_comp, D.H.vcomp_id_left, D.V.vcomp_id_left, D.V.vcomp_id_left]
    · intros
      exact D.sq_interchange _ _ _ _
  · exact ⟨exampleD, (), (), false, false, (by change true ≠ false; decide), (by change true ≠ false; decide)⟩
