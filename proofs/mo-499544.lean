import OMAStatements.S_mo_499544
import Mathlib

-- Problem: mo-499544
-- Upstream: https://mathoverflow.net/questions/499544
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_499544
open OMA.S_mo_499544

variable {R : Type} [CommRing R] {σ : R →+* R} {r p : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
variable {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D)

theorem liftMaps (f : ℕ → Hom F D)
    (hk : ∀ n, p ^ (n + 1) • f n = 0)
    (ht : ∀ n, p • f (n + 1) = f n) :
    ∃ a : Hom F A, ∀ n x, (P.j n).val (a.val x) = (f n).val x := by
  have hex (x : X) := P.complete (fun n => (f n).val x)
    (fun n => by
      change p ^ (n + 1) • homEval x (f n) = 0
      rw [← map_nsmul, hk, map_zero])
    (fun n => by
      change p • homEval x (f (n + 1)) = homEval x (f n)
      rw [← map_nsmul, ht])
  choose a ha using hex
  let b : X →ₗ[R] Y := {
    toFun := a
    map_add' := by
      intro x y
      apply P.separated
      funext n
      change (P.j n).val (a (x + y)) = (P.j n).val (a x + a y)
      rw [map_add, ha, ha, ha, map_add]
    map_smul' := by
      intro c x
      apply P.separated
      funext n
      change (P.j n).val (a (c • x)) = (P.j n).val (c • a x)
      rw [map_smul, ha, ha, map_smul] }
  have hb : Preserves F A b := by
    intro i x
    have hm : a x ∈ A.fil i := by
      apply P.fil_reflect
      intro n
      rw [ha]
      exact ((f n).property i x).choose
    refine ⟨hm, ?_⟩
    apply P.separated
    funext n
    obtain ⟨hu, he⟩ := (P.j n).property i ⟨a x, hm⟩
    obtain ⟨hv, hf⟩ := (f n).property i x
    change (P.j n).val (A.phi i ⟨a x, hm⟩) = (P.j n).val (a (F.phi i x))
    rw [← he, ha (F.phi i x), ← hf]
    apply congrArg (D.phi i)
    exact Subtype.ext (ha x n)
  exact ⟨⟨b, hb⟩, fun n x => ha x n⟩

theorem onto (h : ∀ (n : ℕ) (f : Hom F D), p ^ (n + 1) • f = 0 →
      ∃ f' : Hom F D, p • f' = f) :
    Function.Surjective (compare (F := F) P) := by
  intro t
  choose! step hs using h
  let f : ℕ → Hom F D := Nat.rec t.val step
  have hk (n : ℕ) : p ^ (n + 1) • f n = 0 := by
    induction n with
    | zero =>
      rw [pow_one]
      exact t.property
    | succ n ih =>
      rw [pow_succ p (n + 1), mul_smul, show p • f (n+1) = f n from hs n _ ih, ih]
  obtain ⟨a, ha⟩ := liftMaps P f hk (fun n => hs n _ (hk n))
  exact ⟨a, Subtype.ext (Subtype.ext (LinearMap.ext (ha 0)))⟩

theorem kernel : (timesNat p (Hom F A)).range = (compare (F := F) P).ker := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    change compare P (p • b) = 0
    rw [map_nsmul]
    exact Subtype.ext (show p • (compare P b).val = 0 from (compare P b).property)
  · intro h
    let f (n : ℕ) : Hom F D := postcompose (P.j n) a
    have hz : f 0 = 0 := congrArg Subtype.val (show compare P a = 0 from h)
    have ht (n : ℕ) : p • f (n+1) = f n := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      change homEval x (p • f (n+1)) = homEval x (f n)
      rw [map_nsmul]
      exact P.transition n (a.val x)
    have hk (n : ℕ) : p ^ n • f n = 0 := by
      induction n with
      | zero => rw [pow_zero, one_smul, hz]
      | succ n ih => rw [pow_succ, mul_smul, ht, ih]
    obtain ⟨b, hb⟩ := liftMaps P (fun n => f (n+1)) (fun n => hk (n+1))
      (fun n => ht (n+1))
    refine ⟨b, ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change homEval x (p • b) = a.val x
    rw [map_nsmul]
    apply P.separated
    funext n
    change (P.j n).val (p • b.val x) = (P.j n).val (a.val x)
    rw [map_nsmul, hb]
    exact P.transition n (a.val x)

end OMA.Aux_mo_499544

open OMA.S_mo_499544 OMA.Aux_mo_499544 in
theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  intro p _ k _ _ _ r _ M L V G _ _ _ _ _ _ _ _ _ F _ A D P gA gD hA hD hG hExact
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq (kernel (F := F) P)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (onto P hExact)), fun _ => rfl, ?_⟩
  intro g f
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact hG 0 g (f.val x)
