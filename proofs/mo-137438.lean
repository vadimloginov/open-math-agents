import OMAStatements.S_mo_137438
import Mathlib

-- Problem: mo-137438
-- Upstream: https://mathoverflow.net/questions/137438
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_137438

namespace OMA.Aux_mo_137438

variable {G V I Z : Type} (A : GroupAction G V)

lemma undo (g : G) (x : V) : A.act (A.inv g) (A.act g x) = x := by
  rw [← A.act_mul, A.mul_left_inv, A.act_one]

lemma action_inj (g : G) : Function.Injective (A.act g) :=
  Function.LeftInverse.injective (undo A g)

lemma universal : isCategoricalQuotient A (coarseProj A) := by
  constructor
  · intro g x
    exact Eq.symm (Quotient.sound (s := orbitSetoid A) (a := x) (b := A.act g x) ⟨g, rfl⟩)
  intro Z f hf
  refine ⟨Quotient.lift f (s := orbitSetoid A) ?_, fun _ => rfl, ?_⟩
  · rintro x y ⟨g, rfl⟩
    exact (hf g x).symm
  · intro g hg
    funext m
    exact Quotient.inductionOn m hg

lemma uniqueEnd {M : Type} {p : V → M} (hp : isCategoricalQuotient A p)
    (f : M → M) (h : ∀ x, f (p x) = p x) : f = id := by
  obtain ⟨_, _, hu⟩ := hp.2 M p hp.1
  exact (hu f h).trans (hu id (fun _ => rfl)).symm

lemma separation (F : I → V → Z) (hf : ∀ i, isGInvariant A (F i)) :
    separatesOrbits A F ↔ Function.Injective (inducedModuliMap A F hf) := by
  constructor
  · intro h m n
    refine Quotient.inductionOn₂ m n ?_
    intro x y he
    exact Quotient.sound (h x y (fun i => congrFun he i))
  · intro h x y he
    exact Quotient.exact (h (a₁ := coarseProj A x) (a₂ := coarseProj A y) (funext he))

end OMA.Aux_mo_137438

open OMA.Aux_mo_137438

theorem OMA.solution : type_of% @OMA.S_mo_137438.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G V A
    refine ⟨A.act_one, ?_, ?_, ?_, fun x y => ⟨Quotient.exact, Quotient.sound (s := orbitSetoid A) (a := x) (b := y)⟩,
      universal A, ?_⟩
    · unfold stab
      intro x g h hg hh
      rw [A.act_mul, hh, hg]
    · unfold stab
      intro x g hg
      exact (congrArg (A.act (A.inv g)) hg.symm).trans (undo A g x)
    · intro x y h g hy
      subst y
      unfold stab
      rw [A.act_mul, A.act_mul, ← (action_inj A (A.inv h)).eq_iff, undo A h x]
    · intro M p hp
      obtain ⟨f, hf, hu⟩ := (universal A).2 M p hp.1
      obtain ⟨g, hg, _⟩ := hp.2 _ _ (universal A).1
      have l := uniqueEnd A (universal A) (g ∘ f) (by intro x; simp [hf, hg])
      have r := uniqueEnd A hp (f ∘ g) (by intro x; simp [hf, hg])
      refine ⟨f, ⟨hf, ?_, fun y => ⟨g y, congrFun r y⟩⟩, hu⟩
      intro m n e
      exact (congrFun l m).symm.trans ((congrArg g e).trans (congrFun l n))
  · intro G V U A B
    have right (x : U) : B.mul x B.one = x := by rw [B.mul_comm, B.one_mul]
    have cancel (x y z : U) :
        B.mul (B.mul x (B.inv y)) (B.mul y z) = B.mul x z := by
      rw [B.mul_assoc, ← B.mul_assoc (B.inv y), B.mul_left_inv, B.one_mul]
    have swap (a b c d : U) :
        B.mul (B.mul a b) (B.mul c d) = B.mul (B.mul a c) (B.mul b d) := by
      rw [B.mul_assoc, ← B.mul_assoc b, B.mul_comm b c, B.mul_assoc c, B.mul_assoc]
    have invmul (a b : U) : B.inv (B.mul a b) = B.mul (B.inv a) (B.inv b) := by
      have e : B.mul (B.mul a b) (B.mul (B.inv a) (B.inv b)) = B.one := by
        rw [B.mul_comm, swap, B.mul_left_inv, B.mul_left_inv, B.one_mul]
      exact (right (B.inv (B.mul a b))).symm.trans (by
        rw [← e, ← B.mul_assoc, B.mul_left_inv, B.one_mul])
    have ratio (f k : G → V → U) (hf : isLinearization A B f)
        (hk : isLinearization A B k) : isLinearization A B (ratioLin B f k) := by
      unfold isLinearization ratioLin
      constructor
      · intro x
        rw [hf.1, hk.1, B.mul_comm, B.mul_left_inv]
      · intro g h x
        rw [hf.2, hk.2, invmul, swap]
    refine ⟨?_, ratio, ?_, ?_, ?_⟩
    · intro f c hf hc
      unfold isLinearization twistLin
      constructor
      · intro x
        rw [hc.1, hf.1, B.one_mul]
      · intro g h x
        rw [hc.2, hf.2, swap]
    · intro f k x hf hk h
      have hr := ratio f k hf hk
      exact ⟨hr.1 x, fun g t => (hr.2 g t x).trans
        (congrArg (fun u => B.mul u (ratioLin B f k t x)) (h g _ x))⟩
    · intro s
      unfold isLinearization coboundaryLin
      constructor
      · intro x
        rw [A.act_one, B.mul_comm, B.mul_left_inv]
      · intro g h x
        rw [A.act_mul, cancel]
    · intro f s
      unfold coboundaryLin
      constructor
      · intro h g x
        rw [← h, B.mul_assoc, B.mul_comm (s x), B.mul_left_inv, right]
      · intro h g x
        rw [h, B.mul_assoc, B.mul_left_inv, right]
  · intro G V I Z A F hf
    exact (separation A F hf).trans ⟨fun h _ _ e => h e, fun h {_ _} => h _ _⟩
  · have hs : separatesOrbits signAction (fun (_ : Unit) (x : Int) => x * x) := by
      intro x y h
      have e : x ^ 2 = y ^ 2 := by simpa only [pow_two] using h ()
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he | he
      · exact ⟨false, he⟩
      · exact ⟨true, show -x = y by omega⟩
    refine ⟨⟨rfl, rfl⟩, ?_, ?_, hs, fun hf _ _ e => (separation signAction _ hf).mp hs e⟩
    · intro x hx g
      cases g
      · exact iff_of_true rfl rfl
      · simp [stab, signAction]
        omega
    · intro g x
      cases g <;> simp [signAction]
