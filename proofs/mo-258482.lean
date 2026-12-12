import OMAStatements.S_mo_258482
import Mathlib

-- Problem: mo-258482
-- Upstream: https://mathoverflow.net/questions/258482
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_258482
namespace OMA.Aux_mo_258482

variable {R : Type} [Ring R] {m k : ℕ} {g : (Fin m → R) → Fin k → R}

lemma linZero (h : IsRightLin g) (j : Fin k) : g (fun _ => 0) j = 0 := by
  simpa using h.2 (fun _ => 0) 0 j

lemma preserves {I : R → Prop} (hi : IsLeftIdeal I) (h : IsRightLin g)
    (v : Fin m → R) (hv : ∀ i, I (v i)) (j : Fin k) : I (g v j) := by
  let G : (Fin m → R) →+ R :=
    { toFun := fun x => g x j
      map_zero' := linZero h j
      map_add' := fun x y => h.1 x y j }
  let e (i : Fin m) : Fin m → R := fun t => if i = t then 1 else 0
  have E : v = ∑ i, (fun t => e i t * v i : Fin m → R) := by
    funext t
    simp [Finset.sum_apply, e, ite_mul]
  change I (G v)
  rw [E, map_sum]
  apply Finset.sum_induction _ I hi.2.1 hi.1
  intro i _
  change I (g (fun t => e i t * v i) j)
  rw [h.2]
  exact hi.2.2.1 _ _ (hv i)

end OMA.Aux_mo_258482
open OMA.Aux_mo_258482

theorem OMA.solution : type_of% @OMA.S_mo_258482.main := by
  intro R inst I n d a b hi hc hm hb ha ht
  have emptyVec (i : ℤ) (h : i < a ∨ b < i) (v : Fin (n i) → R) :
      v = fun _ => 0 := by
    funext j
    have := hb i h
    have hj := j.isLt
    omega
  let F (i : ℤ) (v : Fin (n i) → R) (_ : Fin (n (i + (b - a)))) :=
    if h : 0 < n i then v ⟨0, h⟩ else 0
  have fl (i : ℤ) : IsRightLin (F i) := by
    by_cases h : 0 < n i <;> simp [IsRightLin, F, h]
  have fc : IsChainMap n d (b - a) F := by
    refine ⟨fl, ?_⟩
    intro i v j
    have hl : i < a := by
      by_contra! h
      have := hb (i + 1 + (b - a)) (Or.inr (by omega))
      have hj := j.isLt
      omega
    have z : d i v = fun _ => 0 := by
      rw [emptyVec i (Or.inl hl) v]
      exact funext (linZero (hc.1 i))
    unfold castVec
    rw [z, linZero (fl _) j, emptyVec i (Or.inl hl) v]
    have zz : F i (fun _ => 0) = fun _ => 0 := funext (linZero (fl i))
    rw [zz, linZero (hc.1 _)]
  have fn : ¬ IsNullHomotopic n d (b - a) F := by
    rintro ⟨s, hs, he⟩
    let j : Fin (n (a + (b - a))) := ⟨0, by rwa [show a + (b - a) = b by omega]⟩
    have e := he a (fun _ => 1) j
    simp only [F, dif_pos ha, castVec] at e
    apply hi.2.2.2
    rw [e]
    exact hi.2.1 _ _ (hm _ _ _) (preserves hi (hs _) _ (hm _ _) _)
  have single : a ≤ b → IsTilting n d → a = b := by
    intro hab til
    by_contra ne
    exact fn (til _ (by omega) F fc)
  refine ⟨fun _ => ⟨F, fc, fn⟩, single, ?_⟩
  intro hab til rank
  have eq := single hab til
  have dz (i : ℤ) (v : Fin (n i) → R) : d i v = fun _ => 0 := by
    funext j
    have h : i < a ∨ b < i := by
      by_contra! h
      have := hb (i + 1) (Or.inr (by omega))
      have hj := j.isLt
      omega
    rw [emptyVec i h v, linZero (hc.1 _)]
  constructor
  · rintro f ⟨s, hs, he⟩ i v j
    rw [he]
    unfold castVec
    rw [dz, dz, linZero (hs _), add_zero]
  let p : Fin (n (a + 0)) := ⟨0, by simpa using ha⟩
  let ev (f : ∀ i : ℤ, (Fin (n i) → R) → Fin (n (i + 0)) → R) :=
    f a (fun _ => 1) p
  let sc (r : R) (i : ℤ) (v : Fin (n i) → R) (j : Fin (n (i + 0))) :=
    r * castVec (congrArg n (Int.add_zero i).symm) v j
  have evalLin (g : ∀ i : ℤ, (Fin (n i) → R) → Fin (n (i + 0)) → R)
      (hg : IsChainMap n d 0 g) (v : Fin (n a) → R) (t : Fin (n a)) :
      g a v p = ev g * v t := by
    have e : (fun _ : Fin (n a) => (1 : R) * v t) = v := by
      funext u
      rw [one_mul, show t = u from Fin.ext (by omega)]
    have H := (hg.1 a).2 (fun _ => 1) (v t) p
    rw [e] at H
    exact H
  refine ⟨ev, sc, ?_, ?_, ?_, rfl, fun _ _ => rfl, ?_⟩
  · intro r
    constructor
    · intro i
      simp [IsRightLin, sc, castVec, mul_add, mul_assoc]
    · intro i v j
      rw [dz, dz]
      simp [sc, castVec]
  · intro r
    exact mul_one r
  · intro f hf i v j
    have ia : i = a := by
      by_contra ne
      have := hb (i + 0) (by omega)
      have hj := j.isLt
      omega
    subst i
    have jp : j = p := by
      have : n (a + 0) = 1 := by simpa using rank
      exact Fin.ext (by omega)
    subst j
    exact evalLin f hf v ⟨p.val, by simpa using p.isLt⟩
  · intro f g hg
    exact evalLin g hg (castVec (congrArg n (Int.add_zero a)) (f a (fun _ => 1)))
      ⟨p.val, by simpa using p.isLt⟩
