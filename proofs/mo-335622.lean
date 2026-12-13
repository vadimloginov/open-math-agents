import OMAStatements.S_mo_335622
import Mathlib

-- Problem: mo-335622
-- Upstream: https://mathoverflow.net/questions/335622
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_335622 Finset
namespace OMA.Aux_mo_335622

lemma form (d : Fin 4 → ℤ) :
    4 * titsForm sq4Arrows sq4Rels d =
    (2*d 1-d 0-d 3)^2 + (2*d 2-d 0-d 3)^2 + 2*d 0^2 + 2*d 3^2 := by
  simp +decide [titsForm, Fin.sum_univ_four, sq4Arrows, sq4Rels]
  ring

def pot {k : Type} [Field k] {n : ℕ} (p : Fin (n+1) → Fin (n+1))
    (hp : ∀ i, i ≠ 0 → p i < i) (c : Fin (n+1) → k) (i : Fin (n+1)) : k :=
  if _h : i = 0 then 0 else c i + pot p hp c (p i)
termination_by i.val
decreasing_by exact hp i _h

end OMA.Aux_mo_335622
open OMA.Aux_mo_335622

theorem OMA.solution : type_of% @OMA.S_mo_335622.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n a r J d hd
    have e (b : Fin n → Fin n → ℕ) (i j : Fin n) :
        (restrictArrows b J i j : ℤ) * d i * d j = b i j * d i * d j := by
      by_cases hi : i ∈ J
      · by_cases hj : j ∈ J
        · simp [restrictArrows, hi, hj]
        · simp [hd j hj]
      · simp [hd i hi]
    simp only [titsForm, e]
  · intro n a r i j hij ai aj aji aij ri rj rij rji hw
    let s : Finset (Fin n) := {i,j}
    let d : Fin n → ℕ := fun k => if k ∈ s then 1 else 0
    have pair (f : Fin n → ℤ) (hf : ∀ k, k ∉ s → f k = 0) :
        ∑ k, f k = f i + f j := by
      rw [← sum_subset (subset_univ s) (fun k _ hk => hf k hk)]
      simp [s, hij]
    have dbl (b : Fin n → Fin n → ℕ) :
        (∑ x, ∑ y, (b x y : ℤ) * d x * d y) =
        (b i i : ℤ) + b i j + (b j i + (b j j : ℤ)) := by
      have row (x : Fin n) : (∑ y, (b x y : ℤ) * d x * d y) =
          b x i * (d x : ℤ) + b x j * (d x : ℤ) := by
        rw [pair _ (by intro k hk; simp [d, hk])]
        simp [d, s]
      simp_rw [row]
      rw [pair _ (by intro k hk; simp [d, hk])]
      simp [d, s]
    specialize hw d ⟨i, by simp [d, s]⟩
    unfold titsForm at hw
    rw [dbl, dbl, pair _ (by intro k hk; simp [d, hk])] at hw
    simp [d, s, ai, aj, aji, ri, rj, rij, rji] at hw
    omega
  · rintro k _ a b c d e f ⟨h,g⟩
    exact ⟨0,a,b,e+a,a-c,by ring,by ring,by ring,by linear_combination h - g,
      by ring,by linear_combination -h⟩
  · intro i _ k hk j _ hj
    by_contra hn
    have eq : j = 3 := by fin_cases j <;> simp_all
    subst j
    have stay : k = 3 := by
      change Relation.ReflTransGen (HasEdge ex5Arrows) 3 k at hj
      clear hk
      induction hj with
      | refl => rfl
      | tail _ edge ih => simp [HasEdge, ex5Arrows, ih] at edge
    simp [stay] at hk
  · rintro k _ ⟨a,b,c,d,h,g,u,v⟩
    apply one_ne_zero (α := k)
    linear_combination h - g - u + v
  · intro h
    exact (by decide : ¬ (0 < titsForm ex5Arrows ex5Rels
      (fun i => ((if i = 3 then 0 else 1 : ℕ) : ℤ)))) (h
      (fun i => if i = 3 then 0 else 1) ⟨0, by decide⟩)
  · unfold IsTriangular
    decide
  · intro k _ a b e f h
    unfold IsSq4Deriv at h
    exact ⟨0,a,b,e+a,by ring,by ring,by ring,by linear_combination -h⟩
  · rintro d ⟨i,hi⟩
    have h := form (fun j => d j)
    have u := sq_nonneg (2*(d 1 : ℤ)-d 0-d 3)
    have v := sq_nonneg (2*(d 2 : ℤ)-d 0-d 3)
    by_contra! hn
    have a : (d 0 : ℤ) = 0 := by nlinarith
    have b : (d 3 : ℤ) = 0 := by nlinarith
    rw [a,b] at h
    have c : (d 1 : ℤ) = 0 := by nlinarith
    have e : (d 2 : ℤ) = 0 := by nlinarith
    have z : ∀ j, (d j : ℤ) = 0 := by
      intro j
      fin_cases j
      · exact a
      · exact c
      · exact e
      · exact b
    specialize z i
    omega
  · rintro d ⟨_,hd⟩
    have h := form (fun j => d j)
    rw [hd] at h
    dsimp at h
    have u := sq_nonneg (2*(d 1 : ℤ)-d 0-d 3)
    have v := sq_nonneg (2*(d 2 : ℤ)-d 0-d 3)
    have a : (d 0 : ℤ) ≤ 1 := by by_contra! ha; nlinarith
    have b : (d 3 : ℤ) ≤ 1 := by by_contra! hb; nlinarith
    have c : (d 1 : ℤ) ≤ 1 := by
      by_contra! hc
      nlinarith [sq_nonneg ((d 1 : ℤ)-d 0-d 3), sq_nonneg ((d 0 : ℤ)-d 3)]
    have e : (d 2 : ℤ) ≤ 1 := by
      by_contra! he
      nlinarith [sq_nonneg ((d 2 : ℤ)-d 0-d 3), sq_nonneg ((d 0 : ℤ)-d 3)]
    omega
  · intro k _ n p hp c
    refine ⟨pot p hp c, fun i hi => ?_⟩
    rw [pot, dif_neg hi, add_sub_cancel_right]
