import OMAStatements.S_mo_295601
-- ID: mo-295601
-- UTC: 2026-12-23T15:43:33Z
-- SHA: f08375248bc516d48ac65ab0622820cb107592b1
-- Model: GPT-6

open OMA.S_mo_295601 MvPolynomial

-- The parametrized torus avoiding all the divisors is still dense.
-- Missing: a cohomological obstruction on the intersection and an example violating it.
theorem OMA.partial_1 {m d c r : ℕ} {Y : Set (Vec m)}
    (h : SmoothProjective d Y) (a : Fin (m+1) → Fin r → ℕ)
    (ht : vanishingIdeal ℂ (insert 0 Y) = vanishingIdeal ℂ (monomials r a))
    (D : Fin c → Set (Vec m)) (hd : ∀ i, DivisorSupport Y (D i))
    (q : Poly m) (hq : ∃ x ∈ Y, eval x q ≠ 0) :
    ∃ x ∈ monomials r a, x ∈ Y ∧ eval x q ≠ 0 ∧ ∀ i, x ∉ D i := by
  obtain ⟨x,hx,hqx⟩ := hq
  let I := vanishingIdeal ℂ (insert 0 Y)
  have hp : I.IsPrime := h.2.2.1
  have outside : ∀ p : Poly m, ∀ z ∈ Y, eval z p ≠ 0 → p ∉ I :=
    fun p z hz hn hm => hn (mem_vanishingIdeal_iff.mp hm z (Set.mem_insert_of_mem _ hz))
  have aux (i : Fin c) : ∃ p : Poly m, p ∉ I ∧ ∀ z ∈ D i, eval z p = 0 := by
    obtain ⟨u,v,_,_,_,_,hu,⟨w,hw,hv⟩,he⟩ := (hd i).2.2 x hx
    refine ⟨u*v,fun hm => (hp.mem_or_mem hm).elim (outside u x hx hu) (outside v w hw hv),?_⟩
    intro z hz
    rw [map_mul]
    by_cases hz' : eval z u = 0
    · exact mul_eq_zero_of_left hz' _
    exact mul_eq_zero_of_right _ ((he z ((hd i).1 hz) hz').mp hz)
  choose p hpi hpd using aux
  have hn : q * ∏ i, p i ∉ I := by
    intro hm
    rcases hp.mem_or_mem hm with hh | hh
    · exact outside q x hx hqx hh
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hh
    exact hpi i hi
  unfold I at hn
  rw [ht, mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨z,hz,hval⟩ := hn
  change eval z _ ≠ 0 at hval
  rw [map_mul, map_prod] at hval
  have hz0 : z ≠ 0 := by
    obtain ⟨t,tne,b,bne,hb⟩ := hz
    rw [hb]
    intro he
    have he' := congrFun he 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he'
    exact mul_ne_zero bne (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (tne j)) he'
  have hy : z ∈ insert 0 Y := by
    rw [← h.2.1.2.2, ht, mem_zeroLocus_iff]
    exact fun f hf => mem_vanishingIdeal_iff.mp hf z hz
  refine ⟨z,hz,(Set.mem_insert_iff.mp hy).resolve_left hz0,left_ne_zero_of_mul hval,?_⟩
  intro i hi
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hval) i (Finset.mem_univ _) (hpd i z hi)

#print axioms OMA.partial_1
