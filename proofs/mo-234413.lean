import OMAStatements.S_mo_234413
import Mathlib

-- Problem: mo-234413
-- Upstream: https://mathoverflow.net/questions/234413
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_234413

theorem OMA.solution : type_of% @OMA.S_mo_234413.main := by
  intro G inst S hinv hconj hgen
  have shortest (g : G) : ∃ l : List G, l.length = wordNorm S g ∧
      (∀ x ∈ l, x ∈ S) ∧ l.prod = g := by
    obtain ⟨l, hl, hp⟩ := hgen g
    exact Nat.sInf_mem (s := {n : ℕ | ∃ w : List G, w.length = n ∧
      (∀ x ∈ w, x ∈ S) ∧ w.prod = g}) ⟨l.length, l, rfl, hl, hp⟩
  have bound (g : G) (l : List G) (hl : ∀ x ∈ l, x ∈ S) (hp : l.prod = g) :
      wordNorm S g ≤ l.length := by
    unfold wordNorm
    exact Nat.sInf_le ⟨l, rfl, hl, hp⟩
  have inv_le (g : G) : wordNorm S g⁻¹ ≤ wordNorm S g := by
    obtain ⟨l, llen, hl, rfl⟩ := shortest g
    rw [← llen]
    have h := bound l.prod⁻¹ (l.map fun x => x⁻¹).reverse (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact hinv y (hl y hy)) (List.prod_inv_reverse l).symm
    simpa using h
  have conj_le (g h : G) : wordNorm S (h * g * h⁻¹) ≤ wordNorm S g := by
    obtain ⟨l, llen, hl, rfl⟩ := shortest g
    rw [← llen]
    have hprod (w : List G) :
        (w.map fun x => h * x * h⁻¹).prod = h * w.prod * h⁻¹ := by
      induction w with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
        simp [mul_assoc]
    have hb := bound _ _ (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hconj y (hl y hy) h) (hprod l)
    simpa using hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro hg
      obtain ⟨l, llen, _, hp⟩ := shortest g
      have he := List.length_eq_zero_iff.mp (llen.trans hg)
      simpa [he] using hp.symm
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (bound 1 [] (by simp) rfl)
  · intro g
    exact le_antisymm (inv_le g) (by simpa using inv_le g⁻¹)
  · intro g h
    obtain ⟨l, llen, hl, lp⟩ := shortest g
    obtain ⟨r, rlen, hr, rp⟩ := shortest h
    rw [← llen, ← rlen, ← List.length_append]
    apply bound
    · intro x hx
      exact (List.mem_append.mp hx).elim (hl x) (hr x)
    · rw [List.prod_append, lp, rp]
  · intro g h
    apply le_antisymm (conj_le g h)
    simpa [mul_assoc] using conj_le (h * g * h⁻¹) h⁻¹
