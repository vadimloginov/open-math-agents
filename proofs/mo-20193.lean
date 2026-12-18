import OMAStatements.S_mo_20193
import Mathlib

-- Problem: mo-20193
-- Upstream: https://mathoverflow.net/questions/20193
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.S_mo_20193.bndL {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (w : S → ℤ) :
    ∀ (u : Word E) (s : S), boundary p (lifted p u s) w = w s - w (dest p u s) := by
  intro u
  induction u with
  | nil => intro s; simp [boundary, lifted, dest]
  | cons a u ih =>
    intro s
    have h := ih (step p a s)
    unfold boundary at h ⊢
    simp only [lifted, dest, add_mul, Finset.sum_add_distrib, h]
    rcases a with ⟨e0, b⟩
    cases b <;> simp [step, ite_mul, Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq']

theorem OMA.S_mo_20193.p3 : ∀ u : Word (Option Bool), ∀ i j,
    lifted mono u false i j + lifted mono u true i j = downstairs u i := by
  intro u
  induction u with
  | nil => intro i j; simp [lifted, downstairs]
  | cons a u ih =>
    intro i j
    have h := ih i j
    rcases a with ⟨e0, b⟩
    rcases e0 with _ | x <;> cases b <;> cases j <;> simp [lifted, downstairs, step, mono] at h ⊢ <;>
      omega

theorem OMA.S_mo_20193.sol : type_of% @OMA.S_mo_20193.main := by
  refine ⟨?_, fun E S _ _ _ _ p u s w => bndL p w u s, p3, ?_, ?_, ?_, ?_⟩
  · intro E S _ _ _ _ p o r hr
    constructor
    · intro e s w
      have h1 := bndL p w (r s) o
      have h2 := bndL p w (r (p e s)) o
      rw [hr] at h1 h2
      unfold boundary at h1 h2 ⊢
      simp only [loop, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
      simp [ite_mul, Finset.sum_ite_eq']
    · intro z hz i j
      have := hz (fun k => lifted p (r k) o i j)
      unfold boundary at this
      simp only [loop, mul_add, Finset.sum_add_distrib, this]
      simp [mul_ite, Finset.sum_ite_eq']
  · intro σ
    cases hf : σ false <;> cases ht : σ true
    · exact absurd (σ.injective (hf.trans ht.symm)) (by simp)
    · left; intro s; cases s <;> simp [hf, ht]
    · right; intro s; cases s <;> simp [hf, ht, mono]
    · exact absurd (σ.injective (hf.trans ht.symm)) (by simp)
  · intro v w
    simp [boundary, handles, mono, Fintype.sum_option]
  · intro z hz
    have h := hz (fun s => if s then 1 else 0)
    simp [boundary, mono, Fintype.sum_option] at h
    refine ⟨fun i j => z (some i) j, ⟨z none false, 0, ?_⟩, ?_⟩
    · intro i j
      rcases i with _ | i
      · cases j <;> simp [handles, cap] <;> omega
      · simp [handles, cap]
    · rintro v ⟨a, b, hab⟩
      funext i j
      have := hab (some i) j
      simp [handles, cap] at this
      exact this.symm
  · refine ⟨handles (fun _ j => if j then 1 else 0), ?_, ?_⟩
    · intro w; simp [boundary, handles, mono, Fintype.sum_option]
    · rintro ⟨a, b, hab⟩
      have := hab (some true) true
      simp [handles, cap] at this

theorem OMA.solution : type_of% @OMA.S_mo_20193.main := OMA.S_mo_20193.sol
