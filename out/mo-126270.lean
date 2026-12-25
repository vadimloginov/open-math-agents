import OMAStatements.S_mo_126270
import Mathlib
-- ID: mo-126270
-- UTC: 2026-12-25T14:01:07Z
-- SHA: 6e483fe24a5bbab24e506435dbf3ec67839482d5
-- Model: GPT-6

open OMA.S_mo_126270
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_126270.main := by
  classical
  intro k _ K Γ _ P
  let V := fun n : ℕ => Fin n → k
  have splitV (d m n : ℕ) (h : d = m + n) : Nonempty (V d ≃ₗ[k] V m × V n) := by
    exact ⟨LinearEquiv.ofFinrankEq _ _ (by simp [V, Module.finrank_prod, h])⟩
  let arrow {d e m n p : ℕ} (u : V d ≃ₗ[k] V m × V n) (v : V e ≃ₗ[k] V n × V p) :
      V d →ₗ[k] V e :=
    v.symm.toLinearMap.comp ((LinearMap.inl k _ _).comp
      ((LinearMap.snd k _ _).comp u.toLinearMap))
  have ex {d e f m n p q : ℕ} (u : V d ≃ₗ[k] V m × V n)
      (v : V e ≃ₗ[k] V n × V p) (w : V f ≃ₗ[k] V p × V q) :
      Function.Exact (arrow u v) (arrow v w) := by
    intro y
    constructor
    · intro hy
      have hh := congrArg w hy
      simp [arrow] at hh
      refine ⟨u.symm (0, (v y).1), v.injective ?_⟩
      simp [arrow]
      exact Prod.ext rfl hh.symm
    · rintro ⟨x, rfl⟩
      simp [arrow]
  let D : (Γ →₀ ℤ) → Dims Γ := fun p g i =>
    if i = 0 then (p g).toNat else (-(p g)).toNat
  have tri (p q r : Γ →₀ ℤ) (h : p + r = q) : ExactTriangle k (D p) (D q) (D r) := by
    subst q
    intro g
    let A := D p g
    let B := D (p + r) g
    let C := D r g
    let x := fun i => min (A i) (B i)
    let y := fun i => min (B i) (C i)
    let z := fun i => min (C i) (A (i + 1))
    have sums (i : ZMod 2) :
        A i = z (i+1) + x i ∧ B i = x i + y i ∧ C i = y i + z i := by
      have cases2 : i = 0 ∨ i = 1 := by revert i; decide
      rcases cases2 with rfl | rfl <;>
        simp [x,y,z,A,B,C,D, show (1:ZMod 2)+1 = 0 by decide] <;> omega
    let a := fun i => Classical.choice (splitV _ _ _ (sums i).1)
    let b := fun i => Classical.choice (splitV _ _ _ (sums i).2.1)
    let c := fun i => Classical.choice (splitV _ _ _ (sums i).2.2)
    have zz (i : ZMod 2) : z i = z (i+1+1) := by
      rw [add_assoc, show (1:ZMod 2)+1 = 0 by decide, add_zero]
    have close (i : ZMod 2) :
        ∃ l : V (C i) →ₗ[k] V (A (i+1)),
          Function.Exact (arrow (b i) (c i)) l ∧ Function.Exact l (arrow (a (i+1)) (b (i+1))) := by
      have aux {d e f j m n p q s t : ℕ} (u : V d ≃ₗ[k] V m × V n)
          (v : V e ≃ₗ[k] V n × V p) (w : V f ≃ₗ[k] V q × V s) (o : V j ≃ₗ[k] V s × V t)
          (eq : p = q) : ∃ l : V e →ₗ[k] V f, Function.Exact (arrow u v) l ∧
            Function.Exact l (arrow w o) := by
        subst q
        exact ⟨_, ex u v w, ex v w o⟩
      exact aux (b i) (c i) (a (i+1)) (b (i+1)) (zz i)
    choose l hl using close
    exact ⟨fun i => arrow (a i) (b i), fun i => arrow (b i) (c i), l,
      fun i => ⟨ex (a i) (b i) (c i), hl i⟩⟩
  have finiteD (p : Γ →₀ ℤ) : FiniteTotal (D p) := by
    apply (p.support.finite_toSet.prod (Set.finite_univ (α := ZMod 2))).subset
    rintro ⟨g,i⟩ hi
    refine ⟨Finsupp.mem_support_iff.mpr ?_, Set.mem_univ _⟩
    intro he
    exact hi (by simp [D, he])
  have euler (p : Γ →₀ ℤ) : HasEuler (D p) p := by
    intro g
    simp [D]
    <;> omega
  have shift (t : Term K Γ) : t.dims (fun L => D (P L)) = D (t.value P) := by
    funext g i
    have hg : (P t.link).mapDomain (fun a => a + t.deg) g = P t.link (g - t.deg) := by
      simpa using Finsupp.mapDomain_apply (f := fun a => a + t.deg)
        (fun _ _ h => add_right_cancel h) (P t.link) (g - t.deg)
    have two (j : ZMod 2) : j = 0 ∨ j = 1 := by revert j; decide
    rcases two t.odd with h | h <;> rcases two i with rfl | rfl <;>
      simp [Term.dims, Term.value, D, hg, h, show (1:ZMod 2)+1 = 0 by decide]
  refine ⟨fun L => D (P L), fun L => ⟨finiteD _, euler _⟩, ?_, ?_, ?_⟩
  · intro L M
    constructor
    · intro he
      ext g
      change D (P L) = D (P M) at he
      rw [← euler (P L) g, ← euler (P M) g, he]
    · exact congrArg D
  · intro a b c h
    rw [shift, shift, shift]
    exact tri _ _ _ h
  · intro n t h
    let f := fun j : ℕ => if hj : j < n then (t ⟨j,hj⟩).value P else 0
    let S := fun j => ∑ i ∈ Finset.range j, f i
    have hn : S n = 0 := by
      unfold S
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [f] using h
    have dz : D 0 = 0 := by funext g i; simp [D]
    refine ⟨fun j => D (S j), by simpa [S] using dz, by change D (S n) = 0; rw [hn, dz], fun j => finiteD _, ?_⟩
    intro j
    rw [shift]
    apply tri
    simp [S, Finset.sum_range_succ, f]
