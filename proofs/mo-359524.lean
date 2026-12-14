import OMAStatements.S_mo_359524
import Mathlib

-- Problem: mo-359524
-- Upstream: https://mathoverflow.net/questions/359524
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_359524

variable {R A B C : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C}

theorem middle [IsNoetherianRing R] (h : f.range = g.ker)
    [Module.Finite R A] [Module.Finite R C] : Module.Finite R B := by
  have : Module.Finite R g.ker := by
    rw [← h]
    exact Module.Finite.equiv f.quotKerEquivRange
  have : Module.Finite R (B ⧸ g.ker) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient g.ker

theorem inj (h : f.range = g.ker) (ha : Subsingleton A) : Function.Injective g := by
  rw [← LinearMap.ker_eq_bot, ← h]
  apply eq_bot_iff.mpr
  rintro _ ⟨x, rfl⟩
  simp [ha.elim x 0]

theorem surj (h : f.range = g.ker) (hc : Subsingleton C) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top, h]
  exact top_unique fun x _ => LinearMap.mem_ker.mpr (hc.elim _ _)

open Polynomial

theorem graded (R : Type) [CommRing R] (k : ℕ) :
    Nonempty ((degreeLT R (k + 1) ⧸ (degreeLT R k).comap
      (degreeLT R (k + 1)).subtype) ≃ₗ[R] R) := by
  let L := (lcoeff R k).comp (degreeLT R (k + 1)).subtype
  have he : (degreeLT R k).comap (degreeLT R (k + 1)).subtype = L.ker := by
    ext p
    change p.val ∈ degreeLT R k ↔ p.val.coeff k = 0
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    refine ⟨fun h => h k le_rfl, fun h m hm => ?_⟩
    rcases hm.eq_or_lt with rfl | ht
    · exact h
    exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp p.property) m ht
  rw [he]
  refine ⟨L.quotKerEquivOfSurjective ?_⟩
  intro a
  refine ⟨⟨monomial k a, monomial_coe_mem_degreeLT (Fin.last k) a⟩, ?_⟩
  change (monomial k a).coeff k = a
  simp

end OMA.Aux_mo_359524

open OMA.Aux_mo_359524 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_359524.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ _ A B C _ _ _ _ _ _ f g h _ _
    exact middle h
  · intro R _ _ M _ _ d fil hz ht hm hq
    have H (i : Fin (d + 1)) : Module.Finite R (fil i) := by
      induction i using Fin.induction with
      | zero => rw [hz]; infer_instance
      | succ i ih =>
        have := hq i
        have := Module.Finite.equiv
          (Submodule.comapSubtypeEquivOfLe (hm (Fin.castSucc_le_succ i))).symm
        exact Module.Finite.of_submodule_quotient ((fil i.castSucc).comap (fil i.succ).subtype)
    have := H (Fin.last d)
    rw [ht] at this
    exact Module.Finite.equiv Submodule.topEquiv
  · intro R _ _ D Z T L G F _ _ i p δ d tr ex amp single
    obtain ⟨lz, lp, gz, gp, lf, gf⟩ := tr
    obtain ⟨e₁, e₂, e₃⟩ := ex
    obtain ⟨low, high⟩ := amp
    have win (A : D) (n : ℤ) :
        Nonempty (F n A ≃ₗ[R] F n (G (n - d - 1) (L n A))) := by
      have u (j : ℤ) (hj : j ≤ n) := low _ n (gz A n) j hj
      have v (j : ℤ) (hj : n - (d : ℤ) - 1 + d < j) :=
        high _ _ (lz (L n A) (n - d - 1)) j hj
      have hi (j : ℤ) (hj : j ≤ n) : Function.Injective (i A n (j + 1)) :=
        inj (e₃ A n j) (u j hj)
      have hi' := hi (n - 1) (by omega)
      rw [sub_add_cancel] at hi'
      exact ⟨(LinearEquiv.ofBijective (i A n n)
        ⟨hi', surj (e₁ A n n) (u n le_rfl)⟩).symm.trans
          (LinearEquiv.ofBijective (p (L n A) (n - d - 1) n)
            ⟨inj (e₁ _ _ _) (v n (by omega)), surj (e₂ _ _ _) (v (n + 1) (by omega))⟩)⟩
    refine ⟨win, ?_⟩
    intro A ha n
    have bounded (s : ℕ) (B : D) (b : ℤ) (hb : ∀ q, T B q)
        (lo : ∀ q, q < b → Z B q) (up : ∀ q, b + s < q → Z B q) :
        Module.Finite R (F n B) := by
      induction s generalizing B b with
      | zero =>
        exact single B b (fun j hj => by
          rcases lt_or_gt_of_ne hj with h | h
          · exact lo j h
          · exact up j (by omega)) (hb b) n
      | succ s ih =>
        have := single (L b B) b (fun j hj => by
          rcases lt_or_gt_of_ne hj with h | h
          · exact lp B b j (lo j h)
          · exact lz B b j h) (lf B b b (hb b)) n
        have := ih (G b B) (b + 1) (fun q => gf B b q (hb q))
          (fun q h => gz B b q (by omega)) (fun q h => gp B b q (up q (by omega)))
        exact middle (e₁ B b n)
    obtain ⟨e⟩ := win A n
    have := bounded d (G (n - d - 1) (L n A)) (n - d)
      (fun q => gf _ _ q (lf A n q (ha q)))
      (fun q h => gz _ _ q (by omega)) (fun q h => gp _ _ q (lz A n q (by omega)))
    exact Module.Finite.equiv e.symm
  · intro R _ _
    refine ⟨Polynomial R, inferInstance, inferInstance, degreeLT R, ?_,
      fun _ _ h => degreeLT_mono h, ?_, graded R, ?_, Polynomial.not_finite⟩
    · ext p
      simp [mem_degreeLT, Polynomial.ext_iff]
    · apply top_unique
      intro p _
      apply (le_iSup (degreeLT R) (p.natDegree + 1))
      exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
    · intro k
      exact Module.Finite.equiv (graded R k).some.symm
