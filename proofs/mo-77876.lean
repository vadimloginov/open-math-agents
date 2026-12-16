import OMAStatements.S_mo_77876
import Mathlib

-- Problem: mo-77876
-- Upstream: https://mathoverflow.net/questions/77876
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_77876 in
theorem OMA.aux_fs (g : Nat) (u : Fin g → Int) : finSum g u = ∑ i, u i := by
  induction g with
  | zero => simp [finSum]
  | succ g ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

open OMA.S_mo_77876 in
theorem OMA.aux_rf (g : Nat) (x y : LatticeVec g) :
    riemannForm g x y = ∑ i, (x.u i * y.v i - x.v i * y.u i) := OMA.aux_fs g _

open OMA.S_mo_77876 in
theorem OMA.aux_dual (g : Nat) (x y : LatticeVec g) :
    dualEval g (polMap g y) x = riemannForm g x y := by
  rw [OMA.aux_rf, dualEval, OMA.aux_fs]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [polMap]; ring

open OMA.S_mo_77876 in
theorem OMA.aux_tw (g n : Nat) (x y : LatticeVec g) :
    twistedWeil g n x y = riemannForm g x y % (n : Int) := by
  rw [twistedWeil, canonicalWeil, OMA.aux_dual]; rfl

open OMA.S_mo_77876 in
theorem OMA.aux_self (g : Nat) (x : LatticeVec g) : riemannForm g x x = 0 := by
  rw [OMA.aux_rf]
  exact Finset.sum_eq_zero fun i _ => by ring

open OMA.S_mo_77876 in
theorem OMA.aux_skew (g : Nat) (x y : LatticeVec g) :
    riemannForm g x y = -riemannForm g y x := by
  rw [OMA.aux_rf, OMA.aux_rf, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

open OMA.S_mo_77876 in
theorem OMA.aux_add (g : Nat) (x z y : LatticeVec g) :
    riemannForm g (lAdd x z) y = riemannForm g x y + riemannForm g z y := by
  rw [OMA.aux_rf, OMA.aux_rf, OMA.aux_rf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [lAdd]; ring

open OMA.S_mo_77876 in
theorem OMA.aux_smul (g : Nat) (c : Int) (x y : LatticeVec g) :
    riemannForm g (lSmul c x) y = c * riemannForm g x y := by
  rw [OMA.aux_rf, OMA.aux_rf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [lSmul]; ring

open OMA.S_mo_77876 in
theorem OMA.aux_cong (g n : Nat) (x x' y y' : LatticeVec g)
    (hx : LatticeCong g n x x') (hy : LatticeCong g n y y') :
    twistedWeil g n x y = twistedWeil g n x' y' := by
  rw [OMA.aux_tw, OMA.aux_tw]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  rw [OMA.aux_rf, OMA.aux_rf, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero (hx i).1
  obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero (hx i).2
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero (hy i).1
  obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero (hy i).2
  simp only [Int.ofNat_eq_natCast] at ha hb hc hd
  refine ⟨a * y.v i + x'.u i * d - b * y.u i - x'.v i * c, ?_⟩
  linear_combination y.v i * ha + x'.u i * hd - y.u i * hb - x'.v i * hc

open OMA.S_mo_77876 in
theorem OMA.aux_F (g : Nat) (x : LatticeVec g) (k : Fin g) :
    riemannForm g x (basisF g k) = x.u k := by
  rw [OMA.aux_rf]; simp [basisF]

open OMA.S_mo_77876 in
theorem OMA.aux_E (g : Nat) (x : LatticeVec g) (k : Fin g) :
    riemannForm g x (basisE g k) = -x.v k := by
  rw [OMA.aux_rf]; simp [basisE]

open OMA.S_mo_77876 in
theorem OMA.solution : type_of% @OMA.S_mo_77876.main := by
  refine ⟨⟨fun g x y => ⟨OMA.aux_self g x, OMA.aux_skew g x y⟩,
    fun g x z y c => ⟨OMA.aux_add g x z y, OMA.aux_smul g c x y⟩,
    fun g i j => ⟨?_, ?_, ?_⟩,
    fun g y l x => ⟨OMA.aux_dual g x y, ?_, ?_⟩⟩,
    ⟨fun g n x y => ⟨?_, ?_, ?_, ?_⟩,
      fun g n x x' y y' _ hx hy => OMA.aux_cong g n x x' y y' hx hy,
      fun g n x z y _ => ⟨?_, ?_⟩,
      fun g n x _ => ⟨fun h i => ⟨?_, ?_⟩, fun h y => ?_⟩⟩,
    fun g m n x y hm hn => ?_,
    ⟨fun g n T x y => ?_, ?_⟩, ?_, ?_⟩
  · rw [OMA.aux_F]; simp only [basisE, eq_comm]
  · rw [OMA.aux_E]; simp [basisE]
  · rw [OMA.aux_F]; simp [basisF]
  · simp [polInv, polMap]
  · simp [polInv, polMap]
  · rw [OMA.aux_tw]; rfl
  · rw [OMA.aux_tw]; simp
  · rw [OMA.aux_tw, OMA.aux_smul]; simp
  · rw [OMA.aux_tw, OMA.aux_self]; simp
  · simp only [OMA.aux_tw, OMA.aux_add, Int.ofNat_eq_natCast]
    exact Int.add_emod _ _ _
  · simp only [OMA.aux_tw, Int.ofNat_eq_natCast]
    rw [← Int.add_emod, OMA.aux_skew g x y]; simp
  · have := h (basisF g i)
    rw [OMA.aux_tw, OMA.aux_F] at this
    simpa [lZero] using this
  · have := h (basisE g i)
    rw [OMA.aux_tw, OMA.aux_E] at this
    simpa [lZero] using this
  · rw [OMA.aux_cong g n x (lZero g) y y h (fun i => by simp), OMA.aux_tw, OMA.aux_rf]
    simp [lZero]
  · simp only [OMA.aux_tw, Int.ofNat_eq_natCast]
    rw [Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod]
    push_cast
    exact Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hm)
  · rw [OMA.aux_tw, OMA.aux_tw, T.preserves_form]
  · intro h
    have := congrArg (fun z => z.u 0) h
    simp [sp2Shear, basisF] at this
  · intro h
    have := (h 0).1
    simp [basisE, lZero] at this
  · intro y
    simp [polarizedWeil, polarizedForm, finSum, basisE]
