import OMAStatements.S_mo_395976
import Mathlib

-- Problem: mo-395976
-- Upstream: https://mathoverflow.net/questions/395976
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P395976
open OMA.S_mo_395976

theorem numEq_iff (D : GaloisIntersectionData) (L M : D.PicK.Carrier) :
    NumEq D L M ↔ ∀ C, D.pair L C = D.pair M C := by
  unfold NumEq NumZero
  refine forall_congr' fun C => ?_
  rw [D.pair_add_left, D.pair_neg_left]
  constructor <;> intro h <;> omega

theorem pair_act (D : GaloisIntersectionData) (σ : D.Γ.G) (L : D.PicK.Carrier) (C : D.CurveK) :
    D.pair (D.actPic σ L) C = D.pair L (D.actCurve (D.Γ.inv σ) C) := by
  have h := D.pair_galois σ L (D.actCurve (D.Γ.inv σ) C)
  rwa [← D.actCurve_mul, D.Γ.mul_right_inv, D.actCurve_one] at h

theorem act_zero (D : GaloisIntersectionData) (σ : D.Γ.G) :
    D.actPic σ D.PicK.zero = D.PicK.zero := by
  have h := D.actPic_add σ (D.PicK.neg D.PicK.zero) D.PicK.zero
  rw [D.PicK.add_left_neg, D.actPic_neg, D.PicK.add_left_neg] at h
  exact h

theorem act_sum (D : GaloisIntersectionData) (σ : D.Γ.G) (l : List D.PicK.Carrier) :
    D.actPic σ (listSum D.PicK l) = listSum D.PicK (l.map (D.actPic σ)) := by
  induction l with
  | nil => exact act_zero D σ
  | cons x xs ih => simp only [listSum, List.map_cons, D.actPic_add, ih]

theorem sum_perm (A : AbGroupData) {l m : List A.Carrier} (h : l.Perm m) :
    listSum A l = listSum A m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listSum, ih]
  | swap x y l =>
    simp only [listSum]
    rw [← A.add_assoc, ← A.add_assoc, A.add_comm y x]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem elems_perm (Γ : FinGroup) (σ : Γ.G) : (Γ.elems.map (Γ.mul σ)).Perm Γ.elems := by
  have inj : Function.Injective (Γ.mul σ) := by
    intro a b h
    have h2 := congrArg (Γ.mul (Γ.inv σ)) h
    simpa only [← Γ.mul_assoc, Γ.mul_left_inv, Γ.one_mul] using h2
  refine (List.perm_ext_iff_of_nodup (Γ.elems_nodup.map inj) Γ.elems_nodup).2 fun a => ?_
  refine ⟨fun _ => Γ.elems_complete a, fun _ => List.mem_map.2
    ⟨Γ.mul (Γ.inv σ) a, Γ.elems_complete _, ?_⟩⟩
  rw [← Γ.mul_assoc, Γ.mul_right_inv, Γ.one_mul]

theorem norm_inv (D : GaloisIntersectionData) (L : D.PicK.Carrier) (σ : D.Γ.G) :
    D.actPic σ (galoisNorm D L) = galoisNorm D L := by
  unfold galoisNorm
  rw [act_sum, List.map_map]
  have h := sum_perm D.PicK ((elems_perm D.Γ σ).map (fun τ => D.actPic τ L))
  rw [List.map_map] at h
  rw [← h]
  congr 1
  refine List.map_congr_left fun τ _ => ?_
  exact (D.actPic_mul σ τ L).symm

theorem pair_nsmul (D : GaloisIntersectionData) (n : Nat) (L : D.PicK.Carrier) (C : D.CurveK) :
    D.pair (nsmul D.PicK n L) C = n * D.pair L C := by
  induction n with
  | zero => simp [nsmul, D.pair_zero_left]
  | succ n ih => rw [nsmul, D.pair_add_left, ih]; push_cast; ring

theorem norm_num' (D : GaloisIntersectionData) (L : D.PicK.Carrier)
    (h : ∀ σ, NumEq D (D.actPic σ L) L) :
    NumEq D (galoisNorm D L) (nsmul D.PicK D.Γ.elems.length L) := by
  rw [numEq_iff]
  intro C
  rw [pair_nsmul]
  unfold galoisNorm
  induction D.Γ.elems with
  | nil => simp [listSum, D.pair_zero_left]
  | cons x xs ih =>
    rw [List.map_cons, listSum, D.pair_add_left, ih, (numEq_iff D _ _).1 (h x) C,
      List.length_cons]
    push_cast; ring

theorem descent (A : ConeActionData) (Pi IntPi : A.Cone → Prop)
    (hF : IsFundamentalDomain A Pi IntPi)
    (hI : ∀ σ x, IntPi x → IntPi (A.actGammaCone σ x)) (z : A.Cone)
    (hz : ∀ σ, A.actGammaCone σ z = z) (g : A.G) (w : A.Cone) (hw : IntPi w)
    (hgw : A.actGCone g w = z) :
    (∀ σ, A.actGammaG σ g = g) ∧ (∀ σ, A.actGammaCone σ w = w) := by
  have cancel : ∀ x, A.actGCone (A.gInv g) (A.actGCone g x) = x := fun x => by
    rw [← A.actGCone_mul, A.gMul_left_inv, A.actGCone_one]
  have rinv : A.gMul g (A.gInv g) = A.gOne := by
    have h1 := A.gMul_left_inv (A.gInv g)
    calc A.gMul g (A.gInv g)
        = A.gMul (A.gMul (A.gInv (A.gInv g)) (A.gInv g)) (A.gMul g (A.gInv g)) := by
          rw [h1, A.gOne_mul]
      _ = A.gMul (A.gInv (A.gInv g)) (A.gMul (A.gMul (A.gInv g) g) (A.gInv g)) := by
          rw [A.gMul_assoc, A.gMul_assoc]
      _ = A.gOne := by rw [A.gMul_left_inv, A.gOne_mul, h1]
  have key : ∀ σ, A.actGCone (A.actGammaG σ g) (A.actGammaCone σ w) = A.actGCone g w := by
    intro σ
    rw [← A.compat, hgw, hz]
  have mulOne : A.gMul g A.gOne = g := by
    rw [← A.gMul_left_inv g, ← A.gMul_assoc, rinv, A.gOne_mul]
  have h1 : ∀ σ, A.actGammaG σ g = g := by
    intro σ
    have e : A.gMul (A.gInv g) (A.actGammaG σ g) = A.gOne := by
      apply hF.2.2 _ _ (hI σ w hw)
      rw [A.actGCone_mul, key, cancel]
      exact hw
    have e2 := congrArg (A.gMul g) e
    rwa [← A.gMul_assoc, rinv, A.gOne_mul, mulOne] at e2
  refine ⟨h1, fun σ => ?_⟩
  have k := key σ
  rw [h1] at k
  have k2 := congrArg (A.actGCone (A.gInv g)) k
  rwa [cancel, cancel] at k2

theorem part1b : (∀ σ, NumEq integralCounterexample (integralCounterexample.actPic σ ((1 : Int), (0 : Int))) ((1 : Int), (0 : Int))) ∧
     (¬ ∃ M, (∀ σ, integralCounterexample.actPic σ M = M) ∧
             NumEq integralCounterexample M ((1 : Int), (0 : Int))) := by
  constructor
  · intro σ
    refine (numEq_iff _ _ _).2 fun C => ?_
    cases σ <;> rfl
  · rintro ⟨⟨a, b⟩, h1, h2⟩
    have h3 : a - b = b := congrArg Prod.snd (h1 true)
    have h4 : a * 1 = 1 * 1 := (numEq_iff _ _ _).1 h2 (1 : Int)
    omega

theorem part2b : IsFundamentalDomain nonInvCone nonInvPi nonInvPi ∧
     (∃ z, ∀ σ, nonInvCone.actGammaCone σ z = z) ∧
     (∀ g, (∀ σ, nonInvCone.actGammaG σ g = g) → g = nonInvCone.gOne) ∧
     (¬ ∃ w, nonInvPi w ∧ ∀ σ, nonInvCone.actGammaCone σ w = w) := by
  refine ⟨⟨fun _ h => h, ?_, ?_⟩, ⟨((0 : Int), (0 : Int)), fun σ => by cases σ <;> rfl⟩, ?_, ?_⟩
  · rintro ⟨u, v⟩
    refine ⟨((u - v - 1) / 4 : Int),
      ((u - 2 * ((u - v - 1) / 4) : Int), (v + 2 * ((u - v - 1) / 4) : Int)), ?_, ?_⟩
    · show 1 ≤ (u - 2 * ((u - v - 1) / 4)) - (v + 2 * ((u - v - 1) / 4)) ∧
        (u - 2 * ((u - v - 1) / 4)) - (v + 2 * ((u - v - 1) / 4)) ≤ 4
      omega
    · refine Prod.ext ?_ ?_
      · show u - 2 * ((u - v - 1) / 4) + 2 * ((u - v - 1) / 4) = u
        omega
      · show v + 2 * ((u - v - 1) / 4) - 2 * ((u - v - 1) / 4) = v
        omega
  · intro g x h1 h2
    obtain ⟨u, v⟩ := x
    change Int at g
    change 1 ≤ u - v ∧ u - v ≤ 4 at h1
    change 1 ≤ (u + 2 * g) - (v - 2 * g) ∧ (u + 2 * g) - (v - 2 * g) ≤ 4 at h2
    show g = (0 : Int)
    omega
  · intro g h
    change Int at g
    have h1 : -g = g := h true
    show g = (0 : Int)
    omega
  · rintro ⟨⟨u, v⟩, h1, h2⟩
    have h3 : v = u := congrArg Prod.fst (h2 true)
    change 1 ≤ u - v ∧ u - v ≤ 4 at h1
    omega

theorem part2c : (∀ p, tildeAct true (tildeAct true p) = p) ∧
     (∀ p q, tildeAct true (tildeMul p q) = tildeMul (tildeAct true p) (tildeAct true q)) ∧
     (∀ σ p, (tildeAct σ p).1 = p.1) ∧
     (¬ ∃ b : Bool, tildeAct true (1, b) = (1, b)) ∧
     (∀ n : Int, ∃ m : Int, ∃ b : Bool,
       tildeAct true (m, b) = (m, b) ∧ (n = m ∨ n = m + 1)) := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · rintro ⟨n, b⟩
    simp [tildeAct]
  · rintro ⟨n, b⟩ ⟨m, c⟩
    rcases Int.emod_two_eq_zero_or_one n with h | h <;>
    rcases Int.emod_two_eq_zero_or_one m with h' | h' <;>
    cases b <;> cases c <;> simp [tildeAct, tildeMul, Int.add_emod, h, h']
  · rintro σ ⟨n, b⟩
    cases σ <;> rfl
  · intro n
    refine ⟨n - n % 2, false, ?_, by omega⟩
    have h : (n - n % 2) % 2 = 0 := by omega
    simp [tildeAct, h]

end OMA.P395976

open OMA.S_mo_395976 OMA.P395976 in
theorem OMA.solution : type_of% @OMA.S_mo_395976.main := by
  refine ⟨fun D => ⟨?_, ?_, norm_inv D, norm_num' D, ?_⟩, part1b, ?_, part2b, part2c⟩
  · intro σ L h C
    rw [pair_act]
    exact h _
  · intro σ L M h
    rw [numEq_iff] at h ⊢
    intro C
    rw [pair_act, pair_act]
    exact h _
  · intro PicX CurveX pb cpb pairX h1 h2
    refine ⟨fun M hM C => by rw [h1]; exact hM _, fun L hL => ?_⟩
    obtain ⟨M, hM⟩ := h2 (galoisNorm D L) (norm_inv D L)
    exact ⟨M, hM ▸ norm_num' D L hL⟩
  · intro A Pi IntPi hF hI
    refine ⟨?_, fun g x hx _ h => hF.2.2 g x hx h⟩
    rintro z hz ⟨g, w, hw, hgw⟩
    obtain ⟨a, b⟩ := descent A Pi IntPi hF hI z hz g w hw hgw
    exact ⟨g, w, a, hw, b, hgw⟩
