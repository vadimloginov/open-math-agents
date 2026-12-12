import OMAStatements.S_mo_420705
import Mathlib

-- Problem: mo-420705
-- Upstream: https://mathoverflow.net/questions/420705
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_420705
open OMA.S_mo_420705

lemma iz (V : IntInnerSpace) (x : V.Vec) : V.inner V.zero x = 0 := by
  have h := V.inner_add_left V.zero V.zero x
  rw [V.zero_add] at h
  omega

lemma zi (V : IntInnerSpace) (x : V.Vec) : V.inner x V.zero = 0 := by
  rw [V.inner_symm, iz]

variable (C : IntInnerComplex) (n : Nat)

lemma revAdj (y : (C.Omega (n+1)).Vec) (x : (C.Omega n).Vec) :
    (C.Omega n).inner (C.dAdj n y) x = (C.Omega (n+1)).inner y (C.d n x) := by
  rw [(C.Omega n).inner_symm, ← C.adj, (C.Omega (n+1)).inner_symm]

lemma dz : C.d n (C.Omega n).zero = (C.Omega (n+1)).zero := by
  rw [← (C.Omega (n+1)).inner_eq_zero_iff, C.adj, iz]

lemma az : C.dAdj n (C.Omega (n+1)).zero = (C.Omega n).zero := by
  rw [← (C.Omega n).inner_eq_zero_iff, revAdj, iz]

lemma aa (b : (C.Omega (n+2)).Vec) :
    C.dAdj n (C.dAdj (n+1) b) = (C.Omega n).zero := by
  rw [← (C.Omega n).inner_eq_zero_iff, revAdj, revAdj, C.d_comp_d, zi]

lemma energy (x y : (C.Omega (n+1)).Vec) :
    (C.Omega (n+1)).inner (hodgeLap C (n+1) x) y =
    (C.Omega (n+2)).inner (C.d (n+1) x) (C.d (n+1) y) +
    (C.Omega n).inner (C.dAdj n x) (C.dAdj n y) := by
  rw [hodgeLap, (C.Omega (n+1)).inner_add_left, revAdj, C.adj n]

lemma kernel (x : (C.Omega (n+1)).Vec) :
    hodgeLap C (n+1) x = (C.Omega (n+1)).zero ↔
    C.d (n+1) x = (C.Omega (n+2)).zero ∧ C.dAdj n x = (C.Omega n).zero := by
  constructor
  · intro h
    have e := energy C n x x
    rw [h, iz] at e
    rw [← (C.Omega (n+2)).inner_eq_zero_iff, ← (C.Omega n).inner_eq_zero_iff]
    have := (C.Omega (n+2)).inner_nonneg (C.d (n+1) x)
    have hn := (C.Omega n).inner_nonneg (C.dAdj n x)
    omega
  · rintro ⟨h,g⟩
    rw [hodgeLap, h, g, az, dz, (C.Omega (n+1)).zero_add]

lemma triple (a : Fin 3 → Int) (e : Fin 3) : triLap1 a e = 3 * a e := by
  fin_cases e <;> simp [triLap1, triLap1Up, triLap1Down, triD0, triD0Adj, triD1, triD1Adj] <;> ring

end OMA.Aux_mo_420705

open OMA.S_mo_420705 OMA.Aux_mo_420705

theorem OMA.solution : type_of% @OMA.S_mo_420705.main := by
  constructor
  · intro C n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [(C.Omega n).inner_symm x]
      cases n with
      | zero => rw [hodgeLap, hodgeLap, revAdj, revAdj, (C.Omega 1).inner_symm]
      | succ k => rw [energy, energy, (C.Omega (k+2)).inner_symm, (C.Omega k).inner_symm]
    · intro x
      have e := C.adj 0 x (C.d 0 x)
      rw [hodgeLap, ← e]
      refine ⟨rfl, (C.Omega 1).inner_nonneg _, ?_⟩
      constructor
      · intro h
        rw [h, zi] at e
        exact ((C.Omega 1).inner_eq_zero_iff _).mp e
      · intro h
        rw [h, az]
    · intro x
      rw [(C.Omega (n+1)).inner_symm x, energy]
      exact ⟨rfl, add_nonneg ((C.Omega (n+2)).inner_nonneg _) ((C.Omega n).inner_nonneg _),
        kernel C n x⟩
    · intro a b h hh
      obtain ⟨u,v⟩ := (kernel C n h).mp hh
      rw [C.adj, aa, zi, C.adj, v, zi, revAdj, u, zi]
      exact ⟨rfl,rfl,rfl⟩
    · intro x
      rw [hodgeLap.eq_2, C.d_comp_d, az, (C.Omega (n+1)).zero_add]
      cases n with
      | zero => rfl
      | succ k => rw [hodgeLap, C.d_add, C.d_comp_d, (C.Omega (k+2)).add_zero]
    · intro y
      rw [hodgeLap.eq_2, C.dAdj_add, aa, (C.Omega n).zero_add]
      cases n with
      | zero => rfl
      | succ k => rw [hodgeLap, aa, dz, (C.Omega (k+1)).add_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, triple, ?_, ?_⟩
    · intro f
      simp [triD1, triD0]
    · intro f a
      simp [vec3Inner, triD0, triD0Adj]
      ring
    · intro a c
      unfold triD1 vec3Inner triD1Adj
      ring
    · intro f
      simp [triLap0, triD0Adj, triD0]
      grind
    · intro a
      simp [triLap1Up, triD1Adj, triD1, triLap1Down, triD0]
      grind
    · intro a
      simp only [funext_iff, triple]
      simp
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h
        exact one_ne_zero (congrFun h 0 : (1 : Int) = 0)
      · funext e
        fin_cases e <;> rfl
