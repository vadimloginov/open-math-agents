import OMAStatements.S_mo_404710
import Mathlib

-- Problem: mo-404710
-- Upstream: https://mathoverflow.net/questions/404710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux404710
open OMA.S_mo_404710

theorem ratio (N1 D1 N2 D2 N3 D3 : ℝ) (h1 : D1 ≠ 0) (h2 : D2 ≠ 0) (h3 : D3 ≠ 0)
    (hE : (N1 ^ 2 - D1 ^ 2) * (N2 ^ 2 - D2 ^ 2) * (N3 ^ 2 - D3 ^ 2)
      + 8 * N1 * N2 * N3 * D1 * D2 * D3 = 0) :
    ((-N1 / D1) ^ 2 - 1) * ((-N2 / D2) ^ 2 - 1) * ((-N3 / D3) ^ 2 - 1)
      = 8 * (-N1 / D1) * (-N2 / D2) * (-N3 / D3) := by
  field_simp
  linear_combination hE

set_option maxHeartbeats 4000000 in
theorem polyE (p q r : ℝ) (h : (p ^ 2 - 1) * (q ^ 2 - 1) * (r ^ 2 - 1) = 8 * p * q * r) :
    ((Nn p q r) ^ 2 - (Dd p q r) ^ 2) * ((Nn q r p) ^ 2 - (Dd q r p) ^ 2)
        * ((Nn r p q) ^ 2 - (Dd r p q) ^ 2)
      + 8 * Nn p q r * Nn q r p * Nn r p q * Dd p q r * Dd q r p * Dd r p q = 0 := by
  unfold Nn Dd
  linear_combination (8*(p*q*r^2 - p*q - p*r^2 + p - q*r^2 + 2*q*r - q + r^2 + 2*r + 1)*(p*q*r^2 - 2*p*q*r + p*q + p*r^2 + 2*p*r + p - q*r^2 + q - r^2 + 1)*(p*q^2*r - p*q^2 + 2*p*q - p*r - p - q^2*r + q^2 + 2*q + r + 1)*(p*q^2*r - p*q^2 - 2*p*q*r + p*r + p + q^2*r - q^2 + 2*q*r + r + 1)*(p^2*q*r - p^2*q - p^2*r + p^2 + 2*p*r + 2*p - q*r + q - r + 1)*(p^2*q*r + p^2*q - p^2*r - p^2 - 2*p*q*r + 2*p*q + q*r + q + r + 1)) * h

theorem F_eq (x y z p : ℝ) (h : Dd x y z ≠ 0) (k : Nn x y z + p * Dd x y z = 0) :
    F x y z = p := by
  unfold F
  rw [div_eq_iff h]
  linear_combination -k

theorem gen (n1 d1 n2 d2 n3 d3 p : ℝ) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0)
    (hP : (-n2 - d2) * (d1*d2*d3^2 - n1*d2*d3^2 - n2*d1*d3^2 + n1*n2*d3^2 + 2*n1*n3*d2*d3
        + 2*n1*n2*n3*d3 - n3^2*d1*d2 - n1*n3^2*d2 + n2*n3^2*d1 + n1*n2*n3^2)
      + p * ((d2 - n2) * (d1*d2*d3^2 - n1*d2*d3^2 + n2*d1*d3^2 - n1*n2*d3^2 - 2*n3*d1*d2*d3
        + 2*n2*n3*d1*d3 + n3^2*d1*d2 + n1*n3^2*d2 + n2*n3^2*d1 + n1*n2*n3^2)) = 0) :
    Nn (-n1 / d1) (-n2 / d2) (-n3 / d3) + p * Dd (-n1 / d1) (-n2 / d2) (-n3 / d3) = 0 := by
  unfold Nn Dd
  field_simp
  linear_combination hP

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem polyP (p q r n1 d1 n2 d2 n3 d3 : ℝ) (e1 : n1 = Nn p q r) (f1 : d1 = Dd p q r)
    (e2 : n2 = Nn q r p) (f2 : d2 = Dd q r p) (e3 : n3 = Nn r p q) (f3 : d3 = Dd r p q) :
    (-n2 - d2) * (d1*d2*d3^2 - n1*d2*d3^2 - n2*d1*d3^2 + n1*n2*d3^2 + 2*n1*n3*d2*d3
        + 2*n1*n2*n3*d3 - n3^2*d1*d2 - n1*n3^2*d2 + n2*n3^2*d1 + n1*n2*n3^2)
      + p * ((d2 - n2) * (d1*d2*d3^2 - n1*d2*d3^2 + n2*d1*d3^2 - n1*n2*d3^2 - 2*n3*d1*d2*d3
        + 2*n2*n3*d1*d3 + n3^2*d1*d2 + n1*n3^2*d2 + n2*n3^2*d1 + n1*n2*n3^2)) = 0 := by
  unfold Nn at e1 e2 e3
  unfold Dd at f1 f2 f3
  subst e1 f1 e2 f2 e3 f3
  ring

theorem inv (p q r : ℝ) (h1 : Dd p q r ≠ 0) (h2 : Dd q r p ≠ 0) (h3 : Dd r p q ≠ 0)
    (h : Dd (F p q r) (F q r p) (F r p q) ≠ 0) :
    F (F p q r) (F q r p) (F r p q) = p :=
  F_eq _ _ _ _ h (gen _ _ _ _ _ _ _ h1 h2 h3 (polyP p q r _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl))

end OMA.Aux404710

theorem OMA.solution : type_of% @OMA.S_mo_404710.main := by
  intro p q r h1 h2 h3
  refine ⟨fun h => ?_, fun k1 k2 k3 => ⟨?_, ?_, ?_⟩⟩
  · unfold OMA.S_mo_404710.F
    exact OMA.Aux404710.ratio _ _ _ _ _ _ h1 h2 h3 (OMA.Aux404710.polyE p q r h)
  · exact OMA.Aux404710.inv p q r h1 h2 h3 k1
  · exact OMA.Aux404710.inv q r p h2 h3 h1 k2
  · exact OMA.Aux404710.inv r p q h3 h1 h2 k3
