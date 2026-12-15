import OMAStatements.S_mo_242430
import Mathlib

-- Problem: mo-242430
-- Upstream: https://mathoverflow.net/questions/242430
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_242430
namespace OMA.Aux_mo_242430

lemma evAdd (P Q : List Int) (x : Int) :
    eval1 (polyAdd P Q) x = eval1 P x + eval1 Q x := by
  induction P generalizing Q with
  | nil => simp [polyAdd, eval1]
  | cons c P ih =>
    cases Q with
    | nil => simp [polyAdd, eval1]
    | cons d Q => rw [polyAdd, eval1, ih, eval1, eval1]; ring

lemma taylor (P : List Int) (x h : Int) :
    ∃ q : Int, eval1 P (x + h) = eval1 P x + h * eval1 (deriv1 P) x + h * h * q := by
  induction P with
  | nil => exact ⟨0, by simp [eval1, deriv1]⟩
  | cons c P ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨eval1 (deriv1 P) x + (x+h)*q, ?_⟩
    rw [eval1, hq, eval1, deriv1, evAdd, eval1]
    ring

lemma spec (P : List (List Int)) (a x : Int) :
    eval1 (specA P a) x = eval2 P a x := by
  induction P <;> simp_all [specA, eval1, eval2]

def D (P : List (List Int)) (a x : Int) := eval1 (deriv1 (specA P a)) x

lemma congrBoth (P : List (List Int)) {m a b x y : Int}
    (ha : m ∣ a-b) (hx : m ∣ x-y) :
    m ∣ eval2 P a x - eval2 P b y ∧ m ∣ D P a x - D P b y := by
  induction P with
  | nil => simp [D, specA, deriv1, eval1, eval2]
  | cons c P ih =>
    obtain ⟨q,hq⟩ := taylor c b (a-b)
    rw [show b+(a-b) = a by ring] at hq
    have hc : m ∣ eval1 c a - eval1 c b := by
      rw [hq, show eval1 c b + (a-b)*eval1 (deriv1 c) b + (a-b)*(a-b)*q - eval1 c b =
        (a-b)*(eval1 (deriv1 c) b + (a-b)*q) by ring]
      exact dvd_mul_of_dvd_left ha _
    have dr (z t : Int) : D (c::P) z t = eval2 P z t + t * D P z t := by
      unfold D
      rw [show specA (c::P) z = eval1 c z :: specA P z from rfl, deriv1, evAdd, spec, eval1, zero_add]
    have combine {a₁ a₂ b₁ b₂ : Int} (h : m ∣ a₁-a₂) (g : m ∣ b₁-b₂) :
        m ∣ (a₁+x*b₁)-(a₂+y*b₂) := by
      rw [show (a₁+x*b₁)-(a₂+y*b₂) = (a₁-a₂)+((x-y)*b₁+y*(b₁-b₂)) by ring]
      exact dvd_add h (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right g _))
    rw [eval2, eval2, dr, dr]
    exact ⟨combine hc ih.1, combine ih.1 ih.2⟩

lemma ip (p : Int) (n : Nat) : intPow p n = p^n := by
  induction n <;> simp_all [intPow, pow_succ']

end OMA.Aux_mo_242430
open OMA.Aux_mo_242430

theorem OMA.solution : type_of% @OMA.S_mo_242430.main := by
  refine ⟨taylor, ?_, ?_⟩
  · simp only [ip]
    intro P p b y u w e hp hb hd hw a ha
    have lin (k : Nat) (x t : Int) (hx : p^(e+1) ∣ x-y) :
        ∃ r : Int, eval2 P a (x+p^(e+1+k)*t) =
          eval2 P a x + p^(2*e+1+k)*(t*u+p*r) := by
      obtain ⟨d,hd'⟩ := (congrBoth P (dvd_trans (pow_dvd_pow p
        (show e+1 ≤ 2*e+1 by omega)) ha) hx).2
      change D P b y = _ at hd
      rw [hd] at hd'
      obtain ⟨q,hq⟩ := taylor (specA P a) x (p^(e+1+k)*t)
      rw [spec, spec, show eval1 (deriv1 (specA P a)) x = p^e*u+p^(e+1)*d from
        sub_eq_iff_eq_add'.mp hd'] at hq
      refine ⟨t*d+p^k*t^2*q, ?_⟩
      rw [hq]
      simp only [pow_add, pow_one, two_mul]
      ring
    obtain ⟨v,hv⟩ := hw
    have step (k : Nat) (x : Int) (hx : p^(e+1) ∣ x-y)
        (h : p^(2*e+1+k) ∣ eval2 P a x) :
        ∃ z : Int, p^(e+1+k) ∣ z-x ∧ p^(2*e+1+(k+1)) ∣ eval2 P a z := by
      obtain ⟨c,hc⟩ := h
      obtain ⟨r,hr⟩ := lin k x (-c*w) hx
      refine ⟨_, ⟨-c*w, add_sub_cancel_left x _⟩, ?_⟩
      rw [hr, hc, ← add_assoc, pow_succ]
      use r-c*v
      linear_combination -p^(2*e+1+k)*c*hv
    refine ⟨step, ?_, ?_⟩
    · intro k
      induction k with
      | zero =>
        refine ⟨y, by simp, ?_⟩
        simpa [hb] using (congrBoth P ha (show p^(2*e+1) ∣ y-y by simp)).1
      | succ k ih =>
        obtain ⟨x,hx,h⟩ := ih
        obtain ⟨z,hz,h'⟩ := step k x hx h
        exact ⟨z, by simpa using dvd_add (dvd_trans (pow_dvd_pow p
          (show e+1 ≤ e+1+k by omega)) hz) hx, h'⟩
    · intro k x z hx hz
      induction k with
      | zero => intro _ _; simpa using dvd_sub hx hz
      | succ k ih =>
        intro h g
        rw [← add_assoc, pow_succ] at h g
        obtain ⟨t,ht⟩ := ih (dvd_of_mul_right_dvd h) (dvd_of_mul_right_dvd g)
        obtain ⟨r,hr⟩ := lin k z t hz
        rw [← ht, add_sub_cancel] at hr
        have hsub := dvd_sub h g
        rw [hr, add_sub_cancel_left] at hsub
        have hn : p^(2*e+1+k) ≠ 0 := pow_ne_zero _ (by omega)
        obtain ⟨s,hs⟩ := (mul_dvd_mul_iff_left hn).mp hsub
        rw [ht, ← add_assoc, pow_succ]
        use (s-r)*w-t*v
        linear_combination p^(e+1+k)*w*hs - p^(e+1+k)*t*hv
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro x h
    norm_num [intPow, sqCoverPoly, eval2, eval1] at h
    obtain ⟨q,hq⟩ := h
    have h4 := Int.emod_add_mul_ediv x 4
    have ha := Int.emod_nonneg x (by decide : (4 : Int) ≠ 0)
    have hb := Int.emod_lt_of_pos x (by decide : (0 : Int) < 4)
    have he : x = x%4+4*(x/4) := h4.symm
    rw [he] at hq
    generalize x/4 = t at hq
    interval_cases x%4 <;> ring_nf at hq <;> omega
