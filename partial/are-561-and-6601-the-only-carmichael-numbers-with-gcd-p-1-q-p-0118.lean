import OMAStatements.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118
import Mathlib
-- ID: are-561-and-6601-the-only-carmichael-numbers-with-gcd-p-1-q-p-0118
-- UTC: 2026-12-23T21:05:54Z
-- SHA: d1dd9c315eae7470006228b139ed5b7a4b1b1490
-- Model: unknown
-- This handles all triples. Four or more prime factors remain open here.

open OMA.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118

set_option maxHeartbeats 4000000 in
theorem OMA.partial_1 (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c)
    (pa : (2*a+1).Prime) (pb : (2*b+1).Prime) (pc : (2*c+1).Prime)
    (d : a*b*c ∣ ((2*a+1)*(2*b+1)*(2*c+1)-1)/2) :
    (2*a+1)*(2*b+1)*(2*c+1) = 561 ∨ (2*a+1)*(2*b+1)*(2*c+1) = 6601 := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  rw [show (2*a+1)*(2*b+1)*(2*c+1) =
    2*(b*c*(4*a+2)+c*(2*a+1)+((2*a+1)*b+a))+1 by ring,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at d
  have dc : c ∣ (2*a+1)*b+a := by
    apply (Nat.dvd_add_iff_right (show c ∣ b*c*(4*a+2)+c*(2*a+1) by
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_right _ _))).mpr
    exact dvd_trans (dvd_mul_left _ _) d
  obtain ⟨e, he⟩ := dc
  have el : 0 < e := by nlinarith
  have eu : e ≤ 2*a+1 := by nlinarith
  rw [he, show b*c*(4*a+2)+c*(2*a+1)+c*e = c*(b*(4*a+2)+(2*a+1+e)) by ring,
    mul_comm (a*b) c] at d
  have dd := Nat.dvd_of_mul_dvd_mul_left hc d
  obtain ⟨f,hf⟩ := (Nat.dvd_add_iff_right (dvd_mul_right b (4*a+2))).mpr
    (dvd_trans (dvd_mul_left b a) dd)
  have fl : 0 < f := by nlinarith
  have fu : f < 4 := by nlinarith
  rw [hf, ← mul_add] at dd
  have da := Nat.dvd_of_mul_dvd_mul_left hb (show b*a ∣ b*(4*a+2+f) by rwa [mul_comm b a])
  rw [add_assoc] at da
  have au := Nat.le_of_dvd (by omega : 0 < 2+f)
    ((Nat.dvd_add_iff_right (dvd_mul_left a 4)).mpr da)
  have finite_check : ∀ i : Fin 6, ∀ j : Fin 12, ∀ k : Fin 4,
      let x := i.val
      let y := (2*x+1+j.val)/k.val
      let z := ((2*x+1)*y+x)/j.val
      0 < x → 0 < j.val → 0 < k.val → x < y → y < z →
      x ∣ 2+k.val → 2*x+1+j.val = y*k.val → (2*x+1)*y+x = z*j.val →
      x.Coprime y → x.Coprime z → y.Coprime z → (2*x+1).Prime → (2*y+1).Prime → (2*z+1).Prime →
      (2*x+1)*(2*y+1)*(2*z+1) = 561 ∨ (2*x+1)*(2*y+1)*(2*z+1) = 6601 := by
    decide +kernel
  have H := finite_check ⟨a, by omega⟩ ⟨e, by omega⟩ ⟨f, fu⟩
  dsimp only at H
  rw [show (2*a+1+e)/f = b by rw [hf, Nat.mul_div_cancel _ fl],
      show ((2*a+1)*b+a)/e = c by rw [he, Nat.mul_div_cancel _ el]] at H
  exact H ha el fl hab hbc ((Nat.dvd_add_iff_right (dvd_mul_left a 4)).mpr da) hf he ab ac bc pa pb pc

theorem OMA.partial_2 (n : ℕ) (hn : IsCarmichael n) (h3 : n.primeFactors.card = 3)
    (hg : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p-1) (q-1) = 2) :
    n = 561 ∨ n = 6601 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hs⟩ := Finset.card_eq_three.mp h3
  have sort : ∃ p q r : ℕ, p < q ∧ q < r ∧ n.primeFactors = {p,q,r} := by
    rw [hs]
    rcases lt_or_gt_of_ne hxy with h|h
    · by_cases h' : y < z
      · exact ⟨x,y,z,h,h',rfl⟩
      by_cases h'' : x < z
      · exact ⟨x,z,y,h'',by omega,by ext; simp; tauto⟩
      exact ⟨z,x,y,by omega,h,by ext; simp; tauto⟩
    · by_cases h' : x < z
      · exact ⟨y,x,z,h,h',by ext; simp; tauto⟩
      by_cases h'' : y < z
      · exact ⟨y,z,x,h'',by omega,by ext; simp; tauto⟩
      exact ⟨z,y,x,by omega,h,by ext; simp; tauto⟩
  obtain ⟨p,q,r,hpq,hqr,hs'⟩ := sort
  have hp : p ∈ n.primeFactors := by simp [hs']
  have hq : q ∈ n.primeFactors := by simp [hs']
  have hr : r ∈ n.primeFactors := by simp [hs']
  have prod := Nat.prod_primeFactors_of_squarefree hn.1
  rw [hs'] at prod
  simp [hpq.ne, hqr.ne, (hpq.trans hqr).ne, ← mul_assoc] at prod
  have info : ∀ t ∈ n.primeFactors, ∃ a : ℕ, t = 2*a+1 ∧ 0 < a ∧
      (2*a+1).Prime ∧ a ∣ (n-1)/2 := by
    intro t ht
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp ht
    have ne : t ≠ 2 := by
      intro eq
      rw [eq] at dv
      obtain ⟨u,hu⟩ := hn.2.1
      omega
    obtain ⟨a,eq⟩ := pr.odd_of_ne_two ne
    have h := hn.2.2.2.2 t ht
    rw [eq, Nat.add_sub_cancel] at h
    obtain ⟨v,hv⟩ := h
    exact ⟨a,eq,by have := pr.two_le; omega,eq ▸ pr,v,by rw [hv,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]⟩
  obtain ⟨a,rfl,ha,pa,da⟩ := info p hp
  obtain ⟨b,rfl,hb,pb,db⟩ := info q hq
  obtain ⟨c,rfl,hc,pc,dc⟩ := info r hr
  have cop : ∀ i j : ℕ, 2*i+1 ∈ n.primeFactors → 2*j+1 ∈ n.primeFactors →
      2*i+1 < 2*j+1 → i.Coprime j := by
    intro i j hi hj lt
    have e := hg _ hi _ hj lt.ne
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.gcd_mul_left] at e
    unfold Nat.Coprime
    omega
  have dab := (cop a b hp hq hpq).mul_dvd_of_dvd_of_dvd da db
  have d := ((cop a c hp hr (hpq.trans hqr)).mul_left (cop b c hq hr hqr)).mul_dvd_of_dvd_of_dvd dab dc
  rw [← prod] at d ⊢
  exact OMA.partial_1 a b c ha (by omega) (by omega) (cop a b hp hq hpq) (cop a c hp hr (hpq.trans hqr)) (cop b c hq hr hqr) pa pb pc d
