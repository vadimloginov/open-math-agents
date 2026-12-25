import OMAStatements.S_mo_67594
import Mathlib
-- ID: mo-67594
-- UTC: 2026-12-25T12:53:10Z
-- SHA: 231829300ece440e91171d487a194935ed6ab85e
-- Model: GPT-6

open OMA.S_mo_67594

-- Obstruction for component-count kernels. A and C represent an adjacent
-- and the opposite pairing with n extra circles. The negative block has
-- a sign for each adjacent pairing and zero for the opposite pairing.
-- This leaves unrestricted link invariants open. The gluing formulas
-- are hypotheses, not a classification of diagrams modulo Move.
theorem OMA.partial_1 (I : D 0 0 → ℂ) (A C : ℕ → T)
    (w : ℕ → ℂ) (n : T → ℕ) (s : T → ℂ)
    (aa : ∀ i j, block I 1 (A i) (A j) = w (i+j+1) + w (i+j))
    (ac : ∀ i j, block I 1 (A i) (C j) = 2 * w (i+j))
    (ca : ∀ i j, block I 1 (C i) (A j) = 2 * w (i+j))
    (cc : ∀ i j, block I 1 (C i) (C j) = 2 * w (i+j+1))
    (neg : ∀ a b, block I (-1) a b = s a * s b *
      (w (n a+n b+1) - w (n a+n b))) :
    ¬ (rankTwo (block I 1) ∧ rankTwo (block I (-1))) := by
  rintro ⟨⟨⟨f,g,h,k,H⟩,_⟩,_,x,y,u,v,ne⟩
  let d := fun i j : ℕ => w (i+j+1) - w (i+j)
  have nz : d (n x) (n u) * d (n y) (n v) -
      d (n x) (n v) * d (n y) (n u) ≠ 0 := by
    intro e
    apply ne
    simp only [neg]
    unfold d at e
    linear_combination s x * s y * s u * s v * e
  have row (i j) : (f (A i) - f (C i)) * g (A j) +
      (h (A i) - h (C i)) * k (A j) = d i j := by
    unfold d
    have e := aa i j
    have t := ca i j
    rw [H] at e t
    linear_combination e - t
  have zero (i j) : (f (A i) - f (C i)) * (2*g (A j)+g (C j)) +
      (h (A i) - h (C i)) * (2*k (A j)+k (C j)) = 0 := by
    have e := ac i j
    have t := cc i j
    rw [H] at e t
    have r := row i j
    unfold d at r
    linear_combination 2*r + e - t
  have recu (j : ℕ) : w (j+1) = -2 * w j := by
    have det : (f (A (n x)) - f (C (n x))) * (h (A (n y)) - h (C (n y))) -
        (f (A (n y)) - f (C (n y))) * (h (A (n x)) - h (C (n x))) ≠ 0 := by
      intro e
      apply nz
      simp only [← row]
      linear_combination (g (A (n u))*k (A (n v))-g (A (n v))*k (A (n u))) * e
    have eq := zero (n x) j
    have et := zero (n y) j
    have aux (a b c d' p q : ℂ) (hd : a*d'-c*b ≠ 0)
        (hp : a*p+b*q=0) (hq : c*p+d'*q=0) : p=0 ∧ q=0 := by
      constructor
      · apply (mul_eq_zero.mp (show (a*d'-c*b)*p=0 by linear_combination d'*hp-b*hq)).resolve_left hd
      · apply (mul_eq_zero.mp (show (a*d'-c*b)*q=0 by linear_combination a*hq-c*hp)).resolve_left hd
    obtain ⟨p,q⟩ := aux _ _ _ _ _ _ det eq et
    have e := ca 0 j
    have t := cc 0 j
    simp only [H, zero_add] at e t
    linear_combination (f (C 0)*p + h (C 0)*q - 2*e - t) / 2
  have formula (i j : ℕ) : d i j = -3 * ((-2 : ℂ)^j * w i) := by
    have power : w (i+j) = (-2 : ℂ)^j * w i := by
      induction j with
      | zero => simp
      | succ j ih => rw [← Nat.add_assoc, recu, ih, pow_succ]; ring
    unfold d
    rw [recu, power]
    ring
  apply nz
  simp only [formula]
  ring
