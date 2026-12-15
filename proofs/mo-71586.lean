import OMAStatements.S_mo_71586
import Mathlib

-- Problem: mo-71586
-- Upstream: https://mathoverflow.net/questions/71586
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_71586
namespace OMA.Aux_mo_71586

theorem unique {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [CommRing k]
    {H : FinHopfAlg ι k} {l r : ι → k} (L : IsLeftHaar H l) (R : IsRightHaar H r) :
    l = r := by
  funext a
  calc
    l a = ∑ c, (∑ b, H.comul a b c * l b) * r c := by
      simp_rw [L.2, mul_assoc, ← Finset.mul_sum, R.1, mul_one]
    _ = ∑ b, (∑ c, H.comul a b c * r c) * l b := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => mul_right_comm _ _ _
    _ = r a := by simp_rw [R.2, mul_assoc, ← Finset.mul_sum, L.1, mul_one]

def dual (k : Type) [CommRing k] (h2 : (2 : k) = 0) :
    Coquasitriangular (dualNumbersHopf k h2) where
  r a b := if a = 0 ∧ b = 0 then 1 else 0
  rInv a b := if a = 0 ∧ b = 0 then 1 else 0
  conv_right_inv a b := by
    fin_cases a <;> fin_cases b <;> simp [dualNumbersHopf, Fin.sum_univ_two]
  conv_left_inv a b := by
    fin_cases a <;> fin_cases b <;> simp [dualNumbersHopf, Fin.sum_univ_two]
  braided_comm a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [dualNumbersHopf, Fin.sum_univ_two]
  hexagon_left a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [dualNumbersHopf]
  hexagon_right a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [dualNumbersHopf]

variable (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k]

theorem haar : IsHaar (groupHopfAlg G k) (groupHaar G k) := by
  constructor <;> constructor
  · simp [groupHopfAlg, groupHaar]
  · intro a c
    by_cases h : a = 1 <;> simp [groupHopfAlg, groupHaar, ite_and, h]; grind
  · simp [groupHopfAlg, groupHaar]
  · intro a b
    by_cases h : a = 1 <;> simp [groupHopfAlg, groupHaar, ite_and, h]; grind

theorem collapse (a b : G) (f g : G → G → k) :
    (∑ i, ∑ j, ∑ u, ∑ v, (groupHopfAlg G k).comul a i j *
      (groupHopfAlg G k).comul b u v * f i u * g j v) = f a b * g a b := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
        · simp [groupHopfAlg]
        · intro v _ h; simp [groupHopfAlg, h]
      · intro u _ h; simp [groupHopfAlg, h]
    · intro j _ h; simp [groupHopfAlg, h]
  · intro i _ h; simp [groupHopfAlg, h]

def form (comm : ∀ a b : G, a * b = b * a) (f : G → G → k)
    (inv : ∀ a b, f a b * f a b = 1)
    (left : ∀ a b c, f (a*b) c = f a c * f b c)
    (right : ∀ a b c, f a (b*c) = f a c * f a b) :
    Coquasitriangular (groupHopfAlg G k) where
  r := f
  rInv := f
  conv_right_inv a b := by
    simp [groupHopfAlg, ite_and, ite_mul, mul_ite, inv]
  conv_left_inv a b := by
    simp [groupHopfAlg, ite_and, ite_mul, mul_ite, inv]
  braided_comm a b c := by
    rw [collapse G k a b f (fun i j => (groupHopfAlg G k).mul i j c),
      collapse G k a b (fun i j => (groupHopfAlg G k).mul j i c) f]
    simp [groupHopfAlg, comm a b, mul_comm]
  hexagon_left a b c := by
    simp [groupHopfAlg, ite_and, ite_mul, left]
  hexagon_right a b c := by
    simp [groupHopfAlg, ite_and, ite_mul, right]

theorem ab [Nontrivial k] :
    Nonempty (Coquasitriangular (groupHopfAlg G k)) ↔ ∀ a b : G, a*b = b*a := by
  constructor
  · rintro ⟨C⟩ a b
    by_contra h
    have e := C.braided_comm a b (a*b)
    have i := C.conv_right_inv a b
    rw [collapse G k a b C.r (fun i j => (groupHopfAlg G k).mul i j (a*b)),
      collapse G k a b (fun i j => (groupHopfAlg G k).mul j i (a*b)) C.r] at e
    simp [groupHopfAlg, Ne.symm h] at e
    simp [groupHopfAlg, ite_and, ite_mul, mul_ite, e] at i
  · exact fun h => ⟨form G k h (fun _ _ => 1) (by simp) (by simp) (by simp)⟩

abbrev P := Equiv.Perm (Fin 2)
def s : P := Equiv.swap 0 1

theorem casesP (a : P) : a = 1 ∨ a = s := by
  have ne : (1 : P) ≠ s := fun h => absurd (congrArg (fun p : P => p 0) h) (by decide)
  have e : ({1, s} : Finset P) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [ne, P, Fintype.card_perm]
  have h : a ∈ ({1, s} : Finset P) := e.symm ▸ Finset.mem_univ a
  simpa using h

theorem commP : ∀ a b : P, a*b = b*a := by
  intro a b
  rcases casesP a with rfl | rfl <;> rcases casesP b with rfl | rfl <;> simp

theorem one_ne_s : (1 : P) ≠ s := fun h => absurd (congrArg (fun p : P => p 0) h) (by decide)


def signForm : Coquasitriangular (groupHopfAlg P ℚ) :=
  form P ℚ commP (fun a b => if a = s ∧ b = s then -1 else 1)
    (by intros; split <;> norm_num)
    (by
      intro a b c
      rcases casesP a with rfl | rfl <;> rcases casesP b with rfl | rfl <;>
        rcases casesP c with rfl | rfl <;> simp [one_ne_s, Ne.symm one_ne_s])
    (by
      intro a b c
      rcases casesP a with rfl | rfl <;> rcases casesP b with rfl | rfl <;>
        rcases casesP c with rfl | rfl <;> simp [one_ne_s, Ne.symm one_ne_s])

end OMA.Aux_mo_71586
open OMA.Aux_mo_71586

theorem OMA.solution : type_of% @OMA.S_mo_71586.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨haar _ _, ?_⟩, ?_⟩
  · intro ι _ _ k _ H l r
    exact fun L R => unique L R
  · intro k _ _ h2
    refine ⟨⟨dual k h2⟩, ?_⟩
    rintro ⟨h, n, l⟩
    have e := l 1 1
    simp [dualNumbersHopf] at n
    simp [dualNumbersHopf, n] at e
  · intro G _ _ _ k _
    exact ⟨haar G k, fun _ h => unique h.1 (haar G k).2⟩
  · intro G _ _ _ x hx
    have ex : ∃ a : G, x a ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨a, ha⟩ := ex
    simp only [evalFun, groupHaar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simp [mulVec, groupHopfAlg, groupStar, mul_ite, mul_eq_one_iff_inv_eq]
    apply Finset.sum_pos'
    · intro i _
      exact mul_self_nonneg _
    · exact ⟨a⁻¹, Finset.mem_univ _, mul_self_pos.mpr (by simpa using ha)⟩
  · intro G _ _ _ k _ _
    exact ab G k
  · constructor
    intro C
    have e := (ab _ ℚ).mp ⟨C⟩ (Equiv.swap 0 1) (Equiv.swap 1 2)
    exact absurd (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) e) (by decide)
  · refine ⟨form P ℚ commP (fun _ _ => 1) (by simp) (by simp) (by simp),
      signForm, ?_, fun _ h => unique h.1 (haar P ℚ).2⟩
    intro h
    have e := congrFun (congrFun h s) s
    norm_num [form, signForm] at e
