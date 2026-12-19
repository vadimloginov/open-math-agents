import OMAStatements.S_mo_262958
import Mathlib

-- Problem: mo-262958
-- Upstream: https://mathoverflow.net/questions/262958
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H262958
open OMA.S_mo_262958

theorem sLe {ι : Type} (s : Finset ι) (f h : ι → ℝ) (H : ∀ i, f i ≤ h i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, h i := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact add_le_add (H a) ih

theorem sComm {α β : Type} (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_insert ha]

theorem gapL {m n : ℕ} (q : Vec n) (c p : Assignment m n) :
    coarse q c (mass q p) - full q c p =
      ∑ j, q j * ∑ i, p j i * (meanCost q c i - c j i) := by
  simp only [coarse, full, mass, Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [sComm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

theorem totSub {g : ℕ} (w f h : Vec g) : total w f - total w h = total w (fun b => f b - h b) := by
  simp only [total, mul_sub, Finset.sum_sub_distrib]

theorem totLe {g : ℕ} (w f h : Vec g) (hw : ∀ b, 0 ≤ w b) (hf : ∀ b, f b ≤ h b) :
    total w f ≤ total w h :=
  sLe _ _ _ fun b => mul_le_mul_of_nonneg_left (hf b) (hw b)

theorem gapBound {m n : ℕ} (q : Vec n) (c p : Assignment m n) (e : Vec n) (hq : law q)
    (hp : ∀ j, law (p j)) (he : ∀ j i, meanCost q c i - c j i ≤ e j) :
    coarse q c (mass q p) - full q c p ≤ ∑ j, q j * e j := by
  rw [gapL]
  refine sLe _ _ _ fun j => mul_le_mul_of_nonneg_left ?_ (hq.1 j)
  calc ∑ i, p j i * (meanCost q c i - c j i) ≤ ∑ i, p j i * e j :=
        sLe _ _ _ fun i => mul_le_mul_of_nonneg_left (he j i) ((hp j).1 i)
    _ = e j := by rw [← Finset.sum_mul, (hp j).2, one_mul]

theorem dualL {m n : ℕ} (q : Vec n) (c p : Assignment m n) (a : Vec m) (v : Vec n)
    (hq : law q) (hp : ∀ j, law (p j)) (h : ∀ j i, a i + v j ≤ c j i) :
    (∑ i, mass q p i * a i) + ∑ j, q j * v j ≤ full q c p := by
  have e1 : (∑ i, mass q p i * a i) + ∑ j, q j * v j = ∑ j, q j * ∑ i, p j i * (a i + v j) := by
    simp only [mass, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [sComm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, (hp j).2, one_mul]
  rw [e1]
  exact sLe _ _ _ fun j => mul_le_mul_of_nonneg_left
    (sLe _ _ _ fun i => mul_le_mul_of_nonneg_left (h j i) ((hp j).1 i)) (hq.1 j)

theorem dualTot {m n g : ℕ} (w : Vec g) (q : Fin g → Vec n) (c p : Fin g → Assignment m n)
    (a : Vec m) (v : Fin g → Vec n) (hw : ∀ b, 0 ≤ w b) (hq : ∀ b, law (q b))
    (hp : ∀ b j, law (p b j)) (h : ∀ b j i, a i + v b j ≤ c b j i) :
    (∑ i, supply w q p i * a i) + total w (fun b => ∑ j, q b j * v b j) ≤ planCost w q c p := by
  have e1 : (∑ i, supply w q p i * a i) + total w (fun b => ∑ j, q b j * v b j) =
      total w (fun b => (∑ i, mass (q b) (p b) i * a i) + ∑ j, q b j * v b j) := by
    simp only [supply, total, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [sComm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [e1]
  exact totLe _ _ _ hw fun b => dualL _ _ _ _ _ (hq b) (hp b) (h b)

end OMA.H262958

open OMA.S_mo_262958 OMA.H262958 in
theorem OMA.solution : type_of% @OMA.S_mo_262958.main := by
  intro m n g w q c p hw hq hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    refine ⟨fun i => ?_, ?_⟩
    · have := sLe Finset.univ (fun _ => (0:ℝ)) (fun j => q b j * p b j i)
        fun j => mul_nonneg ((hq b).1 j) ((hp b j).1 i)
      simpa [mass] using this
    · show ∑ i, ∑ j, q b j * p b j i = 1
      rw [sComm]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hq b).2
      rw [← Finset.mul_sum, (hp b j).2, mul_one]
  · intro b u
    constructor
    · simp only [full, coarse, meanCost, Finset.mul_sum]
      rw [sComm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    · funext i
      show ∑ j, q b j * u i = u i
      rw [← Finset.sum_mul, (hq b).2, one_mul]
  · intro e he
    rw [planCost, totSub]
    exact totLe _ _ _ hw fun b => gapBound _ _ _ _ (hq b) (hp b) (he b)
  · intro a v h
    exact dualTot w q c p a v hw hq hp h
  · intro e pick he
    intro r
    rw [planCost, totSub]
    congr 1
    funext b
    rw [gapL]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Finset.sum_eq_single (pick b j)]
    · simp [r, he b j]
    · intro i _ hi; simp [r, Ne.symm hi]
    · simp
  · intro a u v hu hv hex hp' r hr hs
    have hb : ∀ b, u b ≤ ∑ j, q b j * v b j := by
      intro b
      obtain ⟨i, hi⟩ := hex b
      have h1 := hu b i
      have : meanCost (q b) (c b) i = a i + ∑ j, q b j * v b j := by
        simp only [meanCost, hi, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hq b).2, one_mul]
      rw [this] at h1
      exact le_of_add_le_add_left h1
    have h2 := dualTot w q c r a v hw hq hr hv
    have h3 := totLe w u _ hw hb
    rw [hs] at h2
    rw [hp']
    exact le_trans (add_le_add le_rfl h3) h2
  · intro H hH
    rw [planCost, totSub]
    refine totLe _ _ _ hw fun b => gapBound _ _ _ _ (hq b) (hp b) fun j i => ?_
    have : meanCost (q b) (c b) i - c b j i = ∑ k, q b k * (c b k i - c b j i) := by
      simp only [meanCost, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hq b).2, one_mul]
    rw [this]
    exact sLe _ _ _ fun k => mul_le_mul_of_nonneg_left (hH b j k i) ((hq b).1 k)
