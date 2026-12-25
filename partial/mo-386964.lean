import OMAStatements.S_mo_386964
import Mathlib
-- ID: mo-386964
-- UTC: 2026-12-25T21:40:17Z
-- SHA: 98a53cfb2d6e39fb0ac8c589d58bceb0b0564244
-- Model: GPT-6
-- Smooth standardness forces a smooth equivariant contraction through
-- injections for positive time. An involution obstructing this is still needed.
open OMA.S_mo_386964 Set
open scoped ContDiff
theorem OMA.partial_1 {f : E → E} (hf : SmoothSelfMap f) (hs : SmoothlyStandard f) :
    ∃ H : ℝ × E → E, ContDiffOn ℝ ∞ H (Icc 0 1 ×ˢ disk) ∧
      (∀ x ∈ disk, H (1,x) = x) ∧ (∃ p ∈ disk, ∀ x ∈ disk, H (0,x) = p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (fun x => H (t,x)) disk disk ∧
        (∀ x ∈ disk, H (t,f x) = f (H (t,x))) ∧
        (t ≠ 0 → InjOn (fun x => H (t,x)) disk) := by
  obtain ⟨h,k,⟨mh,U,_,su,dh⟩,⟨mk,V,_,sv,dk⟩,⟨kh,hk⟩,eq⟩ := hs
  have z : (0 : E) ∈ disk := by simp [disk]
  have m (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ disk) :
      t • h x ∈ disk := by
    simpa only [disk, smul_zero, add_zero] using (convex_closedBall (0 : E) 1) (mh hx) z ht.1
      (sub_nonneg.mpr ht.2) (show t + (1-t) = 1 by ring)
  refine ⟨fun a => k (a.1 • h a.2), ?_, ?_, ⟨k 0,mk z,?_⟩, ?_⟩
  · exact dk.comp (contDiffOn_fst.smul (dh.comp contDiffOn_snd
      (fun a ha => su ha.2))) (fun a ha => sv (m a.1 ha.1 a.2 ha.2))
  · intro x hx
    simpa using kh hx
  · intro x _
    simp
  intro t ht
  refine ⟨fun x hx => mk (m t ht x hx), ?_, ?_⟩
  · intro x hx
    apply kh.injOn (mk (m t ht _ (hf.1 hx))) (hf.1 (mk (m t ht x hx)))
    rw [hk (m t ht _ (hf.1 hx)), eq _ (mk (m t ht x hx)), hk (m t ht x hx), eq x hx]
    ext i
    by_cases hi : i = 3 <;> simp [standard, hi]
  · intro hn x hx y hy he
    exact kh.injOn hx hy (smul_right_injective E hn
      (hk.injOn (m t ht x hx) (m t ht y hy) he))

#print axioms OMA.partial_1
