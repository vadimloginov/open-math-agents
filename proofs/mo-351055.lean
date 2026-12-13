import OMAStatements.S_mo_351055
import Mathlib

-- Problem: mo-351055
-- Upstream: https://mathoverflow.net/questions/351055
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_351055.main := by
  have amap : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (φ : M → N),
      (∀ u v, φ (u + v) = φ u + φ v) →
      φ 0 = 0 ∧ (∀ a b, φ (a - b) = φ a - φ b) ∧ (∀ a, φ (-a) = -φ a) := by
    intro M N _ _ φ hφ
    exact ⟨map_zero (AddMonoidHom.mk' φ hφ), map_sub (AddMonoidHom.mk' φ hφ),
      map_neg (AddMonoidHom.mk' φ hφ)⟩
  have cSymm : ∀ {M : Type} [AddCommGroup M] (m : M → M), (∀ u v, m (u + v) = m u + m v) →
      ∀ a b, OMA.S_mo_351055.Cohomologous m a b → OMA.S_mo_351055.Cohomologous m b a := by
    intro M _ m hm a b hab
    obtain ⟨h, eh⟩ := hab
    refine Exists.intro (-h) ?_
    rw [(amap m hm).2.2, ← eh, neg_sub]
  have cTrans : ∀ {M : Type} [AddCommGroup M] (m : M → M), (∀ u v, m (u + v) = m u + m v) →
      ∀ a b c, OMA.S_mo_351055.Cohomologous m a b → OMA.S_mo_351055.Cohomologous m b c →
        OMA.S_mo_351055.Cohomologous m a c := by
    intro M _ m hm a b c hab hbc
    obtain ⟨h1, e1⟩ := hab
    obtain ⟨h2, e2⟩ := hbc
    refine Exists.intro (h1 + h2) ?_
    rw [hm, ← e1, ← e2, sub_add_sub_cancel]
  have cMap : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (m : M → M) (n : N → N)
      (φ : M → N), (∀ u v, φ (u + v) = φ u + φ v) → (∀ u, n (φ u) = φ (m u)) →
      ∀ a b, OMA.S_mo_351055.Cohomologous m a b →
        OMA.S_mo_351055.Cohomologous n (φ a) (φ b) := by
    intro M N _ _ m n φ hφ hc a b hab
    obtain ⟨h, eh⟩ := hab
    refine Exists.intro (φ h) ?_
    rw [hc, ← eh, (amap φ hφ).2.1]
  intro R ObA ObB _ HomA HomB _ _ _ _ m1A m2A m3A σA eA m1B m2B m3B σB eB F0 F1 F2 G0 G1 G2 Φ Ψ
    hA hB hF hG hAdj
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hA
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := hB
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hAdj
  have tA : ∀ X Y (a b c : HomA X Y), OMA.S_mo_351055.Cohomologous (m1A X Y) a b →
      OMA.S_mo_351055.Cohomologous (m1A X Y) b c →
        OMA.S_mo_351055.Cohomologous (m1A X Y) a c :=
    fun X Y => cTrans (m1A X Y) (a1 X Y)
  have sA : ∀ X Y (a b : HomA X Y), OMA.S_mo_351055.Cohomologous (m1A X Y) a b →
      OMA.S_mo_351055.Cohomologous (m1A X Y) b a :=
    fun X Y => cSymm (m1A X Y) (a1 X Y)
  have tB : ∀ X Y (a b c : HomB X Y), OMA.S_mo_351055.Cohomologous (m1B X Y) a b →
      OMA.S_mo_351055.Cohomologous (m1B X Y) b c →
        OMA.S_mo_351055.Cohomologous (m1B X Y) a c :=
    fun X Y => cTrans (m1B X Y) (b1 X Y)
  have sB : ∀ X Y (a b : HomB X Y), OMA.S_mo_351055.Cohomologous (m1B X Y) a b →
      OMA.S_mo_351055.Cohomologous (m1B X Y) b a :=
    fun X Y => cSymm (m1B X Y) (b1 X Y)
  have mΦ : ∀ X Y (a b : HomB (F0 X) Y), OMA.S_mo_351055.Cohomologous (m1B (F0 X) Y) a b →
      OMA.S_mo_351055.Cohomologous (m1A X (G0 Y)) (Φ X Y a) (Φ X Y b) :=
    fun X Y => cMap (m1B (F0 X) Y) (m1A X (G0 Y)) (Φ X Y) (p1 X Y) (p2 X Y)
  have mΨ : ∀ X Y (a b : HomA X (G0 Y)), OMA.S_mo_351055.Cohomologous (m1A X (G0 Y)) a b →
      OMA.S_mo_351055.Cohomologous (m1B (F0 X) Y) (Ψ X Y a) (Ψ X Y b) :=
    fun X Y => cMap (m1A X (G0 Y)) (m1B (F0 X) Y) (Ψ X Y) (p3 X Y) (p4 X Y)
  have m2A0l : ∀ X Y Z (f : HomA X Y), m2A X Y Z 0 f = 0 := fun X Y Z f =>
    (amap (fun g => m2A X Y Z g f) (fun u v => a3 X Y Z u v f)).1
  have m2A0r : ∀ X Y Z (g : HomA Y Z), m2A X Y Z g 0 = 0 := fun X Y Z g =>
    (amap (m2A X Y Z g) (fun u v => a4 X Y Z g u v)).1
  have m2Asl : ∀ X Y Z (g g' : HomA Y Z) (f : HomA X Y),
      m2A X Y Z (g - g') f = m2A X Y Z g f - m2A X Y Z g' f := fun X Y Z g g' f =>
    (amap (fun g => m2A X Y Z g f) (fun u v => a3 X Y Z u v f)).2.1 g g'
  have m2Asr : ∀ X Y Z (g : HomA Y Z) (f f' : HomA X Y),
      m2A X Y Z g (f - f') = m2A X Y Z g f - m2A X Y Z g f' := fun X Y Z g f f' =>
    (amap (m2A X Y Z g) (fun u v => a4 X Y Z g u v)).2.1 f f'
  have F10 : ∀ X Y, F1 X Y 0 = 0 := fun X Y => (amap (F1 X Y) (f1 X Y)).1
  have G10 : ∀ X Y, G1 X Y 0 = 0 := fun X Y => (amap (G1 X Y) (g1 X Y)).1
  have Φ0 : ∀ X Y, Φ X Y 0 = 0 := fun X Y => (amap (Φ X Y) (p1 X Y)).1
  have Ψ0 : ∀ X Y, Ψ X Y 0 = 0 := fun X Y => (amap (Ψ X Y) (p3 X Y)).1
  have F1c : ∀ X Y (f : HomA X Y), m1A X Y f = 0 → m1B (F0 X) (F0 Y) (F1 X Y f) = 0 := by
    intro X Y f hf
    rw [f2, hf, F10]
  have G1c : ∀ X Y (g : HomB X Y), m1B X Y g = 0 → m1A (G0 X) (G0 Y) (G1 X Y g) = 0 := by
    intro X Y g hg
    rw [g2, hg, G10]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun X Y f hf => F1c X Y f hf, ?_, ?_⟩, ?_⟩
  · intro X Y Z g f hg hf
    have hg0 : m1A Y Z g = 0 := hg
    have hf0 : m1A X Y f = 0 := hf
    show m1A X Z (m2A X Y Z g f) = 0
    rw [a5, hg0, hf0, m2A0l, m2A0r, add_zero]
  · intro X Y Z g g' f f' hg hf' hgg hff
    have hg0 : m1A Y Z g = 0 := hg
    have hf0 : m1A X Y f' = 0 := hf'
    obtain ⟨a, ea⟩ := hgg
    obtain ⟨b, eb⟩ := hff
    refine Exists.intro (m2A X Y Z (σA Y Z g) b + m2A X Y Z a f') ?_
    rw [a1, a5, a5, a6, a7, hg0, hf0, neg_zero, m2A0l, m2A0r, ← ea, ← eb, m2Asl, m2Asr,
      zero_add, add_zero, sub_add_sub_cancel]
  · intro W X Y Z h g f hh hg hf
    have hh0 : m1A Y Z h = 0 := hh
    have hg0 : m1A X Y g = 0 := hg
    have hf0 : m1A W X f = 0 := hf
    refine Exists.intro (m3A W X Y Z h g f) ?_
    rw [a8, hh0, hg0, hf0, a9, a10, a11]
    simp only [add_zero]
  · intro X Y f f' hff
    exact cMap (m1A X Y) (m1B (F0 X) (F0 Y)) (F1 X Y) (f1 X Y) (f2 X Y) f f' hff
  · intro X Y Z g f hg hf
    have hg0 : m1A Y Z g = 0 := hg
    have hf0 : m1A X Y f = 0 := hf
    refine Exists.intro (F2 X Y Z g f) ?_
    rw [f3, hg0, hf0, f4, f5]
    simp only [add_zero]
  · intro η ε
    have eB0 : ∀ X, m1B X X (eB X) = 0 := fun X => b12 X
    have eA0 : ∀ X, m1A X X (eA X) = 0 := fun X => a12 X
    have P3a : ∀ X, m1A X (G0 (F0 X)) (η X) = 0 := by
      intro X
      show m1A X (G0 (F0 X)) (Φ X (F0 X) (eB (F0 X))) = 0
      rw [p2, eB0, Φ0]
    have P3b : ∀ Y, m1B (F0 (G0 Y)) Y (ε Y) = 0 := by
      intro Y
      show m1B (F0 (G0 Y)) Y (Ψ (G0 Y) Y (eA (G0 Y))) = 0
      rw [p4, eA0, Ψ0]
    have P3c : ∀ X Y (u : HomB (F0 X) Y), m1B (F0 X) Y u = 0 →
        OMA.S_mo_351055.Cohomologous (m1A X (G0 Y)) (Φ X Y u)
          (m2A X (G0 (F0 X)) (G0 Y) (G1 (F0 X) Y u) (η X)) := by
      intro X Y u hu
      exact tA _ _ _ _ _ (sA _ _ _ _ (mΦ X Y _ _ (b14 (F0 X) Y u hu)))
        (p8 X (F0 X) Y u (eB (F0 X)) hu (b12 (F0 X)))
    have P3d : ∀ X Y (v : HomA X (G0 Y)), m1A X (G0 Y) v = 0 →
        OMA.S_mo_351055.Cohomologous (m1B (F0 X) Y) (Ψ X Y v)
          (m2B (F0 X) (F0 (G0 Y)) Y (ε Y) (F1 X (G0 Y) v)) := by
      intro X Y v hv
      exact tB _ _ _ _ _ (sB _ _ _ _ (mΨ X Y _ _ (a13 X (G0 Y) v hv)))
        (p9 X (G0 Y) Y v (eA (G0 Y)) hv (a12 (G0 Y)))
    refine ⟨P3a, P3b, P3c, P3d, ?_, ?_, ?_, ?_⟩
    · intro X X' f hf
      have hFf := F1c X X' f hf
      exact tA _ _ _ _ _
        (sA _ _ _ _ (p8 X (F0 X) (F0 X') (F1 X X' f) (eB (F0 X)) hFf (b12 (F0 X))))
        (tA _ _ _ _ _ (mΦ X (F0 X') _ _ (b14 (F0 X) (F0 X') (F1 X X' f) hFf))
          (tA _ _ _ _ _ (sA _ _ _ _ (mΦ X (F0 X') _ _ (b13 (F0 X) (F0 X') (F1 X X' f) hFf)))
            (p7 X X' (F0 X') f (eB (F0 X')) hf (b12 (F0 X')))))
    · intro Y Y' g hg
      have hGg := G1c Y Y' g hg
      exact tB _ _ _ _ _ (sB _ _ _ _ (p10 (G0 Y) Y Y' g (eA (G0 Y)) hg (a12 (G0 Y))))
        (tB _ _ _ _ _ (mΨ (G0 Y) Y' _ _ (a14 (G0 Y) (G0 Y') (G1 Y Y' g) hGg))
          (tB _ _ _ _ _ (sB _ _ _ _ (mΨ (G0 Y) Y' _ _ (a13 (G0 Y) (G0 Y') (G1 Y Y' g) hGg)))
            (p9 (G0 Y) (G0 Y') Y' (G1 Y Y' g) (eA (G0 Y')) hGg (a12 (G0 Y')))))
    · intro X
      exact tB _ _ _ _ _ (sB _ _ _ _ (P3d X (F0 X) (η X) (P3a X)))
        (p5 X (F0 X) (eB (F0 X)) (b12 (F0 X)))
    · intro Y
      exact tA _ _ _ _ _ (sA _ _ _ _ (P3c (G0 Y) Y (ε Y) (P3b Y)))
        (p6 (G0 Y) Y (eA (G0 Y)) (a12 (G0 Y)))
