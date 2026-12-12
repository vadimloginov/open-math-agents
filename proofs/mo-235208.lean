import OMAStatements.S_mo_235208
import Mathlib

-- Problem: mo-235208
-- Upstream: https://mathoverflow.net/questions/235208
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_235208.main := by
  have L1 : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} (M : OMA.S_mo_235208.ModData R V)
      (a : V), M.add a a = a → a = M.zero := by
    intro K V R M a h
    calc a = M.add M.zero a := (M.zero_add a).symm
      _ = M.add a M.zero := M.add_comm _ _
      _ = M.add a (M.add a (M.neg a)) := by rw [M.add_neg a]
      _ = M.add (M.add a a) (M.neg a) := (M.add_assoc _ _ _).symm
      _ = M.add a (M.neg a) := by rw [h]
      _ = M.zero := M.add_neg a
  have Lz : ∀ {K V W : Type} {R : OMA.S_mo_235208.CommRingData K}
      (M : OMA.S_mo_235208.ModData R V) (N : OMA.S_mo_235208.ModData R W) (f : V → W),
      (∀ x y, f (M.add x y) = N.add (f x) (f y)) → f M.zero = N.zero := by
    intro K V W R M N f hf
    apply L1 N
    rw [← hf, M.zero_add]
  have Linj : ∀ {K V W : Type} {R : OMA.S_mo_235208.CommRingData K}
      (M : OMA.S_mo_235208.ModData R V) (N : OMA.S_mo_235208.ModData R W) (f : V → W) (g : W → V),
      (∀ v, g (f v) = v) → (∀ x y, f (M.add x y) = N.add (f x) (f y)) →
      ∀ v, v ≠ M.zero → f v ≠ N.zero := by
    intro K V W R M N f g hg hf v hv h
    apply hv
    rw [← hg v, h, ← Lz M N f hf, hg]
  have Lsz : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} (M : OMA.S_mo_235208.ModData R V)
      (a : K), M.smul a M.zero = M.zero := by
    intro K V R M a
    apply L1 M
    rw [← M.smul_add, M.zero_add]
  have Lzs : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} (M : OMA.S_mo_235208.ModData R V)
      (x : V), M.smul R.zero x = M.zero := by
    intro K V R M x
    apply L1 M
    rw [← M.add_smul, R.zero_add]
  have Lneg : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} (M : OMA.S_mo_235208.ModData R V)
      (a b : V), M.add a b = M.zero → b = M.neg a := by
    intro K V R M a b h
    calc b = M.add M.zero b := (M.zero_add b).symm
      _ = M.add (M.add (M.neg a) a) b := by rw [M.add_comm (M.neg a) a, M.add_neg a]
      _ = M.add (M.neg a) (M.add a b) := M.add_assoc _ _ _
      _ = M.add (M.neg a) M.zero := by rw [h]
      _ = M.add M.zero (M.neg a) := M.add_comm _ _
      _ = M.neg a := M.zero_add _
  have Lns : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} (M : OMA.S_mo_235208.ModData R V)
      (c : K) (x : V), M.smul (R.neg c) x = M.neg (M.smul c x) := by
    intro K V R M c x
    apply Lneg M
    rw [← M.add_smul, R.add_neg, Lzs M x]
  have Lnn : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} (M : OMA.S_mo_235208.ModData R V)
      (a : V), M.neg (M.neg a) = a := by
    intro K V R M a
    exact (Lneg M (M.neg a) a (by rw [M.add_comm, M.add_neg])).symm
  have Laz : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} (M : OMA.S_mo_235208.ModData R V)
      (a : V), M.add a M.zero = a := by
    intro K V R M a
    rw [M.add_comm, M.zero_add]
  have P1 : ∀ {K V W : Type} {R : OMA.S_mo_235208.CommRingData K}
      {M : OMA.S_mo_235208.ModData R V} {N : OMA.S_mo_235208.ModData R W}
      (D₁ : OMA.S_mo_235208.LinOp M) (D₂ : OMA.S_mo_235208.LinOp N)
      (U : OMA.S_mo_235208.GaugeEquiv D₁ D₂) (lam : K),
      (∀ v, OMA.S_mo_235208.Eigenspace D₁ lam v ↔ OMA.S_mo_235208.Eigenspace D₂ lam (U.toFun v)) ∧
      (OMA.S_mo_235208.IsEigenvalue D₁ lam ↔ OMA.S_mo_235208.IsEigenvalue D₂ lam) := by
    intro K V W R M N D₁ D₂ U lam
    have hE : ∀ v, OMA.S_mo_235208.Eigenspace D₁ lam v ↔
        OMA.S_mo_235208.Eigenspace D₂ lam (U.toFun v) := by
      intro v
      show D₁.apply v = M.smul lam v ↔ D₂.apply (U.toFun v) = N.smul lam (U.toFun v)
      constructor
      · intro h
        rw [← U.intertwine, h, U.map_smul]
      · intro h
        rw [← U.left_inv (D₁.apply v), U.intertwine, h, ← U.map_smul, U.left_inv]
    refine ⟨hE, ?_, ?_⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨U.toFun v, Linj M N U.toFun U.invFun U.left_inv U.map_add v hv, (hE v).1 h⟩
    · rintro ⟨w, hw, h⟩
      refine ⟨U.invFun w, ?_, ?_⟩
      · intro h0
        apply hw
        rw [← U.right_inv w, h0]
        exact Lz M N U.toFun U.map_add
      · rw [hE, U.right_inv]
        exact h
  have ChF : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} {M : OMA.S_mo_235208.ModData R V}
      (D : OMA.S_mo_235208.LinOp M) (Γ : OMA.S_mo_235208.ChiralityOp D) (lam : K) (v : V),
      OMA.S_mo_235208.Eigenspace D lam v →
        OMA.S_mo_235208.Eigenspace D (R.neg lam) (Γ.toFun v) := by
    intro K V R M D Γ lam v h
    change D.apply v = M.smul lam v at h
    show D.apply (Γ.toFun v) = M.smul (R.neg lam) (Γ.toFun v)
    rw [← Lnn M (D.apply (Γ.toFun v)), ← Γ.anticomm, h, Γ.map_smul, Lns]
  have ChB : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} {M : OMA.S_mo_235208.ModData R V}
      (D : OMA.S_mo_235208.LinOp M) (Γ : OMA.S_mo_235208.ChiralityOp D) (lam : K) (v : V),
      OMA.S_mo_235208.Eigenspace D (R.neg lam) v →
        OMA.S_mo_235208.Eigenspace D lam (Γ.toFun v) := by
    intro K V R M D Γ lam v h
    change D.apply v = M.smul (R.neg lam) v at h
    show D.apply (Γ.toFun v) = M.smul lam (Γ.toFun v)
    rw [← Lnn M (D.apply (Γ.toFun v)), ← Γ.anticomm, h, Γ.map_smul, Lns, Lnn]
  have P5 : ∀ {K V₁ V₂ : Type} {R : OMA.S_mo_235208.CommRingData K}
      {M₁ : OMA.S_mo_235208.ModData R V₁} {M₂ : OMA.S_mo_235208.ModData R V₂}
      (D₁ : OMA.S_mo_235208.LinOp M₁) (D₂ : OMA.S_mo_235208.LinOp M₂) (lam : K),
      OMA.S_mo_235208.IsEigenvalue (OMA.S_mo_235208.dirSumOp D₁ D₂) lam ↔
        OMA.S_mo_235208.IsEigenvalue D₁ lam ∨ OMA.S_mo_235208.IsEigenvalue D₂ lam := by
    intro K V₁ V₂ R M₁ M₂ D₁ D₂ lam
    constructor
    · rintro ⟨p, hp, h⟩
      change ((D₁.apply p.1, D₂.apply p.2) : V₁ × V₂) = (M₁.smul lam p.1, M₂.smul lam p.2) at h
      have h1 : D₁.apply p.1 = M₁.smul lam p.1 := congrArg Prod.fst h
      have h2 : D₂.apply p.2 = M₂.smul lam p.2 := congrArg Prod.snd h
      by_cases hp1 : p.1 = M₁.zero
      · right
        refine ⟨p.2, ?_, h2⟩
        intro hp2
        exact hp (Prod.ext hp1 hp2)
      · left
        exact ⟨p.1, hp1, h1⟩
    · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
      · refine ⟨(v, M₂.zero), fun h0 => hv (congrArg Prod.fst h0), ?_⟩
        change D₁.apply v = M₁.smul lam v at h
        show ((D₁.apply v, D₂.apply M₂.zero) : V₁ × V₂) = (M₁.smul lam v, M₂.smul lam M₂.zero)
        rw [Lz M₂ M₂ D₂.apply D₂.map_add, Lsz, h]
      · refine ⟨(M₁.zero, v), fun h0 => hv (congrArg Prod.snd h0), ?_⟩
        change D₂.apply v = M₂.smul lam v at h
        show ((D₁.apply M₁.zero, D₂.apply v) : V₁ × V₂) = (M₁.smul lam M₁.zero, M₂.smul lam v)
        rw [Lz M₁ M₁ D₁.apply D₁.map_add, Lsz, h]
  have P6 : ∀ {K V : Type} {R : OMA.S_mo_235208.CommRingData K} {M : OMA.S_mo_235208.ModData R V}
      (r : Nat) (hr : 0 < r) (D : OMA.S_mo_235208.LinOp M) (lam : K),
      (OMA.S_mo_235208.IsEigenvalue (OMA.S_mo_235208.trivialTwistOp r D) lam ↔
        OMA.S_mo_235208.IsEigenvalue D lam) ∧
      (∀ v, v ≠ M.zero → OMA.S_mo_235208.Eigenspace D lam v →
        (∀ k : Fin r, OMA.S_mo_235208.coordEmbed (M := M) k v ≠ (OMA.S_mo_235208.finPowMod r M).zero ∧
          OMA.S_mo_235208.Eigenspace (OMA.S_mo_235208.trivialTwistOp r D) lam
            (OMA.S_mo_235208.coordEmbed (M := M) k v)) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ →
          OMA.S_mo_235208.coordEmbed (M := M) k₁ v ≠ OMA.S_mo_235208.coordEmbed (M := M) k₂ v)) := by
    intro K V R M r hr D lam
    have hzero : ∀ (k : Fin r) (v : V), OMA.S_mo_235208.Eigenspace D lam v →
        OMA.S_mo_235208.Eigenspace (OMA.S_mo_235208.trivialTwistOp r D) lam
          (OMA.S_mo_235208.coordEmbed (M := M) k v) := by
      intro k v h
      change D.apply v = M.smul lam v at h
      show (fun j => D.apply (OMA.S_mo_235208.coordEmbed (M := M) k v j)) =
        (fun j => M.smul lam (OMA.S_mo_235208.coordEmbed (M := M) k v j))
      funext j
      by_cases hj : j = k
      · have e : OMA.S_mo_235208.coordEmbed (M := M) k v j = v := by
          show (if j = k then v else M.zero) = v
          rw [if_pos hj]
        rw [e, h]
      · have e : OMA.S_mo_235208.coordEmbed (M := M) k v j = M.zero := by
          show (if j = k then v else M.zero) = M.zero
          rw [if_neg hj]
        rw [e, Lz M M D.apply D.map_add, Lsz]
    have hne : ∀ (k : Fin r) (v : V), v ≠ M.zero →
        OMA.S_mo_235208.coordEmbed (M := M) k v ≠ (OMA.S_mo_235208.finPowMod r M).zero := by
      intro k v hv h
      apply hv
      have e1 : OMA.S_mo_235208.coordEmbed (M := M) k v k = v := by
        show (if k = k then v else M.zero) = v
        rw [if_pos (rfl : k = k)]
      have h1 : OMA.S_mo_235208.coordEmbed (M := M) k v k = M.zero := congrFun h k
      exact e1.symm.trans h1
    have hdist : ∀ v, v ≠ M.zero → ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ →
        OMA.S_mo_235208.coordEmbed (M := M) k₁ v ≠ OMA.S_mo_235208.coordEmbed (M := M) k₂ v := by
      intro v hv k₁ k₂ hk h
      apply hv
      have e1 : OMA.S_mo_235208.coordEmbed (M := M) k₁ v k₁ = v := by
        show (if k₁ = k₁ then v else M.zero) = v
        rw [if_pos (rfl : k₁ = k₁)]
      have e2 : OMA.S_mo_235208.coordEmbed (M := M) k₂ v k₁ = M.zero := by
        show (if k₁ = k₂ then v else M.zero) = M.zero
        rw [if_neg hk]
      exact e1.symm.trans ((congrFun h k₁).trans e2)
    refine ⟨⟨?_, ?_⟩, fun v hv h => ⟨fun k => ⟨hne k v hv, hzero k v h⟩, hdist v hv⟩⟩
    · rintro ⟨f, hf, h⟩
      change (fun i => D.apply (f i)) = (fun i => M.smul lam (f i)) at h
      have h' : ∀ i, D.apply (f i) = M.smul lam (f i) := fun i => congrFun h i
      have hex : ∃ i, f i ≠ M.zero := by
        apply Classical.byContradiction
        intro hc
        apply hf
        funext i
        apply Classical.byContradiction
        intro hi
        exact hc ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hex
      exact ⟨f i, hi, h' i⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨OMA.S_mo_235208.coordEmbed (M := M) ⟨0, hr⟩ v, hne _ v hv, hzero _ v h⟩
  have P8 : ∀ (s lam : Int), OMA.S_mo_235208.IsEigenvalue (OMA.S_mo_235208.circleDirac s) lam ↔
      ∃ n : Int, lam = 2 * n + s := by
    intro s lam
    constructor
    · rintro ⟨f, hf, h⟩
      have h' : (OMA.S_mo_235208.circleDirac s).apply f = OMA.S_mo_235208.seqMod.smul lam f := h
      have hf' : ∃ n, f n ≠ 0 := by
        apply Classical.byContradiction
        intro hc
        apply hf
        funext n
        apply Classical.byContradiction
        intro hn
        exact hc ⟨n, hn⟩
      obtain ⟨n, hn⟩ := hf'
      have hn' : (2 * n + s) * f n = lam * f n := congrFun h' n
      exact ⟨n, (Int.eq_of_mul_eq_mul_right hn hn').symm⟩
    · rintro ⟨n, rfl⟩
      refine ⟨fun m => if m = n then 1 else 0, ?_, ?_⟩
      · intro h0
        have h1 : (if n = n then (1 : Int) else 0) = 0 := congrFun h0 n
        rw [if_pos (rfl : n = n)] at h1
        omega
      · show (fun m => (2 * m + s) * (if m = n then (1 : Int) else 0)) =
          (fun m => (2 * n + s) * (if m = n then (1 : Int) else 0))
        funext m
        by_cases hm : m = n
        · rw [hm]
        · rw [if_neg hm, Int.mul_zero, Int.mul_zero]
  refine ⟨P1, ?_, ?_, ?_, P5, P6, ?_, P8, ?_, ?_, ?_⟩
  · intro K V R M D J lam
    have hE : ∀ v, OMA.S_mo_235208.Eigenspace D lam v →
        OMA.S_mo_235208.Eigenspace D (J.σ lam) (J.toFun v) := by
      intro v h
      change D.apply v = M.smul lam v at h
      show D.apply (J.toFun v) = M.smul (J.σ lam) (J.toFun v)
      rw [← J.comm, h, J.map_smul]
    refine ⟨hE, ?_⟩
    intro hs hl
    obtain ⟨v, hv, h⟩ := hl
    refine ⟨v, hv, ?_⟩
    have h2 := hE v h
    rw [hs] at h2
    exact h2
  · intro K V R M D Γ lam
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨Γ.toFun v, Linj M M Γ.toFun Γ.invFun Γ.left_inv Γ.map_add v hv, ChF D Γ lam v h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨Γ.toFun v, Linj M M Γ.toFun Γ.invFun Γ.left_inv Γ.map_add v hv, ChB D Γ lam v h⟩
  · intro K V R M D c mu
    have key : ∀ v, OMA.S_mo_235208.Eigenspace (OMA.S_mo_235208.shiftOp D c) mu v ↔
        OMA.S_mo_235208.Eigenspace D (R.add mu (R.neg c)) v := by
      intro v
      show M.add (D.apply v) (M.smul c v) = M.smul mu v ↔
        D.apply v = M.smul (R.add mu (R.neg c)) v
      rw [M.add_smul, Lns]
      constructor
      · intro h
        rw [← h, M.add_assoc, M.add_neg, Laz]
      · intro h
        rw [h, M.add_assoc, M.add_comm (M.neg (M.smul c v)) (M.smul c v), M.add_neg, Laz]
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, (key v).1 h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, (key v).2 h⟩
  · intro K V R M D B lam mu v h1 h2
    change D.apply v = M.smul lam v at h1
    change B.apply v = M.smul mu v at h2
    show M.add (D.apply v) (B.apply v) = M.smul (R.add lam mu) v
    rw [h1, h2, M.add_smul]
  · refine ⟨(P8 0 0).2 ⟨0, by omega⟩, ?_, ?_⟩
    · intro h
      obtain ⟨n, hn⟩ := (P8 1 0).1 h
      omega
    · intro lam h
      obtain ⟨n, hn⟩ := (P8 0 lam).1 h.1
      obtain ⟨m, hm⟩ := (P8 1 lam).1 h.2
      omega
  · intro s k lam
    obtain ⟨hE, hI⟩ := P1 _ _ (OMA.S_mo_235208.circleLargeGauge s k) lam
    refine ⟨hI, hE, ?_⟩
    intro h
    obtain ⟨n, hn⟩ := (P8 s lam).1 h.1
    obtain ⟨m, hm⟩ := (P8 (s + 1) lam).1 h.2
    omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro lam
      refine (P5 (OMA.S_mo_235208.circleDirac 0) (OMA.S_mo_235208.circleDirac 1) lam).2 ?_
      by_cases h : lam % 2 = 0
      · left
        exact (P8 0 lam).2 ⟨lam / 2, by omega⟩
      · right
        exact (P8 1 lam).2 ⟨lam / 2, by omega⟩
    · intro h
      obtain ⟨n, hn⟩ := (P8 0 1).1
        (((P6 2 (by decide) (OMA.S_mo_235208.circleDirac 0) 1).1).1 h)
      omega
    · exact ((P6 2 (by decide) (OMA.S_mo_235208.circleDirac 0) 0).1).2 ((P8 0 0).2 ⟨0, by omega⟩)
    · intro lam
      refine ⟨⟨?_, ?_⟩, fun v h => ChF _ OMA.S_mo_235208.circleChirality lam v h⟩
      · intro h
        obtain ⟨n, hn⟩ := (P8 0 lam).1 h
        exact (P8 0 (-lam)).2 ⟨-n, by omega⟩
      · intro h
        obtain ⟨n, hn⟩ := (P8 0 (-lam)).1 h
        exact (P8 0 lam).2 ⟨-n, by omega⟩
