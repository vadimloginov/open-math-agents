import OMAStatements.S_mo_421866
import Mathlib

-- Problem: mo-421866
-- Upstream: https://mathoverflow.net/questions/421866
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_421866
open OMA.S_mo_421866

variable {p : ℕ} {A : Type} [AddCommGroup A]

lemma seq_ext {x y : TateModule p A} (h : ∀ n, x.seq n = y.seq n) : x = y := by
  cases x
  cases y
  congr
  exact funext h

lemma shift (x : TateModule p A) (n m : ℕ) :
    p ^ m • x.seq (n + m) = x.seq n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_smul, ← Nat.add_assoc, x.compat, ih]

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [DistribMulAction G V]

lemma kill {W : Submodule k V} {χ : G → kˣ}
    (act : ActsByCharacter W χ) (hne : ∃ g, χ g ≠ 1)
    {x : V} (hx : x ∈ W) (hf : ∀ g : G, g • x = x) : x = 0 := by
  obtain ⟨g, hg⟩ := hne
  have h : ((χ g : k) - 1) • x = 0 := by
    rw [sub_smul, one_smul, ← act g x hx, hf, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (fun e => hg (Units.ext e)))

end OMA.Aux_mo_421866

open OMA.S_mo_421866 OMA.Aux_mo_421866

theorem OMA.solution : type_of% @OMA.S_mo_421866.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p A _ x h
    apply seq_ext
    intro n
    rw [← x.compat n]
    exact congrArg (fun z : TateModule p A => z.seq (n + 1)) h
  · intro G _ p A _ _ hb
    obtain ⟨m, hm⟩ := hb
    have van (x : TateModule p A) (hf : ∀ g : G, tateGSmul g x = x) :
        x = tateZero p A := by
      apply seq_ext
      intro n
      rw [← shift x n m]
      exact hm _ (fun g => congrArg (fun z : TateModule p A => z.seq (n + m)) (hf g))
        ⟨n + m, x.torsion _⟩
    refine ⟨van, ?_⟩
    rintro ⟨x, d⟩ hf
    have hx : x = tateZero p A := by
      apply van
      intro g
      apply seq_ext
      intro n
      rw [← shift (tateGSmul g x) n d, ← shift x n d]
      exact hf g (n + d)
    subst x
    simp [ratTateEquiv, tateZero]
  · intro G _ p A _ _ h
    obtain ⟨x, hn, hf⟩ := h
    refine ⟨(x, 0), ?_, ?_⟩
    · intro g n
      simp [hf g]
    · intro he
      apply hn
      apply seq_ext
      intro n
      simpa using he n
  · intro k G V _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro g x hx
      rw [show g • x = x from hx g]
      exact hx
    · intro W χ act hn
      apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot]
      exact kill act hn hx.1 hx.2
    · intro U W χ ψ hs hi hu hw hn hm
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨u, h₁, w, h₂, rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ U ⊔ W by rw [hs]; trivial)
      have e (g : G) : g • u + g • w = u + w := by
        rw [← smul_add]
        exact hx g
      have fu (g : G) : g • u = u := by
        have h : g • u - u ∈ U ⊓ W := by
          refine ⟨U.sub_mem ?_ h₁, ?_⟩
          · rw [hu g u h₁]
            exact U.smul_mem _ h₁
          · rw [show g • u - u = w - g • w by linear_combination (norm := abel) e g,
              hw g w h₂]
            exact W.sub_mem h₂ (W.smul_mem _ h₂)
        rw [hi, Submodule.mem_bot, sub_eq_zero] at h
        exact h
      have fw (g : G) : g • w = w := add_left_cancel (by rw [← e g, fu])
      rw [kill hu hn h₁ fu, kill hw hm h₂ fw, zero_add]
      exact zero_mem _
  · let T : Submodule ℚ ℚ := ⊤
    let B : Submodule ℚ ℚ := ⊥
    refine ⟨ℚˣ, inferInstance, ℚ × ℚ, inferInstance, inferInstance, inferInstance,
      inferInstance, T.prod B, B.prod T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun g x hx => (T.prod B).smul_mem (g : ℚ) hx
    · exact fun g x hx => (B.prod T).smul_mem (g : ℚ) hx
    · intro h
      have e := SetLike.ext_iff.mp h (1, 0)
      simp [T, B, Submodule.mem_prod, Prod.ext_iff] at e
    · intro h
      have e := SetLike.ext_iff.mp h (0, 1)
      simp [T, B, Submodule.mem_prod] at e
    · intro h
      have e := SetLike.ext_iff.mp h (0, 1)
      simp [T, B, Submodule.mem_prod, Prod.ext_iff] at e
    · intro h
      have e := SetLike.ext_iff.mp h (1, 0)
      simp [T, B, Submodule.mem_prod] at e
    · simp [T, B, Submodule.prod_sup_prod]
    · simp [T, B, Submodule.prod_inf_prod]
    · apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot]
      apply kill (W := (⊤ : Submodule ℚ (ℚ × ℚ))) (χ := fun g : ℚˣ => g)
        (fun g y _ => Units.smul_def g y) _ (Submodule.mem_top) hx
      exact ⟨-1, by intro h; have := congrArg Units.val h; norm_num at this⟩
