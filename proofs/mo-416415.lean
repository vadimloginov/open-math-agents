import OMAStatements.S_mo_416415
import Mathlib

-- Problem: mo-416415
-- Upstream: https://mathoverflow.net/questions/416415
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_416415

variable {X A B : Type*}

def edge (u v : List X) : Prop :=
  u.dropLast = v ∨ v.dropLast = u ∨ (u.length = v.length ∧ u.dropLast = v.dropLast)

lemma keep (k : ℕ) (p : List (List X)) (a b : List X)
    (ha : p.head? = some a) (hb : p.getLast? = some b)
    (hc : p.IsChain edge) (hl : ∀ u ∈ p, k < u.length) : a.take k = b.take k := by
  have cut (u : List X) (hu : k < u.length) : u.dropLast.take k = u.take k := by
    rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
  induction p generalizing a with
  | nil => simp at ha
  | cons u p ih =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst a
    cases p with
    | nil => simpa using congrArg (Option.map (List.take k)) hb
    | cons v p =>
      rw [List.isChain_cons_cons] at hc
      refine Eq.trans ?_ (ih v rfl (by simpa using hb) hc.2 (fun t ht => hl t (by simp [ht])))
      have hu := cut u (hl u (by simp))
      have hv := cut v (hl v (by simp))
      rcases hc.1 with h | h | ⟨_, h⟩
      · rw [← hu, h]
      · rw [← hv, h]
      · rw [← hu, ← hv, h]

variable (a : A) (b c : B)

def word (i : ℕ) : ℕ → List (A ⊕ B)
  | 0 => []
  | n+1 => word i n ++ [Sum.inl a, Sum.inr (if n = i then c else b)]

lemma size (i n : ℕ) : (word a b c i n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word, ih, Nat.mul_succ]

lemma distinct (hne : b ≠ c) (i j n : ℕ) (hi : i < n) (hj : j < n)
    (eq : word a b c i n = word a b c j n) : i = j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [word] at eq
    have hl : (word a b c i n).length = (word a b c j n).length := by simp [size]
    have h := List.append_inj_right eq hl
    simp at h
    by_cases h₁ : n = i
    · by_cases h₂ : n = j
      · omega
      · simp only [if_pos h₁, if_neg h₂] at h; exact (hne h.symm).elim
    · by_cases h₂ : n = j
      · simp only [if_neg h₁, if_pos h₂] at h; exact (hne h).elim
      · exact ih (by omega) (by omega) (List.append_inj_left eq hl)

end OMA.Aux_mo_416415

open OMA.Aux_mo_416415

theorem OMA.solution : type_of% @OMA.S_mo_416415.main := by
  constructor
  · intro d F _ _ hF C hC
    obtain ⟨r, hr⟩ := hC.exists_bound_of_continuousOn continuous_fst.continuousOn
    let R := max 1 r
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ray := (convex_Ioi (𝕜 := ℝ) R).isPathConnected Set.nonempty_Ioi
    refine ⟨R, hR, fun p hp => (hr p hp).trans (le_max_right _ _), ?_, ?_, ?_⟩
    · rintro rfl
      apply Set.eq_empty_of_forall_notMem
      intro p
      change ¬ R < ‖p.1‖
      rw [Subsingleton.elim p.1 0, norm_zero]
      exact not_lt.mpr hR.le
    · rintro rfl
      let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := by
        rw [← Module.finrank_self ℝ]
        exact (stdOrthonormalBasis ℝ ℝ).repr
      have left := (convex_Iio (𝕜 := ℝ) (-R)).isPathConnected Set.nonempty_Iio
      refine ⟨_, _, (ray.image e.continuous).prod hF, (left.image e.continuous).prod hF, ?_⟩
      ext ⟨x, y⟩
      obtain ⟨t, rfl⟩ := e.surjective x
      simp [Set.mem_image, e.injective.eq_iff, Real.norm_eq_abs, lt_abs, lt_neg]
    · intro hd
      have hs := isPathConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (M := EuclideanSpace ℝ (Fin d))
          (by simp; omega)) (0 : EuclideanSpace ℝ (Fin d)) (r := 1) zero_le_one
      let f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun p => p.1 • p.2
      have he : f '' (Set.Ioi R ×ˢ Metric.sphere 0 1) = {x | R < ‖x‖} := by
        ext x
        constructor
        · rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
          change R < t at ht
          change R < ‖t • z‖
          have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
          rwa [norm_smul, hz', mul_one, Real.norm_of_nonneg (hR.trans ht).le]
        · intro hx
          change R < ‖x‖ at hx
          have hn := (hR.trans hx).ne'
          refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, smul_inv_smul₀ hn x⟩
          simp [norm_smul, hn]
      have hp := (ray.prod hs).image (f := f) (continuous_fst.smul continuous_snd)
      rw [he] at hp
      convert hp.prod hF using 1
      ext p
      simp
  · intro A B _ _ a ha b c hb hc hne red adj N
    have good (i n : ℕ) : red (word a b c i n) := by
      induction n with
      | zero => simp [red, word]
      | succ n ih =>
        rw [word]
        refine ⟨?_, ih.2.append (by simp) ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ih.1 x hx
          · simp at hx
            rcases hx with rfl | rfl
            · exact ha
            · change (if n = i then c else b) ≠ 1
              split <;> assumption
        · cases n <;> simp [word, List.getLast?_append]
    refine ⟨2*N, fun i => word a b c i (N+1), fun i => ⟨good _ _, by rw [size]; omega⟩, ?_, ?_⟩
    · intro i j hij p _ hp hq ht
      by_contra! h
      have eq := keep (2*N) p _ _ hp hq ht (fun u hu => by have := h u hu; omega)
      have pref (t : ℕ) : (word a b c t (N+1)).take (2*N) = word a b c t N := by
        rw [word, List.take_append_of_le_length (by simp [size])]
        exact List.take_of_length_le (by simp [size])
      rw [pref, pref] at eq
      exact hij (Fin.ext (distinct a b c hne i j N i.isLt j.isLt eq))
    · intro i hf
      obtain ⟨m, hm⟩ := (hf.image List.length).bddAbove
      have reach (n : ℕ) (hn : N+1 ≤ n) :
          ∃ p : List (List (A ⊕ B)), p.head? = some (word a b c i (N+1)) ∧
            p.getLast? = some (word a b c i n) ∧ p.IsChain adj ∧
            ∀ u ∈ p, 2*N+1 < u.length := by
        induction n, hn using Nat.le_induction with
        | base =>
          exact ⟨[word a b c i (N+1)], rfl, rfl, by simp, by simp [size]; omega⟩
        | succ n hn ih =>
          obtain ⟨p, hp, hq, ht, hl⟩ := ih
          let u := word a b c i n ++ [Sum.inl a]
          let v := word a b c i (n+1)
          have hu : u.dropLast = word a b c i n := List.dropLast_concat
          have hv : v.dropLast = u := by simp [v, word, u]
          refine ⟨p ++ [u,v], by simp [List.head?_append, hp],
            by simp [List.getLast?_append, v], ht.append ?_ ?_, ?_⟩
          · exact List.isChain_cons_cons.mpr ⟨Or.inr (Or.inl hv), by simp⟩
          · simp only [hq, List.head?_cons, Option.mem_def, Option.some.injEq]
            rintro _ rfl _ rfl
            exact Or.inr (Or.inl hu)
          · intro t h
            rcases List.mem_append.mp h with h | h
            · exact hl t h
            simp at h
            rcases h with rfl | rfl <;> simp [u, v, size] <;> omega
      specialize hm (Set.mem_image_of_mem List.length
        (show word a b c i (N+1+m) ∈ _ from ⟨good _ _, reach _ (by omega)⟩))
      change (word a b c i (N+1+m)).length ≤ m at hm
      rw [size] at hm
      omega
