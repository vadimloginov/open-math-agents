import OMAStatements.S_mo_383501
import Mathlib

-- Problem: mo-383501
-- Upstream: https://mathoverflow.net/questions/383501
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_383501.main := by
  intro A B M _ _ _ _ _ _ C _ _ p j r d h z u act hs hk hdz hhz hrj hj had hu hact
  have hN : ∀ a b, OMA.S_mo_383501.Normalized r a → OMA.S_mo_383501.Normalized r b →
      OMA.S_mo_383501.Normalized r (a * b) := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c * c', by rw [map_mul, hc, hc', map_mul]⟩
  have hdec : ∀ x ∈ Algebra.adjoin ℚ ({h} : Set B), ∃ c : ℚ, ∃ Q : B, x = algebraMap ℚ B c + h * Q := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
    | algebraMap q => exact ⟨q, 0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨c, Q, rfl⟩ := ihx; obtain ⟨c', Q', rfl⟩ := ihy
      exact ⟨c + c', Q + Q', by rw [map_add]; ring⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨c, Q, rfl⟩ := ihx; obtain ⟨c', Q', rfl⟩ := ihy
      exact ⟨c * c', algebraMap ℚ B c * Q' + Q * algebraMap ℚ B c' + h * Q * Q', by rw [map_mul]; ring⟩
  have hL0 : ∀ a, ∃ a', p a' = p a ∧ OMA.S_mo_383501.Normalized r a' := by
    intro a
    obtain ⟨c, Q, hQ⟩ := hdec _ (had a)
    refine ⟨a - j (Q - d Q • z), ?_, c, ?_⟩
    · have : p (j (Q - d Q • z)) = 0 := (hk _).2 ⟨_, by simp [hdz], rfl⟩
      rw [map_sub, this, sub_zero]
    · rw [map_sub, hrj, hQ, mul_sub, mul_smul_comm, hhz, smul_zero, sub_zero]; ring
  have hL1 : ∀ a b b', OMA.S_mo_383501.Normalized r a → p b = p b' → p (a * b) = p (a * b') := by
    rintro a b b' ⟨c, hc⟩ hb
    have h0 : p (b - b') = 0 := by rw [map_sub, hb, sub_self]
    obtain ⟨e, he, hje⟩ := (hk _).1 h0
    have : p (a * (b - b')) = 0 := by
      rw [← hje, hj, hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (hk _).2 ⟨_, by rw [map_smul, he, smul_zero], rfl⟩
    rw [mul_sub, map_sub, sub_eq_zero] at this; exact this
  have hL2 : ∀ a a' b, OMA.S_mo_383501.Normalized r a → OMA.S_mo_383501.Normalized r a' →
      p a = p a' → p (a * b) = p (a' * b) := by
    rintro a a' b ⟨c, hc⟩ ⟨c', hc'⟩ hab
    have h0 : p (a - a') = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨e, he, hje⟩ := (hk _).1 h0
    have hre : h * e = algebraMap ℚ B (c - c') := by
      rw [← hrj, hje, map_sub, hc, hc', map_sub]
    have hcc : c - c' = 0 := by
      have : algebraMap ℚ B (c - c') * z = 0 := by
        rw [← hre, mul_right_comm, hhz, zero_mul]
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at this
      have := congrArg d this
      rwa [map_smul, hdz, map_zero, smul_eq_mul, mul_one] at this
    rw [hcc, map_zero] at hre
    have hsp : ∀ x ∈ Algebra.adjoin ℚ ({h} : Set B), ∃ q : ℚ, x * e = q • e := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => rw [Set.mem_singleton_iff.mp hx, hre]; exact ⟨0, by simp⟩
      | algebraMap q => exact ⟨q, by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]⟩
      | add x y _ _ ihx ihy =>
        obtain ⟨q, hq⟩ := ihx; obtain ⟨q', hq'⟩ := ihy
        exact ⟨q + q', by rw [add_mul, hq, hq', add_smul]⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨q, hq⟩ := ihx; obtain ⟨q', hq'⟩ := ihy
        exact ⟨q * q', by rw [mul_assoc, hq', mul_smul_comm, hq, smul_smul, mul_comm q]⟩
    obtain ⟨q, hq⟩ := hsp _ (had b)
    have : p ((a - a') * b) = 0 := by
      rw [← hje, mul_comm, hj, hq]
      exact (hk _).2 ⟨_, by rw [map_smul, he, smul_zero], rfl⟩
    rw [sub_mul, map_sub, sub_eq_zero] at this; exact this
  have key : ∀ a a' b b', OMA.S_mo_383501.Normalized r a → OMA.S_mo_383501.Normalized r a' →
      p a = p a' → p b = p b' → p (a * b) = p (a' * b') := by
    intro a a' b b' ha ha' hab hbb
    rw [hL1 a b b' ha hbb, hL2 a a' b' ha ha' hab]
  have hlift : ∀ x, ∃ a, p a = x ∧ OMA.S_mo_383501.Normalized r a := by
    intro x
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨a', h1, h2⟩ := hL0 a
    exact ⟨a', h1, h2⟩
  refine ⟨hlift, ?_⟩
  choose N hNp hNn using hlift
  have h1n : OMA.S_mo_383501.Normalized r (1 : A) := ⟨1, by simp⟩
  refine ⟨fun x y => p (N x * N y), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b
    exact key _ _ _ _ (hNn _) ha (hNp _) (hNp _)
  · intro x
    show p (N (p 1) * N x) = x
    rw [key _ 1 _ (N x) (hNn _) h1n (hNp _) rfl, one_mul, hNp]
  · intro x y
    show p (N x * N y) = p (N y * N x)
    rw [mul_comm]
  · intro x y w
    show p (N (p (N x * N y)) * N w) = p (N x * N (p (N y * N w)))
    rw [key _ (N x * N y) _ (N w) (hNn _) (hN _ _ (hNn _) (hNn _)) (hNp _) rfl,
      key (N x) (N x) _ (N y * N w) (hNn _) (hNn _) rfl (hNp _), mul_assoc]
  · intro x y w
    show p (N x * N (y + w)) = p (N x * N y) + p (N x * N w)
    rw [key (N x) (N x) _ (N y + N w) (hNn _) (hNn _) rfl (by rw [hNp, map_add, hNp, hNp]),
      mul_add, map_add]
  · intro x q y
    show p (N x * N (q • y)) = q • p (N x * N y)
    rw [key (N x) (N x) _ (q • N y) (hNn _) (hNn _) rfl (by rw [hNp, map_smul, hNp]),
      mul_smul_comm, map_smul]
  · intro c y
    show p (N (p (u c)) * N y) = act c y
    rw [key _ (u c) _ (N y) (hNn _) (hu c) (hNp _) rfl, hact, hNp]
  · rintro μ ⟨hP, -⟩
    funext x y
    rw [← hNp x, ← hNp y, hP _ (hNn x) (N y), hNp, hNp]
