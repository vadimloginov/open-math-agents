import OMAStatements.S_mo_381990
import Mathlib

-- Problem: mo-381990
-- Upstream: https://mathoverflow.net/questions/381990
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux381990
open OMA.S_mo_381990

theorem key : ∀ a b c d : Vertex, Adj a b → Adj c d →
    letter (max a b) = letter (max c d) → a ≠ c → a ≠ d → b ≠ d →
    b = c ∧ ((a ≠ 0 ∧ parent a = b) ∨ (d ≠ 0 ∧ parent d = b)) := by
  decide +kernel

theorem hub (p : Path) (hp : Admissible p) :
    ∃ (k j : Fin (p.length + 1)), 0 < k.val ∧ k.val < p.length ∧
      p.vertex j ≠ 0 ∧ parent (p.vertex j) = p.vertex k := by
  obtain ⟨i, j, hij, hl⟩ := hp
  wlog h : i < j generalizing i j
  · exact this j i (Ne.symm hij) hl.symm (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hij))
  have hinj := p.injective
  have n1 : p.vertex i.castSucc ≠ p.vertex j.castSucc := fun e => by
    have := hinj e
    simp [Fin.ext_iff] at this
    omega
  have n2 : p.vertex i.castSucc ≠ p.vertex j.succ := fun e => by
    have := hinj e
    simp [Fin.ext_iff] at this
    omega
  have n3 : p.vertex i.succ ≠ p.vertex j.succ := fun e => by
    have := hinj e
    simp [Fin.ext_iff] at this
    omega
  obtain ⟨e, hc⟩ := key _ _ _ _ (p.adjacent i) (p.adjacent j) hl n1 n2 n3
  have e' := hinj e
  have hv : i.val + 1 = j.val := by
    simpa [Fin.ext_iff] using e'
  refine ⟨i.succ, ?_⟩
  rcases hc with hc | hc
  · exact ⟨i.castSucc, by simp, by simp; omega, hc.1, hc.2⟩
  · exact ⟨j.succ, by simp, by simp; omega, hc.1, hc.2⟩

theorem incompat (p q : Path) (hp : Admissible p) (hq : Admissible q) : ¬ Compatible p q := by
  intro hc
  obtain ⟨k, j, hk0, hk1, hj0, hj1⟩ := hub p hp
  obtain ⟨k', j', hk0', hk1', hj0', hj1'⟩ := hub q hq
  rcases le_total (p.vertex k).val (q.vertex k').val with h | h
  · exact hc.2.1 ⟨k, j', hk0, hk1, hj0', by rw [hj1']; exact h⟩
  · exact hc.2.2 ⟨k', j, hk0', hk1', hj0, by rw [hj1]; exact h⟩

def p0 : Path where
  length := 2
  vertex := ![0, 1, 2]
  injective := by decide
  adjacent := by decide

theorem leaf0 : ∀ v : Vertex, IsLeaf v → ∀ i : Letter, leafSum v i = 0 := by
  decide +kernel

end OMA.Aux381990

open OMA.S_mo_381990 OMA.Aux381990 in
theorem OMA.solution : type_of% @OMA.S_mo_381990.main := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro F hF
    by_contra hcard
    have : 1 < F.card := by omega
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp this
    exact incompat p q (hF.1 p hp) (hF.1 q hq) (hF.2 p hp q hq hne)
  · refine ⟨{p0}, ⟨?_, ?_⟩, Finset.card_singleton _⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact ⟨(⟨0, Nat.zero_lt_two⟩ : Fin p0.length), (⟨1, Nat.one_lt_two⟩ : Fin p0.length),
        fun h => absurd (congrArg Fin.val h) (by decide), by decide⟩
    · intro p hp q hq hne
      rw [Finset.mem_singleton] at hp hq
      exact absurd (hp.trans hq.symm) hne
  · have : leafSpan = ⊥ := by
      unfold leafSpan
      rw [Submodule.span_eq_bot]
      rintro w ⟨v, hv, rfl⟩
      funext i
      exact leaf0 v hv i
    rw [this]
    simp
    norm_num
