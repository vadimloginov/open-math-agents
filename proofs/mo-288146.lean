import OMAStatements.S_mo_288146
import Mathlib

-- Problem: mo-288146
-- Upstream: https://mathoverflow.net/questions/288146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_288146
namespace OMA.Aux_mo_288146

lemma upper (d : Nat) (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (h : SatisfiesSupport C M) (i : Int) (hi : 0 < i) : C.suppDim M i = none := by
  specialize h i
  cases e : C.suppDim M i with
  | none => rfl
  | some s =>
    rw [e] at h
    change (s : Int) ≤ -i at h
    omega

lemma low (d : Nat) (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (h : SatisfiesSupport C (C.dual M)) (i : Int) (hi : i < -(d : Int)) :
    C.suppDim M i = none := by
  rw [← C.suppDim_dual_dual]
  obtain ⟨a, b, hb⟩ := C.bounded (C.dual M)
  suffices ∀ (n : Nat) (a : Int) (N : C.Obj), SatisfiesSupport C N →
      (∀ j : Int, j < a ∨ a + n ≤ j → C.suppDim N j = none) →
      C.suppDim (C.dual N) i = none by
    exact this (b + 1 - a).toNat a _ h (fun j hj => hb j (by omega))
  intro n
  induction n with
  | zero =>
    intro a N _ hn
    exact C.dual_zero_sheaf N (fun j => hn j (by omega)) i
  | succ n ih =>
    intro a N hs hn
    apply C.trunc_dual_exact_mid N a i (fun j hj => hn j (.inl hj))
    · apply ih (a + 1)
      · intro j
        rw [C.suppDim_truncGt]
        split
        · exact hs j
        · trivial
      · intro j hj
        rw [C.suppDim_truncGt]
        split
        · exact hn j (by omega)
        · rfl
    · rw [C.suppDim_dual_shift]
      cases e : C.suppDim N a with
      | none =>
        apply C.dual_zero_sheaf
        intro j
        simp [C.suppDim_cohAt, e]
      | some s =>
        have hd := C.suppDim_le_dim N a s e
        specialize hs a
        rw [e] at hs
        change (s : Int) ≤ -a at hs
        apply C.dual_sheaf_vanish_low _ s
        · intro j hj
          simp [C.suppDim_cohAt, hj]
        · simp [C.suppDim_cohAt, e]
        · omega

inductive X where
  | nil
  | atom (j : Int) (s : Fin 2)

open X

def dim : X → Int → Option Nat
  | nil, _ => none
  | atom j s, i => if i = j then some s.val else none

def D : X → X
  | nil => nil
  | atom j s => atom (-j - 2 * (s.val : Int)) s

def sh : X → Int → X
  | nil, _ => nil
  | atom j s, m => atom (j - m) s

def co : X → Int → X
  | nil, _ => nil
  | atom j s, a => if j = a then atom 0 s else nil

def tr : X → Int → X
  | nil, _ => nil
  | atom j s, a => if a < j then atom j s else nil

def ctx : ConstructibleVerdierCtx 1 where
  Obj := X
  suppDim := dim
  dual := D
  shift := sh
  cohAt := co
  truncGt := tr
  IsShortExactSheaf := fun S F Q => S = atom 0 0 ∧ F = atom 0 0 ∧ Q = nil
  suppDim_le_dim := by
    rintro (_ | ⟨j,t⟩) i s h <;> simp [dim] at h
    omega
  bounded := by
    rintro (_ | ⟨j,t⟩)
    · exact ⟨0, 0, fun _ _ => rfl⟩
    · exact ⟨j, j, fun i h => if_neg (by omega)⟩
  suppDim_shift := by
    rintro (_ | ⟨j,t⟩) m i <;> simp [dim, sh, eq_sub_iff_add_eq]
  suppDim_dual_dual := by
    rintro (_ | ⟨j,t⟩) i <;> simp [dim, D]
  suppDim_dual_shift := by
    rintro (_ | ⟨j,t⟩) m i <;> simp [dim, D, sh]
    split_ifs <;> first | rfl | omega
  suppDim_cohAt := by
    rintro (_ | ⟨j,t⟩) a i <;> simp [dim, co]
    split_ifs <;> simp_all [eq_comm]
  suppDim_truncGt := by
    rintro (_ | ⟨j,t⟩) a i <;> simp [dim, tr]
    split_ifs <;> simp_all <;> omega
  dual_sheaf_vanish_pos := by
    rintro (_ | ⟨j,t⟩) h p hp
    · rfl
    have hj : j = 0 := by
      by_contra hn
      simpa [dim] using h j hn
    exact if_neg (by omega)
  dual_sheaf_vanish_low := by
    rintro (_ | ⟨j,t⟩) s _ h p hp <;> simp [dim] at h
    exact if_neg (by omega)
  dual_zero_sheaf := by
    rintro (_ | ⟨j,t⟩) h p
    · rfl
    simpa [dim] using h j
  dual_point_sheaf_nonzero := by
    rintro (_ | ⟨j,t⟩) _ h <;> simp [dim] at h
    simp [dim, D, ← h.1, h.2]
  trunc_dual_exact_mid := by
    rintro (_ | ⟨j,t⟩) a i h ht hc
    · rfl
    have hj : a ≤ j := by
      by_contra! hn
      simpa [dim] using h j hn
    rcases hj.eq_or_lt with he | he
    · subst j
      simpa [co, sh] using hc
    · simpa [tr, he] using ht
  trunc_dual_exact_right := by
    rintro (_ | ⟨j,t⟩) a i _ h _
    · rfl
    by_cases he : j = a
    · subst j
      simpa [co, sh] using h
    · simp [co, he, sh, D, dim]
  ses_concentrated := by
    rintro _ _ _ ⟨rfl,rfl,rfl⟩
    simp [dim]
  ses_dual_exact := by
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ h _
    exact h

lemma supported (j : Int) (s : Fin 2) (h : (s.val : Int) ≤ -j) :
    SatisfiesSupport ctx (atom j s) := by
  intro i
  change suppDimLe (dim (atom j s) i) (-i)
  by_cases e : i = j
  · subst i
    simpa [dim, suppDimLe] using h
  · simp [dim, e, suppDimLe]

end OMA.Aux_mo_288146

open OMA.Aux_mo_288146 OMA.Aux_mo_288146.X

theorem OMA.solution : type_of% @OMA.S_mo_288146.main := by
  refine ⟨upper, low, ?_, ?_⟩
  · intro C M h
    have hl := low 1 C M h.2
    have hu := upper 1 C M h.1
    have ht : C.suppDim (C.dual (C.truncGt M (-1))) (1 + 1) = none := by
      apply C.dual_sheaf_vanish_pos _ _ _ (by decide)
      intro i hi
      rw [C.suppDim_truncGt]
      split
      · exact hu i (by omega)
      · rfl
    have hz := C.trunc_dual_exact_right M (-1) 1 (fun j hj => hl j (by omega))
      (upper 1 C _ h.2 1 (by decide)) ht
    rw [C.suppDim_dual_shift] at hz
    norm_num at hz
    refine ⟨?_, by simpa using h.1 0, hz, ?_⟩
    · intro i hi hi'
      by_cases hp : 0 < i
      · exact hu i hp
      · exact hl i (by omega)
    · rintro ⟨S, Q, he, hs⟩
      obtain ⟨hS, _, hQ⟩ := C.ses_concentrated _ _ _ he
      exact C.dual_point_sheaf_nonzero S hS hs
        (C.ses_dual_exact _ _ _ he hz (C.dual_sheaf_vanish_pos Q hQ 1 (by decide)))
  · refine ⟨ctx, atom (-1) 1, atom 0 0, atom (-1) 0,
      ⟨supported _ _ (by decide), supported (-(-1) - 2 * ((1 : Fin 2).val : Int)) 1 (by decide)⟩, rfl, rfl,
      ⟨supported _ _ (by decide), supported (-0 - 2 * ((0 : Fin 2).val : Int)) 0 (by decide)⟩, rfl, rfl,
      supported _ _ (by decide), ?_, ?_, ?_⟩
    · intro i hi _
      exact if_neg hi
    · exact ⟨atom 0 0, nil, ⟨rfl, rfl, rfl⟩, rfl⟩
    · intro h
      have hn := upper 1 ctx _ h.2 1 (by decide)
      change some 0 = (none : Option Nat) at hn
      contradiction
