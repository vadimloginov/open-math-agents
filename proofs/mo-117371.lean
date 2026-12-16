import OMAStatements.S_mo_117371
import Mathlib

-- Problem: mo-117371
-- Upstream: https://mathoverflow.net/questions/117371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_117371
open OMA.S_mo_117371

lemma encode (p : Nat → Prop) (n : Nat) :
    ∃ s : Nat, ∀ i, s.testBit i = true ↔ i < n ∧ p i := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases h : p n
    · refine ⟨s ||| 2 ^ n, fun i => ?_⟩
      simp only [Nat.testBit_or, Bool.or_eq_true, hs, Nat.testBit_two_pow,
        decide_eq_true_eq]
      by_cases e : n = i
      · subst i
        simp [h]
      · rw [show i < n + 1 ↔ i < n by omega]
        simp [e]
    · refine ⟨s, fun i => ?_⟩
      rw [hs]
      by_cases e : n = i
      · subst i
        simp [h]
      · rw [show i < n + 1 ↔ i < n by omega]

lemma subsetCode (a : Nat) (p : Nat → Prop) :
    ∃ s : Nat, ∀ i : Nat, ackermannStruct.mem i s ↔ ackermannStruct.mem i a ∧ p i := by
  obtain ⟨s, hs⟩ := encode (fun i => ackermannStruct.mem i a ∧ p i) a
  refine ⟨s, fun i => ?_⟩
  have hi := hs i
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hi
  refine hi.trans ⟨And.right, fun hp => ⟨?_, hp⟩⟩
  by_contra! h
  have hm : a / 2 ^ i % 2 = 1 := hp.1
  rw [Nat.div_eq_of_lt (lt_of_le_of_lt h (Nat.lt_two_pow_self))] at hm
  contradiction

lemma godel (T : TheorySystem) (P : ProvabilityLogic T)
    (hc : T.Consistent) (h : T.Provable P.Con) : False := by
  obtain ⟨G, hf, hr⟩ := P.diag_neg_box
  have compose {A B C : T.Sent} (f : T.Provable (T.imp A B))
      (g : T.Provable (T.imp B C)) : T.Provable (T.imp A C) :=
    T.mp (T.mp (T.s_ax A B C) (T.mp (T.k_ax (T.imp B C) A) g)) f
  have u := T.mp (P.hbl2 G (T.not (P.Box G))) (P.hbl1 hf)
  have v := compose u (P.hbl2 (P.Box G) T.bot)
  have w := T.mp (T.mp (T.s_ax (P.Box G) (P.Box (P.Box G)) (P.Box T.bot)) v)
    (P.hbl3 G)
  have g := T.mp hr (compose w h)
  exact hc (T.mp (T.mp hf g) (P.hbl1 g))

lemma liftStage (n : Nat) :
    ∃ f : TypeStage n → TypeStage (n + 1), ∀ x y, f x = f y → x = y := by
  rw [TypeStage]
  refine ⟨fun x y => x = y, fun x y h => ?_⟩
  exact Eq.mpr (congrFun h y) rfl

end OMA.Aux_mo_117371

open OMA.S_mo_117371 OMA.Aux_mo_117371

theorem OMA.solution : type_of% @OMA.S_mo_117371.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨godel, ?_⟩, liftStage, ?_, ?_, ?_⟩
  · exact fun _ _ _ h sep φ hφ => sep φ (hφ.trans h)
  · exact fun _ => ⟨fun h _ φ _ => h φ, fun h φ => h _ φ le_rfl⟩
  · intro M φ diff sep a env
    obtain ⟨b, hb⟩ := sep a env
    obtain ⟨d, hd⟩ := diff a b
    refine ⟨d, fun x => ?_⟩
    rw [hd, hb, Sat, Sat]
    tauto
  · intro M φ ψ inter f g a env
    obtain ⟨b, hb⟩ := f a env
    obtain ⟨c, hc⟩ := g a env
    obtain ⟨d, hd⟩ := inter b c
    refine ⟨d, fun x => ?_⟩
    rw [hd, hb, hc, Sat]
    tauto
  · intro φ ψ b h k
    unfold IsDelta0 at *
    simp [levyRank, h, k]
  · exact fun φ _ a env => subsetCode a (fun x => Sat ackermannStruct (extendEnv x env) φ)
  · exact fun a b => subsetCode a (fun x => ¬ ackermannStruct.mem x b)
  · exact fun a b => subsetCode a (fun x => ackermannStruct.mem x b)
  · exact True.intro
  · intro k
    cases k <;> simp [NatStar.isStandard, NatStar.succ]
  · exact fun _ => True.intro
  · exact fun h => h (.inr 0)
  · intro x
    cases x <;> simp [NatStar.lt]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [NatStar.lt] <;> omega
  · intro x y
    cases x <;> cases y <;> simp [NatStar.lt, NatStar.isStandard]
  · intro W h
    have c : ∀ n, (W.level n).Consistent := fun n hn => h ⟨n, hn⟩
    have strict := fun n => godel (W.level n) (W.hbl n) (c n)
    have union : ∀ k, W.UnionProv (W.hbl k).Con := fun k => ⟨_, W.step_con k⟩
    exact ⟨c, fun n => ⟨W.step_con n, strict n⟩,
      fun n => ⟨_, union n, strict n⟩, union⟩
  · intro n
    rw [TypeStage]
    rintro ⟨f, hf⟩
    obtain ⟨x, hx⟩ := hf (fun x => ¬ f x x)
    exact iff_not_self (Iff.of_eq (congrFun hx x))
  · intro n
    induction n with
    | zero => exact ⟨id, fun _ _ h => h⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨g, hg⟩ := liftStage (n + 1)
      exact ⟨g ∘ f, fun x y h => hf x y (hg _ _ h)⟩
  · intro W wf base h
    exact ⟨fun _ _ le _ p => W.mono le p,
      fun n => ⟨fun R p => W.mono (Nat.zero_le n) (h R p), fun _ p => ⟨n, p⟩⟩,
      fun R p => ⟨0, h R p⟩⟩
