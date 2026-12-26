import OMAStatements.S_arxiv_2502_18065
import Mathlib
-- ID: arxiv-2502.18065
-- UTC: 2026-12-26T14:32:30Z
-- SHA: 72beed9799d1c5cc08c3db0d646df601b44e3456
-- Model: GPT-6
-- The converse, from bounded flip-width to bounded merge-width, remains open here.
open OMA.S_arxiv_2502_18065

set_option maxHeartbeats 2400000 in
theorem OMA.partial_1 {V : Type} [Fintype V] (G : SimpleGraph V) (r k : ℕ)
    (h : HasMergeWidth G (r+r) k) :
    HasFlipWidth G r ((k+2)*2^(k+1)) := by
  classical
  intro start
  let : Nonempty V := ⟨start⟩
  let K := (k+2)*2^(k+1)
  have localFlip (R : SimpleGraph V) (P : V → V) (S : Set V)
      (hs : S.ncard ≤ k+1) (hu : UniformUnresolved G R P) :
      ∃ H, IsFlip G H K ∧ ∀ x y, P x ∈ S → H.Adj x y → R.Adj x y := by
    obtain ⟨b,hb⟩ := hu
    let B (a c : V) := b a c && b c a
    have sym (x y : V) : B x y = B y x := Bool.and_comm _ _
    let C := Option S × (S → Bool)
    let code (x : V) : C := (if h : P x ∈ S then some ⟨P x,h⟩ else none,
      fun i => B i.val (P x))
    let rep := Function.invFun code
    let Q (x : V) := rep (code x)
    have eq (x : V) : code (Q x) = code x := Function.apply_invFun_apply
    let f (x y : V) := B (P x) (P y)
    let H : SimpleGraph V := {
      Adj := fun x y => x ≠ y ∧ (if f (Q x) (Q y) then ¬ G.Adj x y else G.Adj x y)
      symm := ⟨by
        intro x y hxy
        refine ⟨Ne.symm hxy.1, ?_⟩
        have e : f (Q y) (Q x) = f (Q x) (Q y) := sym _ _
        rw [e, G.adj_comm y x]
        exact hxy.2⟩
      loopless := ⟨fun x hx => hx.1 rfl⟩ }
    refine ⟨H, ⟨Q, f, ?_, fun x y hxy => and_iff_right hxy⟩, ?_⟩
    · have hq : Set.range Q ⊆ Set.range rep := fun _ ⟨x,hx⟩ => ⟨code x,hx⟩
      calc
        _ ≤ (Set.range rep).ncard := Set.ncard_le_ncard hq
        _ ≤ Nat.card C := by
          rw [← Set.image_univ]
          simpa using (Set.ncard_image_le (s := Set.univ) (f := rep))
        _ = (S.ncard+1)*2^S.ncard := by
          simp [C, Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
        _ ≤ K := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hs)
    · intro x y hx hxy
      by_contra hn
      have ex := congrArg Prod.fst (eq x)
      simp only [code, dif_pos hx] at ex
      have px : P (Q x) = P x := by
        split at ex <;> simp_all only [Option.some.injEq, Subtype.mk.injEq, reduceCtorEq]
      have ey := congrFun (congrArg Prod.snd (eq y)) (⟨P x,hx⟩ : S)
      change B (P x) (P (Q y)) = B (P x) (P y) at ey
      have e : f (Q x) (Q y) = true ↔ G.Adj x y := by
        unfold f
        rw [px, ey]
        simp only [B, Bool.and_eq_true, ← hb x y hxy.1 hn,
          ← hb y x (Ne.symm hxy.1) (fun h => hn h.symm), G.adj_comm y x, and_self]
      have z := hxy.2
      split at z <;> tauto
  obtain ⟨t,P,R,hinj,hlast,hu,hw⟩ := h
  let D (i : Fin (t+1)) : SimpleGraph V := if i = 0 then ⊥ else R i
  have hd (i : Fin (t+1)) : UniformUnresolved G (D i) (P i) := by
    by_cases h0 : i = 0
    · subst i
      refine ⟨fun a b => decide (G.Adj (Function.invFun (P 0) a)
        (Function.invFun (P 0) b)), ?_⟩
      intro x y _ _
      simp [Function.leftInverse_invFun hinj x, Function.leftInverse_invFun hinj y]
    · simpa [D,h0] using hu i
  have play (i : Fin (t+1)) (A : SimpleGraph V) (v : V)
      (S : Set V) (hs : S.ncard ≤ k+1)
      (cover : ∀ w, Within A r v w → ∀ x, Within (D i) r w x → P i x ∈ S) :
      WinsIn G r K (i.val+1) A v := by
    induction i using Fin.induction generalizing A v S with
    | zero =>
      obtain ⟨H,hf,he⟩ := localFlip _ _ S hs (hd 0)
      rw [WinsIn]
      refine ⟨H,hf,fun w hw' => Or.inl (fun z hz => ?_)⟩
      have hh := he w z (cover w hw' w ⟨.nil, by simp⟩) hz
      simpa [D] using hh
    | succ i ih =>
      obtain ⟨H,hf,he⟩ := localFlip _ _ S hs (hd i.succ)
      rw [WinsIn]
      refine ⟨H,hf,?_⟩
      intro w hw'
      right
      apply ih H w _ (Nat.le_succ_of_le ((hw i).2.2 w))
      intro u hu' x hx
      refine ⟨x, ?_, rfl⟩
      have sub : D i.castSucc ≤ R i.succ := by
        unfold D
        split
        · exact bot_le
        · exact (hw i).1
      have reach : Within (D i.succ) r w u := by
        obtain ⟨p,hp⟩ := hu'
        suffices aux : ∀ a b (q : H.Walk a b) (l : ℕ),
            Within (D i.succ) l w a → l + q.length ≤ r →
            Within (D i.succ) r w b from
          aux w u p 0 ⟨.nil,by simp⟩ (by simpa)
        intro a b q
        induction q with
        | nil =>
          rintro l ⟨p',hp'⟩ hlen
          exact ⟨p',by omega⟩
        | @cons a b c e q ihq =>
          rintro l ⟨p',hp'⟩ hlen
          rw [SimpleGraph.Walk.length_cons] at hlen
          have edge := he a b (cover w hw' a ⟨p',by omega⟩) e
          apply ihq (l+1) _ (by omega)
          exact ⟨p'.append (.cons edge .nil), by simp; omega⟩
      rw [show D i.succ = R i.succ by simp [D]] at reach
      obtain ⟨p,hp⟩ := reach
      obtain ⟨q,hq⟩ := hx
      exact ⟨p.append (q.mapLe sub), by simp; omega⟩
  exact ⟨t+1, play (Fin.last t) G start {P (Fin.last t) start}
    (by simp) (fun _ _ x _ => hlast x start)⟩
