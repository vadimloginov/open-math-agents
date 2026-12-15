import OMAStatements.S_mo_232169
import Mathlib

-- Problem: mo-232169
-- Upstream: https://mathoverflow.net/questions/232169
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_232169
open OMA.S_mo_232169

theorem total {a b n : ℕ} (x : SymMono (a+b) n) :
    symFiltDeg a b n x + (∑ i : Fin b, x.val (Fin.natAdd a i)) = n := by
  unfold symFiltDeg
  rw [← Fin.sum_univ_add]
  exact x.property

def splitMono (a b n p : ℕ) (hp : p ≤ n) :
    SymSlice a b n p ≃ SymMono a p × SymMono b (n-p) where
  toFun x := (⟨fun i => x.val.val (Fin.castAdd b i), x.property⟩,
    ⟨fun i => x.val.val (Fin.natAdd a i), by
      have h := total (a := a) (b := b) x.val
      rw [x.property] at h
      exact Nat.eq_sub_of_add_eq' h⟩)
  invFun y := ⟨⟨Fin.append y.1.val y.2.val, by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, y.1.property, y.2.property,
      Nat.add_sub_of_le hp]⟩, by
        simp only [symFiltDeg, Fin.append_left, y.1.property]⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact Fin.append_left _ _ j
    · intro j
      exact Fin.append_right _ _ j
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Fin.append_left _ _ i
    · apply Subtype.ext
      funext i
      exact Fin.append_right _ _ i

theorem sumAmple {X : Type} {T : X → X → X} {S : ℕ → X → X} {G : X → Prop}
    {A B D : X} (O : X)
    (mul : ∀ a b, G a → G b → G (T a b))
    (swap : ∀ a b c, G (T (T a b) c) ↔ G (T (T a c) b))
    (unit : ∀ a, G (T O a) ↔ G a)
    (dec : ∀ F n, G (T F (S n D)) ↔ ∀ p : ℕ, p ≤ n → G (T (T F (S p A)) (S (n-p) B)))
    (ha : IsHartshorneAmple T S G A) (hb : IsHartshorneAmple T S G B) :
    IsHartshorneAmple T S G D := by
  intro F
  obtain ⟨a, h⟩ := ha F
  obtain ⟨b, k⟩ := hb O
  choose u hu using fun p : ℕ => hb (T F (S p A))
  choose v hv using fun q : ℕ => ha (T F (S q B))
  refine ⟨a + b + (Finset.range a).sup u + (Finset.range b).sup v, ?_⟩
  intro n hn
  apply (dec F n).mpr
  intro p hp
  by_cases pa : p < a
  · have l : u p ≤ (Finset.range a).sup u := Finset.le_sup (Finset.mem_range.mpr pa)
    exact hu p _ (by omega)
  by_cases qb : n-p < b
  · have l : v (n-p) ≤ (Finset.range b).sup v := Finset.le_sup (Finset.mem_range.mpr qb)
    exact (swap _ _ _).mpr (hv (n-p) p (by omega))
  exact mul _ _ (h p (by omega)) ((unit _).mp (k _ (by omega)))

theorem liftFil {X : Type} {R : X → X → X → Prop} {Z : X} (P : X → Prop)
    (hz : P Z) (step : ∀ a b c, R a b c → P a → P c → P b)
    {k : ℕ} {Q : Fin k → X} {B : X} (hf : HasFiltration R Z k Q B)
    (hq : ∀ j, P (Q j)) : P B := by
  induction k generalizing B with
  | zero =>
    rw [HasFiltration] at hf
    exact hf.symm ▸ hz
  | succ k ih =>
    rw [HasFiltration] at hf
    obtain ⟨A, h, r⟩ := hf
    exact step _ _ _ r (ih h (fun j => hq j.succ)) (hq 0)

end OMA.Aux_mo_232169

open OMA.S_mo_232169 OMA.Aux_mo_232169

theorem OMA.solution : type_of% @OMA.S_mo_232169.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b n
    have bound (x : SymMono (a+b) n) : symFiltDeg a b n x ≤ n :=
      Nat.le.intro (total x)
    refine ⟨bound, ?_, ?_⟩
    · intro p hp
      let e := splitMono a b n p hp
      exact ⟨e, e.symm, e.left_inv, e.right_inv⟩
    · let d : SymMono (a+b) n → Fin (n+1) :=
        fun x => ⟨_, Nat.lt_succ_of_le (bound x)⟩
      let fiber (p : Fin (n+1)) : {x // d x = p} ≃ SymSlice a b n p.val :=
        Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)
      let e := (Equiv.sigmaFiberEquiv d).symm.trans (Equiv.sigmaCongrRight
        (fun p => (fiber p).trans (splitMono a b n p.val (Nat.le_of_lt_succ p.isLt))))
      exact ⟨e, e.symm, e.left_inv, e.right_inv⟩
  · intro X O T S G A B D mul swap unit dec left right
    constructor
    · intro h
      constructor
      · intro F
        obtain ⟨N, k⟩ := h F
        refine ⟨N, fun n hn => (left F n).mp ?_⟩
        simpa only [Nat.sub_self] using (dec F n).mp (k n hn) n le_rfl
      · intro F
        obtain ⟨N, k⟩ := h F
        exact ⟨N, fun n hn => (right F n).mp ((dec F n).mp (k n hn) 0 (Nat.zero_le n))⟩
    · exact fun h => sumAmple O mul swap unit dec h.1 h.2
  · intro X O Z T S R G V gz vz vs gs mul swap unit sums crit
    have extAmple (A E B : X) (ha : IsHartshorneAmple T S G A)
        (hb : IsHartshorneAmple T S G B) (he : IsBundleExt T S R Z A E B) :
        IsHartshorneAmple T S G E ∧ IsCohAmple T S V E := by
      obtain ⟨D, dec, van⟩ := sums A B
      have hd := sumAmple O mul swap unit dec ha hb
      suffices h : IsHartshorneAmple T S G E from ⟨h, crit E h⟩
      intro F
      obtain ⟨a, h⟩ := hd F
      obtain ⟨b, k⟩ := crit D hd F
      refine ⟨max a b, ?_⟩
      intro n hn
      have gen := (dec F n).mp (h n (le_trans (le_max_left _ _) hn))
      have v := van F n 1 le_rfl (k n (le_trans (le_max_right _ _) hn) 1 le_rfl)
      exact (liftFil (fun Y => G Y ∧ V 1 Y) ⟨gz, vz 1 le_rfl⟩
        (fun _ _ _ r l t => ⟨gs _ _ _ r l.1 t.1 l.2, vs _ _ _ r 1 le_rfl l.2 t.2⟩)
        (he F n) (fun j => ⟨gen j.val (Nat.le_of_lt_succ j.isLt),
          v j.val (Nat.le_of_lt_succ j.isLt)⟩)).1
    refine ⟨extAmple, ?_⟩
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm Q E hq he
      cases m with
      | zero =>
        rw [IsIteratedExt] at he
        rw [he]
        exact ⟨hq 0, crit _ (hq 0)⟩
      | succ m =>
        rw [IsIteratedExt] at he
        obtain ⟨A, h, r⟩ := he
        exact extAmple _ _ _ (ih (by omega) _ A (fun j => hq j.castSucc) h).1
          (hq (Fin.last _)) r
