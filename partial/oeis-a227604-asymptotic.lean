import OMAStatements.S_oeis_a227604_asymptotic
-- oeis-a227604-asymptotic
-- 2026-12-23T04:31:11Z
-- 6b3da971f56d83d223abc7640e93a4e2397571e7
-- Model: GPT-6
-- First-step recurrence. The sharp asymptotic estimate for the resulting counts remains open here.

open OMA.S_oeis_a227604_asymptotic
namespace A227604
variable {n : ℕ}

abbrev Paths (u : Fin n → ℕ) :=
  {l : List (Fin n → ℕ) //
    l.head? = some u ∧ l.getLast? = some (fun _ => 0) ∧
      (∀ v ∈ l, Monotone v) ∧ l.IsChain Step}

abbrev Next (u : Fin n → ℕ) :=
  {v : Fin n → ℕ // Step u v ∧ Monotone v}

lemma down {u v : Fin n → ℕ} (h : Step u v) : v < u := by
  obtain ⟨i, hi, hj⟩ := h
  refine lt_of_le_not_ge (fun j => ?_) (fun h => hi.not_ge (h i))
  by_cases e : j = i
  · exact e.symm ▸ hi.le
  · exact (hj j e).le

instance (u : Fin n → ℕ) : Finite (Next u) :=
  Finite.of_injective (fun v : Next u => (⟨v.val, (down v.property.1).le⟩ : Set.Iic u))
    (fun _ _ h => Subtype.ext (congrArg (fun z : Set.Iic u => z.val) h))

noncomputable instance (u : Fin n → ℕ) : Fintype (Next u) := Fintype.ofFinite _

def prepend {u : Fin n → ℕ} (hu : Monotone u) :
    (Σ v : Next u, Paths v.val) → Paths u := by
  intro z
  refine ⟨u :: z.2.val, ?_⟩
  revert z
  rintro ⟨⟨v,hv,mv⟩,⟨l,h1,h2,h3,h4⟩⟩
  cases l with
  | nil => simp at h1
  | cons w t =>
    change some w = some v at h1
    have := Option.some.inj h1
    subst w
    exact ⟨rfl, by simpa only [List.getLast?_cons_cons] using h2,
      List.forall_mem_cons.mpr ⟨hu,h3⟩, List.isChain_cons_cons.mpr ⟨hv,h4⟩⟩

noncomputable def splitPath {u : Fin n → ℕ} (hu : Monotone u) (hz : u ≠ 0) :
    (Σ v : Next u, Paths v.val) ≃ Paths u := by
  apply Equiv.ofBijective (prepend hu)
  constructor
  · rintro ⟨⟨v,hv,mv⟩,⟨l,hl⟩⟩ ⟨⟨w,hw,mw⟩,⟨k,hk⟩⟩ h
    cases l with
    | nil => simp at hl
    | cons x l =>
      cases k with
      | nil => simp at hk
      | cons y k =>
        simp only [List.head?_cons, Option.some.injEq] at hl hk
        obtain ⟨rfl,_⟩ := hl
        obtain ⟨rfl,_⟩ := hk
        have e := congrArg Subtype.val h
        change u :: x :: l = u :: y :: k at e
        simp at e
        obtain ⟨rfl,rfl⟩ := e
        rfl
  · rintro ⟨l,hl,he,hm,hc⟩
    cases l with
    | nil => simp at hl
    | cons x t =>
      obtain rfl := Option.some.inj hl
      cases t with
      | nil => exact (hz (Option.some.inj he)).elim
      | cons v t =>
        obtain ⟨_,mt⟩ := List.forall_mem_cons.mp hm
        obtain ⟨hs,ht⟩ := List.isChain_cons_cons.mp hc
        exact ⟨⟨⟨v,hs,mt v (by simp)⟩,⟨v::t,rfl,by simpa using he,mt,ht⟩⟩,rfl⟩

lemma zeroPath (l : Paths (0 : Fin n → ℕ)) : l.val = [0] := by
  obtain ⟨l,h,_,_,hc⟩ := l
  cases l with
  | nil => simp at h
  | cons x t =>
    have ex : x = 0 := Option.some.inj h
    subst x
    cases t with
    | nil => rfl
    | cons v t =>
      obtain ⟨i,hi,_⟩ := (List.isChain_cons_cons.mp hc).1
      exact (Nat.not_lt_zero _ hi).elim

lemma finPaths (u : Fin n → ℕ) (hu : Monotone u) : Finite (Paths u) := by
  by_cases hz : u = 0
  · subst u
    have : Subsingleton (Paths (0 : Fin n → ℕ)) :=
      ⟨fun a b => Subtype.ext ((zeroPath a).trans (zeroPath b).symm)⟩
    infer_instance
  have : ∀ v : Next u, Finite (Paths v.val) :=
    fun v => finPaths v.val v.property.2
  exact Finite.of_equiv _ (splitPath hu hz)
termination_by ∑ i, u i
decreasing_by
  have h := v.property.1
  obtain ⟨i,hi,_⟩ := v.property.1
  exact Finset.sum_lt_sum (fun j _ => (down h).le j) ⟨i,Finset.mem_univ _,hi⟩

end A227604
open A227604

theorem OMA.partial_1 {n : ℕ} (u : Fin n → ℕ) (hu : Monotone u) (hz : u ≠ 0) :
    Nat.card (Paths u) = ∑ v : Next u, Nat.card (Paths v.val) := by
  have : ∀ v : Next u, Finite (Paths v.val) :=
    fun v => finPaths v.val v.property.2
  exact (Nat.card_congr (splitPath hu hz).symm).trans Nat.card_sigma

theorem OMA.partial_2 (n : ℕ) (hn : 0 < n) :
    a n = ∑ v : Next (fun _ : Fin n => 7), Nat.card (Paths v.val) := by
  apply OMA.partial_1 _ monotone_const
  intro h
  have he : (7 : ℕ) = 0 := congrFun h ⟨0,hn⟩
  contradiction
