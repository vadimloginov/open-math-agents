import OMAStatements.S_mo_220910
import Mathlib

-- Problem: mo-220910
-- Upstream: https://mathoverflow.net/questions/220910
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open SimpleGraph OMA.S_mo_220910
namespace OMA.Aux_mo_220910

lemma liftC {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (f : Fin m ↪ Fin n) (hf : ∀ i j, H.Adj i j → G.Adj (f i) (f j))
    {S} (h : H.IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨?_, by rw [Finset.card_map, h.2]⟩
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  exact hf i j (h.1 hi hj fun e => hab (congrArg f e))

lemma bound {n m s t : ℕ} (a : Arrows m s t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ¬ ∃ S, G.IsNClique (s+1) S) (q : ¬ ∃ S, Gᶜ.IsNClique t S)
    (v : Fin n) : G.degree v < m := by
  by_contra! h
  let U := G.neighborFinset v
  let f : Fin m ↪ Fin n :=
    ((Fin.castLEEmb (show m ≤ U.card from h)).trans
      (U.equivFin.symm.toEmbedding)).trans (Function.Embedding.subtype _)
  rcases a (G.comap f) with ⟨S,hS⟩ | ⟨S,hS⟩
  · apply p
    refine ⟨_, (liftC (G := G) f (fun _ _ e => e) hS).insert (a := v) ?_⟩
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    exact (G.mem_neighborFinset _ _).mp (U.equivFin.symm (Fin.castLEEmb h i)).property
  · exact q ⟨_, liftC (G := Gᶜ) (H := (G.comap f)ᶜ) f (fun _ _ e => ⟨f.injective.ne e.1, e.2⟩) hS⟩

lemma swap {n s t} (a : Arrows n s t) : Arrows n t s := by
  intro G
  simpa using (a Gᶜ).symm

lemma step {n m l s t : ℕ} (a : Arrows m s (t+1)) (b : Arrows l (s+1) t)
    (hn : m+l ≤ n ∨ (m+l = n+1 ∧ Odd n ∧ Odd (m-1))) (pos : 0 < n) :
    Arrows n (s+1) (t+1) := by
  classical
  intro G
  by_contra h
  rw [not_or] at h
  have d (v : Fin n) : G.degree v = m-1 ∧ Odd (G.degree v) ∧ Odd n := by
    have x := bound a G h.1 h.2 v
    have y := bound (swap b) Gᶜ h.2 (by simpa using h.1) v
    rw [degree_compl, Fintype.card_fin] at y
    rcases hn with z | ⟨z,u,w⟩
    · omega
    have e : G.degree v = m-1 := by omega
    exact ⟨e, e.symm ▸ w, u⟩
  have r := G.even_card_odd_degree_vertices
  simp [fun v => (d v).2.1] at r
  exact (Nat.not_even_iff_odd.mpr (d ⟨0,pos⟩).2.2) r

lemma base (n : ℕ) : Arrows n 2 n := by
  intro G
  by_cases h : ∃ x y, G.Adj x y
  · obtain ⟨x,y,e⟩ := h
    exact .inl ⟨_, (isNClique_singleton.mpr rfl).insert (a := x)
      (fun z hz => (Finset.mem_singleton.mp hz).symm ▸ e)⟩
  · refine .inr ⟨Finset.univ, ?_, by simp⟩
    exact fun x _ y _ ne => ⟨ne, fun e => h ⟨x,y,e⟩⟩

open scoped Fin.CommRing

def check {n : ℕ} [NeZero n] (D : List (Fin n)) : ℕ → List (Fin n) → Bool
  | 0, _ => false
  | k+1, L => L.all fun x => check D k (L.filter fun y => decide (y - x ∈ D))

lemma sound {n : ℕ} [NeZero n] (D : List (Fin n)) (k : ℕ) (L : List (Fin n))
    (ok : check D k L = true) {S : Finset (Fin n)} (size : S.card = k)
    (sub : ∀ x ∈ S, x ∈ L) (edges : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y-x ∈ D) : False := by
  induction k generalizing L S with
  | zero => simp [check] at ok
  | succ k ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [check, List.all_eq_true] at ok
    apply ih _ (ok x (sub x hx)) (S := S.erase x)
    · rw [Finset.card_erase_of_mem hx, size, Nat.add_sub_cancel]
    · intro y hy
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp hy
      exact List.mem_filter.mpr ⟨sub y m, decide_eq_true (edges x hx y m ne.symm)⟩
    · exact fun a ha b hb => edges a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)

lemma exclude {n m k : ℕ} [NeZero n] (D : List (Fin n)) (ok : check D k D = true)
    (f : Fin m ↪ Fin n) (G : SimpleGraph (Fin m))
    (edges : ∀ x y, G.Adj x y → f y - f x ∈ D)
    {S} (h : G.IsNClique (k+1) S) : False := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (h.2.symm ▸ Nat.succ_pos k : 0 < S.card)
  let g : Fin m ↪ Fin n := ⟨fun y => f y - f x, fun _ _ e => f.injective (sub_left_inj.mp e)⟩
  apply sound D k D ok (S := (S.erase x).map g)
  · rw [Finset.card_map, Finset.card_erase_of_mem hx, h.2, Nat.add_sub_cancel]
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨ne,m₁⟩ := Finset.mem_erase.mp ha
    exact edges x a (h.1 hx m₁ ne.symm)
  · intro a ha b hb ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
    change (f v - f x) - (f u - f x) ∈ D
    rw [sub_sub_sub_cancel_right]
    exact edges u v (h.1 (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
      (fun e => ne (congrArg g e)))

lemma least {n s t : ℕ} [NeZero n] (a : Arrows (n+1) (s+1) (t+1))
    (D E : List (Fin n)) (z : 0 ∉ D) (sym : ∀ x : Fin n, x ∈ D → -x ∈ D)
    (cover : ∀ x : Fin n, x ≠ 0 → x ∉ D → x ∈ E)
    (p : check D s D = true) (q : check E t E = true) :
    IsLeast {m | Arrows m (s+1) (t+1)} (n+1) := by
  refine ⟨a, ?_⟩
  intro m hm
  by_contra! h
  let f := Fin.castLEEmb (show m ≤ n by omega)
  let G : SimpleGraph (Fin m) := {
    Adj := fun x y => f y - f x ∈ D
    symm := ⟨fun x y e => by simpa using sym (f y - f x) e⟩
    loopless := ⟨fun x e => z (by simpa using (show f x - f x ∈ D from e))⟩ }
  change Arrows m (s+1) (t+1) at hm
  rcases hm G with ⟨_,u⟩ | ⟨_,u⟩
  · exact exclude D p f G (fun _ _ e => e) u
  · exact exclude E q f Gᶜ (fun x y e => cover _ (sub_ne_zero.mpr (f.injective.ne e.1.symm)) e.2) u

end OMA.Aux_mo_220910

open OMA.Aux_mo_220910

theorem OMA.solution : type_of% @OMA.S_mo_220910.main := by
  have a : Arrows 6 3 3 := step (base 3) (swap (base 3)) (by decide) (by decide)
  have b : Arrows 9 3 4 := step (base 4) a (by decide) (by decide)
  have c : Arrows 14 3 5 := step (base 5) b (by decide) (by decide)
  have d : Arrows 18 4 4 := step b (swap b) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply least (n := 5) a [1,4] [2,3] <;> decide
  · apply least (n := 8) b [1,4,7] [2,3,5,6] <;> decide
  · apply least (n := 13) c [1,5,8,12] [2,3,4,6,7,9,10,11] <;> decide
  · apply least (n := 17) d [1,2,4,8,9,13,15,16] [3,5,6,7,10,11,12,14] <;> decide
