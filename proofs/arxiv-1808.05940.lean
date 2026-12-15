import OMAStatements.S_arxiv_1808_05940
import Mathlib

-- Problem: arxiv-1808.05940
-- Upstream: https://arxiv.org/abs/1808.05940
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_arxiv_1808_05940
open OMA.S_arxiv_1808_05940
variable {H G : FinGraph} {n : ℕ}

lemma inj (v : Fin n) : Function.Injective (skipIdx v) := by
  intro i j h
  unfold skipIdx at h
  apply Fin.ext
  split at h <;> split at h <;> simp only [Fin.mk.injEq] at h <;> omega

lemma avoid (v : Fin n) (i : Fin (n-1)) : skipIdx v i ≠ v := by
  unfold skipIdx
  split <;> intro e <;> apply_fun Fin.val at e <;> simp only at e <;> omega

lemma liftV {v a : Fin n} (h : a ≠ v) : ∃ i, skipIdx v i = a := by
  by_cases e : a.val < v.val
  · exact ⟨⟨a.val, by omega⟩, by simp [skipIdx,e]⟩
  · refine ⟨⟨a.val-1, by omega⟩, ?_⟩
    unfold skipIdx
    split <;> rename_i hh <;> simp only at hh <;> apply Fin.ext <;> simp <;> omega

lemma factor {α : Type} (v : Fin n) {f : α → Fin n} (hf : Function.Injective f)
    (h : ∀ i, f i ≠ v) :
    ∃ g : α → Fin (n-1), Function.Injective g ∧ ∀ i, skipIdx v (g i) = f i := by
  choose g hg using fun i => liftV (h i)
  exact ⟨g, fun i j e => hf (by rw [← hg, ← hg j,e]), hg⟩

lemma emb {G : FinGraph} (f : Fin H.n → Fin G.n) (hf : Function.Injective f)
    (ha : ∀ i j, H.adj i j = G.adj (f i) (f j)) : IsMinor H G := by
  by_cases hs : Function.Surjective f
  · let e := Equiv.ofBijective f ⟨hf,hs⟩
    exact .iso ⟨f,e.symm,e.symm_apply_apply,e.apply_symm_apply,ha⟩
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨v,hv⟩ := hs
  obtain ⟨g,hg,eg⟩ := factor v hf hv
  refine .trans (emb (G := delVertex G v) g hg ?_) (.delVertex v)
  intro i j
  change _ = G.adj (skipIdx v (g i)) (skipIdx v (g j))
  rw [eg,eg,ha]
termination_by G.n
decreasing_by change G.n - 1 < G.n; have := v.isLt; omega

lemma cut (v : Fin G.n) (f : Fin H.n → Fin G.n) (hf : Function.Injective f)
    (ha : ∀ i j, H.adj i j = G.adj (f i) (f j)) (hv : ∀ i, f i ≠ v) :
    IsMinor H (delVertex G v) := by
  obtain ⟨g,hg,eg⟩ := factor v hf hv
  refine emb g hg fun i j => ?_
  change _ = G.adj (skipIdx v (g i)) (skipIdx v (g j))
  rw [eg,eg,ha]

lemma planar (m : IsMinor H G) (p : IsPlanar G) : IsPlanar H :=
  ⟨fun h => p.1 (.trans h m),fun h => p.2 (.trans h m)⟩

lemma subApex (f : Fin H.n → Fin G.n) (hf : Function.Injective f)
    (ha : ∀ i j, H.adj i j = G.adj (f i) (f j)) (p : IsApex G) : IsApex H := by
  rcases p with p | ⟨v,p⟩
  · exact .inl (planar (emb f hf ha) p)
  by_cases h : ∃ i, f i = v
  · obtain ⟨i,rfl⟩ := h
    exact .inr ⟨i,planar (cut (H := delVertex H i) _ (f ∘ skipIdx i)
      (hf.comp (inj i)) (fun _ _ => ha _ _) (fun j e => avoid i j (hf e))) p⟩
  push Not at h
  exact .inl (planar (cut v f hf ha h) p)

lemma edgeA (u v w : Fin G.n) (p : IsPlanar (delVertex G w)) :
    IsApex (delEdge G u v) := by
  right
  refine ⟨w,?_⟩
  by_cases hu : u = w
  · apply planar _ p
    refine emb id Function.injective_id ?_
    dsimp only [delVertex,delEdge,id]
    intro i j
    simp [hu,avoid]
  by_cases hv : v = w
  · apply planar _ p
    refine emb id Function.injective_id ?_
    dsimp only [delVertex,delEdge,id]
    intro i j
    simp [hv,avoid]
  obtain ⟨a,rfl⟩ := liftV hu
  obtain ⟨b,rfl⟩ := liftV hv
  apply planar _ (planar (.delEdge (G := delVertex G w) a b) p)
  refine emb id Function.injective_id ?_
  dsimp only [delVertex,delEdge,id]
  intro i j
  simp only [(inj w).eq_iff]
  rfl

lemma conA (u v w : Fin G.n) (e : G.adj u v = true) (p : IsPlanar (delVertex G w)) :
    IsApex (contractEdge G u v) := by
  have uv : u ≠ v := by rintro rfl; simp [G.irrefl] at e
  obtain ⟨a,ea⟩ := liftV uv
  right
  by_cases h : w = u ∨ w = v
  · refine ⟨a,planar (cut w (skipIdx v ∘ skipIdx a) ((inj v).comp (inj a)) ?_ ?_) p⟩
    · intro i j
      change Fin (G.n-1-1) at i j
      have ne : ∀ k, skipIdx v (skipIdx a k) ≠ u :=
        fun k h => avoid a k (inj v (h.trans ea.symm))
      by_cases hij : i = j
      · subst j; exact ((delVertex (contractEdge G u v) a).irrefl i).trans (G.irrefl _).symm
      simp [delVertex,contractEdge,(inj a).eq_iff,hij,ne]
    · intro i
      rcases h with rfl | rfl
      · exact fun h => avoid a i (inj v (h.trans ea.symm))
      exact avoid _ _
  push Not at h
  obtain ⟨b,eb⟩ := liftV h.2
  obtain ⟨c,ec⟩ := liftV h.1.symm
  obtain ⟨d,ed⟩ := liftV h.2.symm
  have ep : (delVertex G w).adj c d = true := by simp [delVertex,ec,ed,e]
  have nw : ∀ i, skipIdx v (skipIdx b i) ≠ w :=
    fun i hi => avoid b i (inj v (hi.trans eb.symm))
  obtain ⟨f,hf,ef⟩ := factor w ((inj v).comp (inj b)) nw
  have nd : ∀ i, f i ≠ d := by
    intro i hi
    have t := ef i
    rw [hi,ed] at t
    exact avoid v _ t.symm
  obtain ⟨g,hg,eg⟩ := factor d hf nd
  refine ⟨b,planar (emb (G := contractEdge (delVertex G w) c d) g hg ?_) (planar (.contractEdge (G := delVertex G w) c d ep) p)⟩
  intro i j
  change Fin (G.n-1-1) at i j
  have eq : ∀ k, f k = c ↔ skipIdx v (skipIdx b k) = u := by
    intro k
    rw [← (inj w).eq_iff,ef,ec]
    rfl
  simp only [delVertex,contractEdge,eg,eq,ec,ed,ef,Function.comp_apply,
    (inj b).eq_iff,hg.eq_iff]

lemma apex (m : IsMinor H G) : IsApex G → IsApex H := by
  induction m with
  | iso h =>
    obtain ⟨f,g,a,_,b⟩ := h
    exact subApex f (Function.LeftInverse.injective (g := g) a) b
  | delVertex v => exact subApex _ (inj v) (fun _ _ => rfl)
  | delEdge u v =>
    rintro (p | ⟨w,p⟩)
    · exact .inl (planar (.delEdge u v) p)
    exact edgeA u v w p
  | contractEdge u v e =>
    rintro (p | ⟨w,p⟩)
    · exact .inl (planar (.contractEdge u v e) p)
    exact conA u v w e p
  | trans _ _ a b => exact a ∘ b

lemma order (m : IsMinor H G) : H.n ≤ G.n := by
  induction m with
  | iso h =>
    obtain ⟨f,g,a,_,_⟩ := h
    simpa using Fintype.card_le_of_injective f (Function.LeftInverse.injective (g := g) a)
  | trans _ _ a b => exact a.trans b
  | delEdge => exact le_rfl
  | _ => exact Nat.sub_le _ _

lemma span (m : IsMinor H G) (h : H.n = G.n) :
    ∃ f : Fin H.n ≃ Fin G.n, ∀ i j, H.adj i j = true → G.adj (f i) (f j) = true := by
  induction m with
  | iso t =>
    obtain ⟨f,g,a,b,c⟩ := t
    exact ⟨⟨f,g,a,b⟩,fun i j e => (c i j).symm.trans e⟩
  | trans x y a b =>
    have := order x
    have := order y
    obtain ⟨f,hf⟩ := a (by omega)
    obtain ⟨g,hg⟩ := b (by omega)
    exact ⟨f.trans g,fun i j e => hg _ _ (hf i j e)⟩
  | delEdge u v =>
    refine ⟨Equiv.refl _,fun i j e => ?_⟩
    dsimp only [delEdge] at e
    split at e
    · contradiction
    exact e
  | delVertex v => simp only [delVertex] at h; have := v.isLt; omega
  | contractEdge u v => simp only [contractEdge] at h; have := v.isLt; omega

lemma counts (p : Fin n → Bool) : countFin n p = ∑ i, (p i).toNat := by
  have aux (l : List (Fin n)) :
      (l.filter p).length = (l.map fun i => (p i).toNat).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => cases e : p a <;> simp [e,ih,Nat.add_comm]
  unfold countFin
  rw [aux,← List.ofFn_eq_map,List.sum_ofFn]

lemma edges (m : IsMinor H G) (h : H.n = G.n) : twiceEdgeCount H ≤ twiceEdgeCount G := by
  obtain ⟨f,hf⟩ := span m h
  unfold twiceEdgeCount
  simp only [← List.ofFn_eq_map,List.sum_ofFn,counts]
  rw [← f.sum_comp (fun i => ∑ j, (G.adj i j).toNat)]
  apply Finset.sum_le_sum
  intro i _
  rw [← f.sum_comp (fun j => (G.adj (f i) j).toNat)]
  apply Finset.sum_le_sum
  intro j _
  cases e : H.adj i j
  · exact Nat.zero_le _
  rw [hf i j e]

lemma small (h : G.n = 5) : IsApex G := by
  let v : Fin G.n := ⟨0,by omega⟩
  right
  refine ⟨v,fun m => ?_,fun m => ?_⟩ <;>
    have t := order m <;> change _ ≤ G.n - 1 at t
  · change 5 ≤ G.n - 1 at t
    omega
  · change 6 ≤ G.n - 1 at t
    omega

lemma missing (h : G.n = 5) (i j : Fin G.n) (ne : i ≠ j) (e : G.adj i j = false) :
    IsPlanar G := by
  constructor
  · intro m
    obtain ⟨f,hf⟩ := span m h.symm
    obtain ⟨a,rfl⟩ := f.surjective i
    obtain ⟨b,rfl⟩ := f.surjective j
    have ab : a ≠ b := fun t => ne (congrArg f t)
    have t := hf a b (by change decide ((a : Fin 5) ≠ b) = true; exact decide_eq_true ab)
    simp [e] at t
  · intro m
    have t : 6 ≤ G.n := order m
    omega

lemma six : IsMinorMinimalNonApex (completeGraph 6) := by
  refine ⟨?_,fun _ => small rfl,?_,fun _ _ _ => small rfl⟩
  · have aux (v : Fin 6) : ¬ IsPlanar (delVertex (completeGraph 6) v) := by
      intro p
      refine p.1 (emb id Function.injective_id ?_)
      dsimp only [delVertex,completeGraph,id]
      intro i j
      simp [(inj v).eq_iff]
    rintro (p | ⟨v,p⟩)
    · exact aux 0 (planar (.delVertex (G := completeGraph 6) (0 : Fin 6)) p)
    exact aux v p
  intro u v e
  change Fin 6 at u v
  have ne : u ≠ v := of_decide_eq_true e
  have ex : ∃ w : Fin 6, u ≠ w ∧ v ≠ w := by
    by_cases h : u = 0 ∨ v = 0
    · by_cases k : u = 1 ∨ v = 1
      · exact ⟨2,by omega,by omega⟩
      exact ⟨1,by tauto,by tauto⟩
    exact ⟨0,by tauto,by tauto⟩
  obtain ⟨w,hu,hv⟩ := ex
  obtain ⟨a,ea⟩ := liftV hu
  obtain ⟨b,eb⟩ := liftV hv
  refine .inr ⟨w,missing rfl a b ?_ ?_⟩
  · exact fun t => ne (ea.symm.trans ((congrArg (skipIdx w) t).trans eb))
  change (delEdge (completeGraph 6) u v).adj (skipIdx w a) (skipIdx w b) = false
  dsimp only [delEdge,completeGraph]
  exact if_pos (.inl ⟨ea,eb⟩)

lemma apart {A B : FinGraph} (p : ¬ IsPlanar A) (q : ¬ IsPlanar B)
    (f : Fin A.n → Fin G.n) (g : Fin B.n → Fin G.n)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (af : ∀ i j, A.adj i j = G.adj (f i) (f j))
    (ag : ∀ i j, B.adj i j = G.adj (g i) (g j))
    (d : ∀ i j, f i ≠ g j) : ¬ IsApex G := by
  rintro (r | ⟨v,r⟩)
  · exact p (planar (emb f hf af) r)
  by_cases h : ∃ i, f i = v
  · obtain ⟨i,rfl⟩ := h
    exact q (planar (cut (f i) g hg ag (fun j => (d i j).symm)) r)
  push Not at h
  exact p (planar (cut v f hf af h) r)

lemma unionBad (A B : FinGraph) (p : ¬ IsPlanar A) (q : ¬ IsPlanar B) :
    ¬ IsApex (disjointUnion A B) := by
  refine apart p q (fun i => Fin.castAdd B.n i) (fun j => Fin.natAdd A.n j) ?_ ?_ ?_ ?_ ?_
  · exact Fin.castAdd_injective _ _
  · exact Fin.natAdd_injective _ _
  · intro i j
    simp [disjointUnion]
  · intro i j
    simp [disjointUnion]
  intro i j e
  have t := congrArg Fin.val e
  simp at t
  omega

def pick (S : Fin n → Bool) := ((List.finRange n).filter S).get

lemma pickInj (S : Fin n → Bool) : Function.Injective (pick S) :=
  fun _ _ e => (((List.nodup_finRange n).filter S).get_inj_iff).mp e

lemma picked (S : Fin n → Bool) (i) : S (pick S i) = true :=
  (List.mem_filter.mp (List.get_mem _ i)).2

lemma sides (S T : Fin G.n → Bool)
    (d : ∀ v, S v = true → T v = true → False)
    (p : ¬ IsPlanar (inducedSubgraph G S)) (q : ¬ IsPlanar (inducedSubgraph G T)) :
    ¬ IsApex G := by
  refine apart p q (pick S) (pick T) (pickInj S) (pickInj T)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i j e
  exact d _ (picked S i) (e.symm ▸ picked T j)

lemma separate {x y : Fin n} (h : x ≠ y) (S : Fin n → Bool) (v : Fin n) :
    side1MinusX x y S v = true → side2MinusY x y S v = true → False := by
  simp only [side1MinusX,side2MinusY,decide_eq_true_eq]
  rintro (rfl | ⟨a,b⟩) (e | ⟨c,d⟩)
  · exact h e.symm
  · exact c rfl
  · exact a e
  · simp [b] at d

lemma unchanged (x u : Fin G.n) (S : Fin G.n → Bool)
    (h : S x = false ∨ S u = false) (i j : Fin (inducedSubgraph G S).n) :
    (inducedSubgraph G S).adj i j =
      (delEdge G x u).adj (pick S i) (pick S j) := by
  have a := picked S i
  have b := picked S j
  dsimp only [delEdge]
  rw [if_neg]
  · rfl
  rintro (⟨e,f⟩ | ⟨e,f⟩) <;> rw [e] at a <;> rw [f] at b <;>
    rcases h with h | h <;> simp_all

end OMA.Aux_arxiv_1808_05940

open OMA.S_arxiv_1808_05940 OMA.Aux_arxiv_1808_05940

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05940.main := by
  refine ⟨fun _ _ => planar,fun _ _ => apex,fun _ _ => order,fun _ _ => edges,
    six,unionBad,?_,?_⟩
  · intro G x y S h
    exact sides _ _ (separate h.1 S)
  intro G x y u S m h ux _ su e bad
  let A := side1MinusX x y S
  let B := side2MinusY x y S
  have ax : A x = false := by simp [A,side1MinusX,h.1]
  have bu : B u = false := by
    unfold B side2MinusY
    simp [su,ux]
  refine apart bad.1 bad.2 (G := delEdge G x u) (pick A) (pick B)
    (pickInj A) (pickInj B) (unchanged x u A (.inl ax))
    (unchanged x u B (.inr bu)) ?_ (m.2.2.1 x u e)
  intro i j eq
  exact separate h.1 S _ (picked A i) (eq.symm ▸ picked B j)
