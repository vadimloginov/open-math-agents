import OMAStatements.S_arxiv_1908_05879
import Mathlib
-- ID: arxiv-1908.05879
-- UTC: 2026-12-26T14:37:00Z
-- SHA: 72beed9799d1c5cc08c3db0d646df601b44e3456
-- Model: GPT-6
-- partial_1 covers at most one vertex off a diameter, or injective endpoint distances.
-- partial_2 is the tree four-point inequality. partial_3 and partial_4 compare counts.
-- partial_5 retains the marks off a diameter and adds its endpoints and one neighbor.
-- Take slack = 0 for the conjectured bound, or slack = 1 without the spare vertex.
-- Missing the unrestricted upper bound (in particular, long competing branches)
-- and the existential sharpness clause.
open OMA.S_arxiv_1908_05879 SimpleGraph

set_option maxHeartbeats 3000000 in
theorem OMA.partial_1 {V : Type} [Fintype V] (G : SimpleGraph V) (ht : G.IsTree)
    (hd : 3 ≤ G.diam)
    (small : Fintype.card V ≤ G.diam + 2 ∨
      ∃ a b, G.dist a b = G.diam ∧ Function.Injective (fun x => (G.dist a x, G.dist b x))) :
    ∃ W : Finset V, IsMResolving G W ∧ W.card + G.diam ≤ Fintype.card V + 1 := by
  classical
  have hc := ht.connected
  have := hc.nonempty
  have comm (x y : V) : G.dist x y = G.dist y x := SimpleGraph.dist_comm
  have bounds {a b : V} (p : G.Walk a b) (i : ℕ) (hi : i ≤ p.length) :
      G.dist a (p.getVert i) ≤ i ∧ G.dist (p.getVert i) b ≤ p.length - i := by
    induction p generalizing i with
    | nil => simp at hi; simp [hi]
    | @cons a c b e p ih =>
      cases i with
      | zero => exact ⟨by simp, by simpa using G.dist_le (p.cons e)⟩
      | succ i =>
        rw [Walk.length_cons] at hi
        obtain ⟨h₁,h₂⟩ := ih i (by omega)
        have h₃ : G.dist a (p.getVert i) ≤ G.dist a c + G.dist c (p.getVert i) :=
          hc.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr e] at h₃
        rw [Walk.length_cons]
        exact ⟨by change G.dist a (p.getVert i) ≤ i+1; omega,
          by change G.dist (p.getVert i) b ≤ _; omega⟩
  obtain ⟨a,b,hab,hs⟩ : ∃ a b, G.dist a b = G.diam ∧
      (Fintype.card V ≤ G.diam + 2 ∨ Function.Injective
        (fun x => (G.dist a x, G.dist b x))) := by
    rcases small with h | ⟨a,b,e,h⟩
    · obtain ⟨a,b,e⟩ := G.exists_dist_eq_diam
      exact ⟨a,b,e,.inl h⟩
    · exact ⟨a,b,e,.inr h⟩
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let f (i : Fin (G.diam+1)) := p.getVert i.val
  have coord (i : Fin (G.diam+1)) :
      G.dist a (f i) = i.val ∧ G.dist (f i) b = G.diam - i.val := by
    have := bounds p i.val (by omega)
    have tr : G.dist a b ≤ G.dist a (p.getVert i.val) + G.dist (p.getVert i.val) b :=
      hc.dist_triangle
    unfold f
    constructor <;> omega
  have fi : Function.Injective f := by
    intro i j h
    exact Fin.ext ((coord i).1.symm.trans ((congrArg (G.dist a) h).trans (coord j).1))
  have card := Fintype.card_le_of_injective f fi
  rw [Fintype.card_fin] at card
  by_cases tight : Fintype.card V = G.diam+1
  · have sur := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fi,by rw [Fintype.card_fin,tight]⟩
    refine ⟨{a},?_,by simp; omega⟩
    intro u v huv eq
    obtain ⟨i,rfl⟩ := sur.2 u
    obtain ⟨j,rfl⟩ := sur.2 v
    simp at eq
    rw [comm (f i) a, comm (f j) a, (coord i).1, (coord j).1] at eq
    exact huv (congrArg f (Fin.ext eq))
  have geo (x : V) (h : G.dist a x + G.dist x b = G.diam) :
      p.getVert (G.dist a x) = x := by
    obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist a x
    obtain ⟨s,hs'⟩ := hc.exists_walk_length_eq_dist x b
    have len : (q.append s).length = G.dist a b := by rw [Walk.length_append,hq,hs',h,hab]
    have eq := (ht.isAcyclic.subsingleton_path a b).elim
      ⟨p,p.isPath_of_length_eq_dist hp⟩ ⟨q.append s,Walk.isPath_of_length_eq_dist _ len⟩
    have e : p = q.append s := congrArg Subtype.val eq
    rw [e,← hq,Walk.getVert_append]
    simp
  have inj (u v : V) (e : G.dist a u = G.dist a v) (e' : G.dist u b = G.dist v b) :
      u = v := by
    rcases hs with hs | hs
    · by_contra ne
      have off : G.dist a u + G.dist u b ≠ G.diam := by
        intro he
        exact ne ((geo u he).symm.trans (by rw [e]; exact geo v (by omega)))
      have ou : u ∉ Set.range f := by
        rintro ⟨i,rfl⟩
        exact off (by rw [(coord i).1,(coord i).2]; omega)
      have ov : v ∉ Set.range f := by
        rintro ⟨i,rfl⟩
        exact off (by rw [e,e',(coord i).1,(coord i).2]; omega)
      have h := Set.ncard_le_card (insert u (insert v (Set.range f)))
      rw [Set.ncard_insert_of_notMem (by simp [ne,ou]),Set.ncard_insert_of_notMem ov,
        Set.ncard_range_of_injective fi, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin] at h
      omega
    · exact hs (Prod.ext e (by change G.dist b u = G.dist b v; rw [comm b u,comm b v,e']))
  let c := f ⟨1,by omega⟩
  have ac : G.dist a c = 1 := (coord ⟨1,by omega⟩).1
  have cb : G.dist c b = G.diam-1 := (coord ⟨1,by omega⟩).2
  have near (x : V) : (G.dist a x = 0 ∧ G.dist c x = 1 ∧ G.dist x b = G.diam) ∨
      G.dist a x = G.dist c x + 1 := by
    obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist a x
    cases q with
    | nil => exact .inl ⟨G.dist_self,comm c a |>.trans ac, hab⟩
    | @cons _ y x e q =>
      have ay := G.dist_eq_one_iff_adj.mpr e
      have hy : G.dist y b ≤ G.diam := G.dist_le_diam (G.ediam_ne_top_of_diam_ne_zero (by omega))
      have di := ht.dist_eq_dist_add_one_of_adj b e
      rw [comm b a,comm b y] at di
      have eq := geo y (by omega)
      rw [ay] at eq
      have cy : c = y := eq
      clear eq
      subst y
      have le := G.dist_le q
      have tr : G.dist a x ≤ G.dist a c + G.dist c x := hc.dist_triangle
      rw [Walk.length_cons] at hq
      right
      omega
  have parity (x : V) : (G.dist a x + G.dist x b) % 2 = G.diam % 2 := by
    suffices aux : ∀ {u w : V}, G.Walk u w →
        (G.dist a u + G.dist u w) % 2 = G.dist a w % 2 by
      rw [← hab]
      exact aux (hc x b).some
    intro u w q
    induction q with
    | nil => simp
    | @cons u v w e q ih =>
      have h₁ := ht.dist_eq_dist_add_one_of_adj a e
      have h₂ := ht.dist_eq_dist_add_one_of_adj w e
      rw [comm w u, comm w v] at h₂
      omega
  have ab' : a ≠ b := fun h => by rw [h,SimpleGraph.dist_self] at hab; omega
  have ac' : a ≠ c := fun h => by rw [h,SimpleGraph.dist_self] at ac; omega
  have cb' : c ≠ b := fun h => by rw [h,SimpleGraph.dist_self] at cb; omega
  refine ⟨{a,c,b},?_,by simp [ab',ac',cb']; omega⟩
  intro u v ne h
  have form (x : V) :
      ({a,c,b} : Finset V).val.map (fun w => G.dist x w) =
        (G.dist a x ::ₘ G.dist c x ::ₘ G.dist x b ::ₘ 0) := by
    simp [ab',ac',cb',comm x a,comm x c]
  rw [form, form] at h
  have total := congrArg Multiset.sum h
  have mem (n : ℕ) : (n = G.dist a u ∨ n = G.dist c u ∨ n = G.dist u b) ↔
      (n = G.dist a v ∨ n = G.dist c v ∨ n = G.dist v b) := by
    simpa using (show n ∈ (G.dist a u ::ₘ G.dist c u ::ₘ G.dist u b ::ₘ 0) ↔
      n ∈ (G.dist a v ::ₘ G.dist c v ::ₘ G.dist v b ::ₘ 0) by rw [h])
  simp at total
  have h₁ := (mem (G.dist a u)).mp (.inl rfl)
  have h₂ := (mem (G.dist c u)).mp (.inr (.inl rfl))
  have h₃ := (mem (G.dist a v)).mpr (.inl rfl)
  have h₄ := (mem (G.dist c v)).mpr (.inr (.inl rfl))
  have nu := near u
  have nv := near v
  have pu := parity u
  have pv := parity v
  apply ne
  apply inj <;> omega

set_option maxHeartbeats 1500000 in
theorem OMA.partial_2 {V : Type} (G : SimpleGraph V) (ht : G.IsTree)
    (a b x y : V) :
    G.dist x y + G.dist a b ≤ max (G.dist x a + G.dist y b) (G.dist x b + G.dist y a) := by
  have hc := ht.connected
  have comm (u v : V) : G.dist u v = G.dist v u := SimpleGraph.dist_comm
  have tri (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := hc.dist_triangle
  have unique (u v w z : V) (e : G.Adj u v) (e' : G.Adj u w)
      (hv : G.dist v z + 1 = G.dist u z) (hw : G.dist w z + 1 = G.dist u z) : v = w := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v z
    obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist w z
    have eq : p.cons e = q.cons e' := Subtype.mk.inj <|
      (ht.isAcyclic.subsingleton_path u z).elim
        ⟨_,(p.cons e).isPath_of_length_eq_dist (by simp [hp,hv])⟩
        ⟨_,(q.cons e').isPath_of_length_eq_dist (by simp [hq,hw])⟩
    simpa [Walk.getVert_cons_succ] using congrArg (fun r : G.Walk u z => r.getVert 1) eq
  have side (u v z : V) (e : G.Adj u v) (hz : G.dist u z = G.dist v z + 1)
      (w : V) (hw : G.dist w v = G.dist w u + 1) :
      G.dist w z = G.dist w u + G.dist u z := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u w
    induction p generalizing v with
    | nil => simp
    | @cons u c w edge p ih =>
      rw [Walk.length_cons] at hp
      have uc := G.dist_eq_one_iff_adj.mpr edge
      have tr := tri u c w
      have le := G.dist_le p
      rw [comm w u,comm w v] at hw
      have ne : v ≠ c := by intro eq; subst v; omega
      have hcz := ht.dist_eq_dist_add_one_of_adj z edge
      rw [comm z u,comm z c] at hcz
      have h : G.dist c z = G.dist u z + 1 := by
        rcases hcz with h|h
        · exact (ne (unique u v c z e edge hz.symm h.symm)).elim
        · exact h
      specialize ih u edge.symm h (by rw [comm w u,comm w c]; omega) (by omega)
      rw [comm w c] at ih
      rw [comm w u]
      omega
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  induction p with
  | @nil a =>
    simp only [SimpleGraph.dist_self,Nat.add_zero,max_self]
    rw [comm y a]; exact tri x a y
  | @cons a c b e p ih =>
    rw [Walk.length_cons] at hp
    have ac := G.dist_eq_one_iff_adj.mpr e
    have tr := tri a c b
    have le := G.dist_le p
    have len : p.length = G.dist c b := by omega
    specialize ih len
    rcases ht.dist_eq_dist_add_one_of_adj x e with hx|hx
    · rcases ht.dist_eq_dist_add_one_of_adj y e with hy|hy
      · omega
      · have := side a c b e (by omega) y hy
        have := tri x a y
        rw [comm a y] at this
        omega
    · have := side a c b e (by omega) x hx
      have := tri x a y
      rw [comm a y] at this
      omega

set_option maxHeartbeats 2000000 in
theorem OMA.partial_3 (a b c d e f D : ℕ)
    (hd : 4 ≤ D) (h : D ≤ a+b) (h' : D ≤ d+e)
    (p : (a+b)%2 = 0) (q : (d+e)%2 = 0)
    (r : (a = 0 ∧ c = 1) ∨ a = c+1) (s : (d = 0 ∧ f = 1) ∨ d = f+1)
    (he : ∀ n : ℕ, (a = d ∨ (a ≤ n+1 ∧ d ≤ n+1)) →
      (b = e ∨ (b ≤ n+1 ∧ e ≤ n+1)) →
      (if n = a then 1 else 0) + (if n = b then 1 else 0) + (if n = c then 1 else 0) =
      (if n = d then 1 else 0) + (if n = e then 1 else 0) + (if n = f then 1 else 0)) :
    a = d ∧ b = e := by
  by_cases ha : a = d
  · have := he (max b e) (.inl ha) (.inr (by omega))
    have cf : c = f := by omega
    rw [ha,cf] at this
    split_ifs at this <;> omega
  by_cases hb : b = e
  · have := he (max a d) (.inr (by omega)) (.inl hb)
    rw [hb] at this
    split_ifs at this <;> omega
  let m := max (max a d) (max b e)
  have h₁ := he m (.inr (by omega)) (.inr (by omega))
  have h₂ := he (m-1) (.inr (by omega)) (.inr (by omega))
  have mc : m ≠ c := by omega
  have mf : m ≠ f := by omega
  rw [if_neg mc,if_neg mf] at h₁
  have cases' : (a = m ∧ e = m) ∨ (b = m ∧ d = m) := by
    split_ifs at h₁ <;> omega
  rcases cases' with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · have : m-1 = c := by omega
    rw [if_pos this, if_neg (show m-1 ≠ a by omega), if_neg (show m-1 ≠ e by omega)] at h₂
    split_ifs at h₂ <;> omega
  · have : m-1 = f := by omega
    rw [if_pos this, if_neg (show m-1 ≠ b by omega), if_neg (show m-1 ≠ d by omega)] at h₂
    split_ifs at h₂ <;> omega

set_option maxHeartbeats 1000000 in
theorem OMA.partial_4 {V : Type} (G : SimpleGraph V) (ht : G.IsTree)
    (a b u v z : V) (hab : G.dist a b = G.diam)
    (hz : G.dist a z + 2 ≤ G.diam ∧ G.dist b z + 2 ≤ G.diam)
    (ne : ¬ (G.dist a u = G.dist a v ∧ G.dist u b = G.dist v b))
    (n : ℕ)
    (ha : G.dist a u = G.dist a v ∨ (G.dist a u ≤ n+1 ∧ G.dist a v ≤ n+1))
    (hb : G.dist u b = G.dist v b ∨ (G.dist u b ≤ n+1 ∧ G.dist v b ≤ n+1))
    (e : n = G.dist u z) : n = G.dist v z := by
  have comm (x y : V) : G.dist x y = G.dist y x := SimpleGraph.dist_comm
  have one (x : V) := OMA.partial_2 G ht a b x z
  have two (x : V) := OMA.partial_2 G ht x a z b
  have three (x : V) := OMA.partial_2 G ht x b z a
  have h₁ := one u
  have h₂ := one v
  have h₃ := two u
  have h₄ := two v
  have h₅ := three u
  have h₆ := three v
  have := comm z a
  have := comm z b
  have := comm u a
  have := comm v a
  have := comm b a
  have := comm b u
  have := comm b v
  have := comm z u
  have := comm z v
  omega

set_option maxHeartbeats 3500000 in
theorem OMA.partial_5 {V : Type} [Fintype V] (G : SimpleGraph V) (ht : G.IsTree)
    (a b : V) (hab : G.dist a b = G.diam) (hd : 4 ≤ G.diam) (even : G.diam % 2 = 0)
    (short : ∀ z, G.dist a z + G.dist z b ≠ G.diam →
      G.dist a z + 2 ≤ G.diam ∧ G.dist b z + 2 ≤ G.diam)
    (W : Finset V) (hW : IsMResolving G W)
    (slack : ℕ) (room : 0 < slack ∨ ∃ z, z ∉ W ∧ G.dist a z + G.dist z b ≠ G.diam) :
    ∃ U : Finset V, IsMResolving G U ∧ U.card + G.diam ≤ Fintype.card V + 1 + slack := by
  classical
  have hc := ht.connected
  have := hc.nonempty
  have comm (x y : V) : G.dist x y = G.dist y x := SimpleGraph.dist_comm
  have bounds {a b : V} (p : G.Walk a b) (i : ℕ) (hi : i ≤ p.length) :
      G.dist a (p.getVert i) ≤ i ∧ G.dist (p.getVert i) b ≤ p.length - i := by
    induction p generalizing i with
    | nil => simp at hi; simp [hi]
    | @cons a c b e p ih =>
      cases i with
      | zero => exact ⟨by simp, by simpa using G.dist_le (p.cons e)⟩
      | succ i =>
        rw [Walk.length_cons] at hi
        obtain ⟨h₁,h₂⟩ := ih i (by omega)
        have h₃ : G.dist a (p.getVert i) ≤ G.dist a c + G.dist c (p.getVert i) :=
          hc.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr e] at h₃
        rw [Walk.length_cons]
        exact ⟨by change G.dist a (p.getVert i) ≤ i+1; omega,
          by change G.dist (p.getVert i) b ≤ _; omega⟩
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let f (i : Fin (G.diam+1)) := p.getVert i.val
  have coord (i : Fin (G.diam+1)) :
      G.dist a (f i) = i.val ∧ G.dist (f i) b = G.diam - i.val := by
    have := bounds p i.val (by omega)
    have tr : G.dist a b ≤ G.dist a (p.getVert i.val) + G.dist (p.getVert i.val) b :=
      hc.dist_triangle
    unfold f
    constructor <;> omega
  have fi : Function.Injective f := by
    intro i j h
    exact Fin.ext ((coord i).1.symm.trans ((congrArg (G.dist a) h).trans (coord j).1))
  have geo (x : V) (h : G.dist a x + G.dist x b = G.diam) :
      p.getVert (G.dist a x) = x := by
    obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist a x
    obtain ⟨s,hs'⟩ := hc.exists_walk_length_eq_dist x b
    have len : (q.append s).length = G.dist a b := by rw [Walk.length_append,hq,hs',h,hab]
    have eq := (ht.isAcyclic.subsingleton_path a b).elim
      ⟨p,p.isPath_of_length_eq_dist hp⟩ ⟨q.append s,Walk.isPath_of_length_eq_dist _ len⟩
    have e : p = q.append s := congrArg Subtype.val eq
    rw [e,← hq,Walk.getVert_append]
    simp
  let c := f ⟨1,by omega⟩
  have ac : G.dist a c = 1 := (coord ⟨1,by omega⟩).1
  have cb : G.dist c b = G.diam-1 := (coord ⟨1,by omega⟩).2
  have near (x : V) : (G.dist a x = 0 ∧ G.dist c x = 1 ∧ G.dist x b = G.diam) ∨
      G.dist a x = G.dist c x + 1 := by
    obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist a x
    cases q with
    | nil => exact .inl ⟨G.dist_self,comm c a |>.trans ac, hab⟩
    | @cons _ y x e q =>
      have ay := G.dist_eq_one_iff_adj.mpr e
      have hy : G.dist y b ≤ G.diam := G.dist_le_diam (G.ediam_ne_top_of_diam_ne_zero (by omega))
      have di := ht.dist_eq_dist_add_one_of_adj b e
      rw [comm b a,comm b y] at di
      have eq := geo y (by omega)
      rw [ay] at eq
      have cy : c = y := eq
      clear eq
      subst y
      have le := G.dist_le q
      have tr : G.dist a x ≤ G.dist a c + G.dist c x := hc.dist_triangle
      rw [Walk.length_cons] at hq
      right
      omega
  have parity (x : V) : (G.dist a x + G.dist x b) % 2 = G.diam % 2 := by
    suffices aux : ∀ {u w : V}, G.Walk u w →
        (G.dist a u + G.dist u w) % 2 = G.dist a w % 2 by
      rw [← hab]
      exact aux (hc x b).some
    intro u w q
    induction q with
    | nil => simp
    | @cons u v w e q ih =>
      have h₁ := ht.dist_eq_dist_add_one_of_adj a e
      have h₂ := ht.dist_eq_dist_add_one_of_adj w e
      rw [comm w u, comm w v] at h₂
      omega
  have ab' : a ≠ b := fun h => by rw [h,SimpleGraph.dist_self] at hab; omega
  have ac' : a ≠ c := fun h => by rw [h,SimpleGraph.dist_self] at ac; omega
  have cb' : c ≠ b := fun h => by rw [h,SimpleGraph.dist_self] at cb; omega
  let L := Finset.univ.filter (fun z => G.dist a z + G.dist z b = G.diam)
  let R := W \ L
  have mem (z : V) : z ∈ L ↔ G.dist a z + G.dist z b = G.diam := by simp [L]
  have size : G.diam+1 ≤ L.card := by
    have h : Finset.univ.image f ⊆ L := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact (mem _).mpr (by rw [(coord i).1,(coord i).2]; omega)
    simpa [Finset.card_image_of_injective _ fi] using Finset.card_le_card h
  have dis : Disjoint R L := Finset.sdiff_disjoint
  have total := Finset.card_le_univ (R ∪ L)
  rw [Finset.card_union_of_disjoint dis] at total
  have room' : R.card + L.card < Fintype.card V + slack := by
    rcases room with h|⟨z,hz,hz'⟩
    · omega
    · have h : z ∉ R ∪ L := by simp [R,hz,mem z,hz']
      have le := Finset.card_le_univ (insert z (R ∪ L))
      rw [Finset.card_insert_of_notMem h, Finset.card_union_of_disjoint dis] at le
      omega
  have ar : a ∉ R := fun h => (Finset.mem_sdiff.mp h).2 ((mem a).mpr (by simp [hab]))
  have br : b ∉ R := fun h => (Finset.mem_sdiff.mp h).2 ((mem b).mpr (by simp [hab]))
  have cr : c ∉ R := fun h => (Finset.mem_sdiff.mp h).2 ((mem c).mpr (by omega))
  refine ⟨insert a (insert b (insert c R)),?_,by
    simp [ab',ac',Ne.symm cb',ar,br,cr]; omega⟩
  intro u v huv eq
  have form (x : V) :
      (insert a (insert b (insert c R))).val.map (fun w => G.dist x w) =
        (G.dist a x ::ₘ G.dist x b ::ₘ G.dist c x ::ₘ R.val.map (G.dist x)) := by
    simp [ab',ac',Ne.symm cb',ar,br,cr,comm x a,comm x c]
  rw [form,form] at eq
  have uv : G.dist a u = G.dist a v ∧ G.dist u b = G.dist v b := by
    by_contra bad
    apply bad
    apply OMA.partial_3 _ _ (G.dist c u) _ _ (G.dist c v) G.diam hd
      (hab ▸ (hc.dist_triangle (u := a) (v := u) (w := b)))
      (hab ▸ (hc.dist_triangle (u := a) (v := v) (w := b)))
      ((parity u).trans even) ((parity v).trans even)
      ((near u).imp_left fun h => ⟨h.1,h.2.1⟩) ((near v).imp_left fun h => ⟨h.1,h.2.1⟩)
    intro n ha hb
    have cnt : Multiset.count n (R.val.map (G.dist u)) =
        Multiset.count n (R.val.map (G.dist v)) := by
      rw [Multiset.count_map,Multiset.count_map]
      apply congrArg Multiset.card
      apply Multiset.filter_congr
      intro z hz
      have hh := short z (fun h => (Finset.mem_sdiff.mp (show z ∈ R from hz)).2 ((mem z).mpr h))
      exact ⟨OMA.partial_4 G ht a b u v z hab hh bad n ha hb,
        OMA.partial_4 G ht a b v u z hab hh (fun h => bad ⟨h.1.symm,h.2.symm⟩) n
          (by tauto) (by tauto)⟩
    have ct := congrArg (Multiset.count n) eq
    simp only [Multiset.count_cons,cnt] at ct
    omega
  have cv : G.dist c u = G.dist c v := by
    have := near u
    have := near v
    omega
  rw [uv.1,uv.2,cv] at eq
  simp only [Multiset.cons_inj_right] at eq
  apply hW u v huv
  have splitW : W.val = R.val + (W ∩ L).val := by
    have e : R.disjUnion (W ∩ L) (Finset.disjoint_sdiff_inter W L) = W := by
      ext z
      simp [R]
      tauto
    exact congrArg Finset.val e.symm
  rw [splitW,Multiset.map_add,Multiset.map_add,eq]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have sub := (mem z).mp (Finset.mem_inter.mp (show z ∈ W ∩ L from hz)).2
  have h₁ := OMA.partial_2 G ht a b u z
  have h₂ := OMA.partial_2 G ht a b v z
  have tri (x y z : V) : G.dist x z ≤ G.dist x y + G.dist y z := hc.dist_triangle
  have := tri u z a
  have := tri u z b
  have := tri v z a
  have := tri v z b
  have := comm z a
  have := comm u a
  have := comm v a
  omega
