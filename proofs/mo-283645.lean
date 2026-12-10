import OMAStatements.S_mo_283645
import Mathlib

-- Problem: mo-283645
-- Upstream: https://mathoverflow.net/questions/283645
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_283645
open OMA.S_mo_283645

abbrev Vert (n : ℕ) := Fin (n+1) ⊕ Fin (n+1) ⊕ Fin (2*n+2)
def A {n : ℕ} (a : Fin (n+1)) : Vert n := Sum.inl a
def B {n : ℕ} (b : Fin (n+1)) : Vert n := Sum.inr (Sum.inl b)
def D {n : ℕ} (d : Fin (2*n+2)) : Vert n := Sum.inr (Sum.inr d)

def idx {n : ℕ} (a b : Fin (n+1)) (k : Fin 2) : Fin (2*n+2) :=
  ⟨a.val+b.val+k.val, by omega⟩

def tri {n : ℕ} (a b : Fin (n+1)) (k : Fin 2) : Finset (Vert n) :=
  {A a, B b, D (idx a b k)}

def fs (n : ℕ) : Finset (Finset (Vert n)) :=
  Finset.univ.image (fun p : Fin (n+1) × Fin (n+1) × Fin 2 => tri p.1 p.2.1 p.2.2)

theorem mem_fs {n : ℕ} {t : Finset (Vert n)} :
    t ∈ fs n ↔ ∃ a b k, t = tri a b k := by
  simp [fs, eq_comm]

theorem mem_A {n : ℕ} (a i j : Fin (n+1)) (k : Fin 2) :
    A a ∈ tri i j k ↔ a = i := by simp [tri, A, B, D]

theorem mem_B {n : ℕ} (b i j : Fin (n+1)) (k : Fin 2) :
    B b ∈ tri i j k ↔ b = j := by simp [tri, A, B, D]

theorem mem_D {n : ℕ} (d : Fin (2*n+2)) (i j : Fin (n+1)) (k : Fin 2) :
    D d ∈ tri i j k ↔ d = idx i j k := by simp [tri, A, B, D]

def gr (n : ℕ) : SimpleGraph (Vert n) where
  Adj u v := u ≠ v ∧ ∃ t ∈ fs n, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨h,t,ht,hu,hv⟩ => ⟨h.symm,t,ht,hv,hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def K (n : ℕ) : Simplicial2Complex (Vert n) where
  skeleton := gr n
  faces := fs n
  faces_card := by
    intro t ht
    obtain ⟨a,b,k,rfl⟩ := mem_fs.mp ht
    simp [tri, A, B, D, Finset.card_insert_of_notMem]
  faces_edges := by
    intro t ht u hu v hv h
    exact ⟨h,t,ht,hu,hv⟩

theorem tri_mem {n : ℕ} (a b : Fin (n+1)) (k : Fin 2) :
    tri a b k ∈ (K n).faces := mem_fs.mpr ⟨a,b,k,rfl⟩

theorem edge_unique {n : ℕ} {a b a' b' : Fin (n+1)} {k : Fin 2}
    {u v : Vert n} (hne : u ≠ v)
    (hu : u ∈ tri a b k) (hv : v ∈ tri a b k)
    (hu' : u ∈ tri a' b' k) (hv' : v ∈ tri a' b' k) :
    tri a b k = tri a' b' k := by
  rcases u with u | u <;> rcases v with v | v
  · change A u ∈ _ at hu hu'
    change A v ∈ _ at hv hv'
    simp only [mem_A] at hu hv hu' hv'
    subst u; subst v
    contradiction
  · rcases v with v | v
    · change A u ∈ _ at hu hu'
      change B v ∈ _ at hv hv'
      simp only [mem_A, mem_B] at hu hv hu' hv'
      subst a'; subst b'; simp_all
    · change A u ∈ _ at hu hu'
      change D v ∈ _ at hv hv'
      simp only [mem_A, mem_D] at hu hv hu' hv'
      subst a'
      have h := congrArg Fin.val (hv.symm.trans hv')
      simp [idx] at h
      have : b = b' := Fin.ext (by omega)
      subst b'; simp_all
  · rcases u with u | u
    · change B u ∈ _ at hu hu'
      change A v ∈ _ at hv hv'
      simp only [mem_A, mem_B] at hu hv hu' hv'
      subst a'; subst b'; simp_all
    · change D u ∈ _ at hu hu'
      change A v ∈ _ at hv hv'
      simp only [mem_A, mem_D] at hu hv hu' hv'
      subst a'
      have h := congrArg Fin.val (hu.symm.trans hu')
      simp [idx] at h
      have : b = b' := Fin.ext (by omega)
      subst b'; simp_all
  · rcases u with u | u <;> rcases v with v | v
    · change B u ∈ _ at hu hu'
      change B v ∈ _ at hv hv'
      simp only [mem_B] at hu hv hu' hv'
      subst u; subst v
      contradiction
    · change B u ∈ _ at hu hu'
      change D v ∈ _ at hv hv'
      simp only [mem_B, mem_D] at hu hv hu' hv'
      subst b'
      have h := congrArg Fin.val (hv.symm.trans hv')
      simp [idx] at h
      have : a = a' := Fin.ext (by omega)
      subst a'; simp_all
    · change D u ∈ _ at hu hu'
      change B v ∈ _ at hv hv'
      simp only [mem_B, mem_D] at hu hv hu' hv'
      subst b'
      have h := congrArg Fin.val (hu.symm.trans hu')
      simp [idx] at h
      have : a = a' := Fin.ext (by omega)
      subst a'; simp_all
    · change D u ∈ _ at hu hu'
      change D v ∈ _ at hv hv'
      simp only [mem_D] at hu hv hu' hv'
      subst u; subst v
      contradiction

theorem edge_cards {n : ℕ} {u v : Vert n} (h : (K n).skeleton.Adj u v) :
    1 ≤ (incidentFaces (K n) u v).card ∧ (incidentFaces (K n) u v).card ≤ 2 := by
  classical
  obtain ⟨hne, t, ht, hu, hv⟩ := h
  constructor
  · exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,hu,hv⟩⟩
  · have rep : ∀ s : incidentFaces (K n) u v, ∃ k : Fin 2, ∃ a b, s.val = tri a b k := by
      intro s
      obtain ⟨a,b,k,h⟩ := mem_fs.mp (Finset.mem_filter.mp s.property).1
      exact ⟨k,a,b,h⟩
    choose g hg using rep
    have hinj : Function.Injective g := by
      intro s s' he
      obtain ⟨a,b,ha⟩ := hg s
      obtain ⟨a',b',ha'⟩ := hg s'
      obtain ⟨_,hsu,hsv⟩ := Finset.mem_filter.mp s.property
      obtain ⟨_,hsu',hsv'⟩ := Finset.mem_filter.mp s'.property
      rw [ha] at hsu hsv
      rw [ha', ← he] at hsu' hsv'
      apply Subtype.ext
      rw [ha,ha',← he]
      exact edge_unique hne hsu hsv hsu' hsv'
    simpa using Fintype.card_le_of_injective g hinj


theorem triangle_adj {n : ℕ} {t : Finset (Vert n)} (ht : t ∈ (K n).faces)
    {u v : Vert n} (hu : u ∈ t) (hv : v ∈ t) (hne : u ≠ v) :
    (K n).skeleton.Adj u v := ⟨hne,t,ht,hu,hv⟩

theorem link_reach {n : ℕ} {v : Vert n} {t : Finset (Vert n)}
    (ht : t ∈ (K n).faces) (hv : v ∈ t)
    (x y : {u // (K n).skeleton.Adj v u}) (hx : x.val ∈ t) (hy : y.val ∈ t) :
    (linkGraph (K n) v).Reachable x y := by
  by_cases h : x.val = y.val
  · have : x = y := Subtype.ext h
    subst y
    exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    refine ⟨h, ?_⟩
    have hsub : ({v,x.val,y.val} : Finset (Vert n)) ⊆ t := by
      simp [Finset.insert_subset_iff, hv,hx,hy]
    have hcard : ({v,x.val,y.val} : Finset (Vert n)).card = t.card := by
      rw [(K n).faces_card t ht]
      have h₁ := (show v ≠ x.val from x.property.1)
      have h₂ := (show v ≠ y.val from y.property.1)
      simp [Finset.card_insert_of_notMem, h, h₁, h₂]
    rwa [Finset.eq_of_subset_of_card_le hsub hcard.ge]

theorem link_connected_chain {n : ℕ} (v : Vert n)
    (P : ℕ → Prop) (F : ∀ i, P i → Finset (Vert n))
    (hconv : ∀ i j l, P i → P j → i ≤ l → l ≤ j → P l)
    (hmem : ∀ i h, F i h ∈ (K n).faces ∧ v ∈ F i h)
    (hcover : ∀ t ∈ (K n).faces, v ∈ t → ∃ (i : ℕ) (h : P i), t = F i h)
    (hnext : ∀ (i : ℕ) (hi : P i) (hj : P (i+1)), ∃ w, w ≠ v ∧ w ∈ F i hi ∧ w ∈ F (i+1) hj)
    (hnon : ∃ u, (K n).skeleton.Adj v u) :
    (linkGraph (K n) v).Connected := by
  obtain ⟨u,hu⟩ := hnon
  let _ : Nonempty {u // (K n).skeleton.Adj v u} := ⟨⟨u,hu⟩⟩
  constructor
  intro x y
  obtain ⟨_,tx,htx,hvx,hxt⟩ := x.property
  obtain ⟨_,ty,hty,hvy,hyt⟩ := y.property
  obtain ⟨i,hi,hit⟩ := hcover tx htx hvx
  obtain ⟨j,hj,hjt⟩ := hcover ty hty hvy
  rw [hit] at hxt
  rw [hjt] at hyt
  have go : ∀ (x y : {u // (K n).skeleton.Adj v u}) (i j : ℕ) (hi : P i) (hj : P j),
      i ≤ j → x.val ∈ F i hi → y.val ∈ F j hj →
      (linkGraph (K n) v).Reachable x y := by
    intro x y i j hi hj hij hx hy
    induction j, hij using Nat.le_induction generalizing y with
    | base =>
      exact link_reach (hmem i hi).1 (hmem i hi).2 x y hx hy
    | succ j hij ih =>
      have hj' : P j := hconv i (j+1) j hi hj hij (by omega)
      obtain ⟨w,hw,hw₁,hw₂⟩ := hnext j hj' hj
      let w' : {u // (K n).skeleton.Adj v u} :=
        ⟨w, triangle_adj (hmem j hj').1 (hmem j hj').2 hw₁ hw.symm⟩
      exact (ih w' hj' hw₁).trans (link_reach (hmem (j+1) hj).1 (hmem (j+1) hj).2 w' y hw₂ hy)
  rcases le_total i j with h|h
  · exact go x y i j hi hj h hxt hyt
  · exact (go y x j i hj hi h hyt hxt).symm

def parA (n : ℕ) (s : ℕ) (h : s < 2*n+2) : Fin (n+1) :=
  ⟨s/2, by omega⟩

def parK (s : ℕ) : Fin 2 := ⟨s%2, by omega⟩

theorem split_par {n : ℕ} (a : Fin (n+1)) (k : Fin 2) :
    ∃ h : 2*a.val+k.val < 2*n+2,
      parA n (2*a.val+k.val) h = a ∧ parK (2*a.val+k.val) = k := by
  refine ⟨by omega, Fin.ext ?_, Fin.ext ?_⟩ <;> simp [parA,parK] <;> omega

theorem link_A {n : ℕ} (a : Fin (n+1)) :
    (linkGraph (K n) (A a)).Connected := by
  apply link_connected_chain (A a) (fun s => s < 2*n+2)
    (fun s h => tri a (parA n s h) (parK s))
  · intro i j l _ hj _ hlj
    omega
  · intro i hi
    exact ⟨tri_mem _ _ _, (mem_A ..).2 rfl⟩
  · intro t ht hv
    obtain ⟨i,j,k,rfl⟩ := mem_fs.mp ht
    have ha := (mem_A ..).1 hv
    subst i
    obtain ⟨h,hj,hk⟩ := split_par j k
    exact ⟨_,h,by rw [hj,hk]⟩
  · intro i hi hj
    by_cases h : i%2 = 0
    · have he : parA n i hi = parA n (i+1) hj := Fin.ext (by simp [parA]; omega)
      refine ⟨B (parA n i hi), by simp [A,B], (mem_B ..).2 rfl, (mem_B ..).2 he⟩
    · have he : idx a (parA n i hi) (parK i) = idx a (parA n (i+1) hj) (parK (i+1)) :=
        Fin.ext (by simp [idx,parA,parK]; omega)
      exact ⟨D _, by simp [A,D], (mem_D ..).2 rfl, (mem_D ..).2 he⟩
  · exact ⟨B 0, triangle_adj (tri_mem a 0 0) ((mem_A ..).2 rfl) ((mem_B ..).2 rfl) (by simp [A,B])⟩

theorem link_B {n : ℕ} (b : Fin (n+1)) :
    (linkGraph (K n) (B b)).Connected := by
  apply link_connected_chain (B b) (fun s => s < 2*n+2)
    (fun s h => tri (parA n s h) b (parK s))
  · intro i j l _ hj _ hlj
    omega
  · intro i hi
    exact ⟨tri_mem _ _ _, (mem_B ..).2 rfl⟩
  · intro t ht hv
    obtain ⟨i,j,k,rfl⟩ := mem_fs.mp ht
    have hb := (mem_B ..).1 hv
    subst j
    obtain ⟨h,hi,hk⟩ := split_par i k
    exact ⟨_,h,by rw [hi,hk]⟩
  · intro i hi hj
    by_cases h : i%2 = 0
    · have he : parA n i hi = parA n (i+1) hj := Fin.ext (by simp [parA]; omega)
      exact ⟨A _, by simp [A,B], (mem_A ..).2 rfl, (mem_A ..).2 he⟩
    · have he : idx (parA n i hi) b (parK i) = idx (parA n (i+1) hj) b (parK (i+1)) :=
        Fin.ext (by simp [idx,parA,parK]; omega)
      exact ⟨D _, by simp [B,D], (mem_D ..).2 rfl, (mem_D ..).2 he⟩
  · exact ⟨A 0, triangle_adj (tri_mem 0 b 0) ((mem_B ..).2 rfl) ((mem_A ..).2 rfl) (by simp [A,B])⟩


def validD {n : ℕ} (d : Fin (2*n+2)) (s : ℕ) : Prop :=
  s < 2*n+2 ∧ s/2+s%2 ≤ d.val ∧ d.val ≤ s/2+s%2+n

def otherB {n : ℕ} (d : Fin (2*n+2)) (s : ℕ) (h : validD d s) : Fin (n+1) :=
  ⟨d.val - (s/2+s%2), by have := h.2.2; omega⟩

theorem some_tri_D {n : ℕ} (d : Fin (2*n+2)) :
    ∃ a b k, d = idx a b k := by
  let a : Fin (n+1) := ⟨min d.val n, by omega⟩
  let b : Fin (n+1) := ⟨min (d.val-a.val) n, by omega⟩
  let k : Fin 2 := ⟨d.val-a.val-b.val, by
    dsimp [a,b]
    omega⟩
  refine ⟨a,b,k,Fin.ext ?_⟩
  simp [idx,a,b,k]

theorem link_D {n : ℕ} (d : Fin (2*n+2)) :
    (linkGraph (K n) (D d)).Connected := by
  apply link_connected_chain (D d) (validD d)
    (fun s h => tri (parA n s h.1) (otherB d s h) (parK s))
  · intro i j l hi hj hil hlj
    unfold validD at *
    omega
  · intro i hi
    refine ⟨tri_mem _ _ _, (mem_D ..).2 (Fin.ext ?_)⟩
    have h := hi.2.1
    simp [idx,parA,parK,otherB]
    omega
  · intro t ht hv
    obtain ⟨a,b,k,rfl⟩ := mem_fs.mp ht
    have he := congrArg Fin.val ((mem_D ..).1 hv)
    simp [idx] at he
    obtain ⟨h,ha,hk⟩ := split_par a k
    let s := 2*a.val+k.val
    have hs : validD d s := by
      unfold validD
      dsimp [s]
      omega
    have hb : otherB d s hs = b := by
      apply Fin.ext
      simp [otherB,s]
      omega
    exact ⟨s, hs, by rw [ha,hb,hk]⟩
  · intro i hi hj
    by_cases h : i%2 = 0
    · have he : parA n i hi.1 = parA n (i+1) hj.1 := Fin.ext (by simp [parA]; omega)
      exact ⟨A _, by simp [A,D], (mem_A ..).2 rfl, (mem_A ..).2 he⟩
    · have he : otherB d i hi = otherB d (i+1) hj := Fin.ext (by simp [otherB]; omega)
      exact ⟨B _, by simp [B,D], (mem_B ..).2 rfl, (mem_B ..).2 he⟩
  · obtain ⟨a,b,k,h⟩ := some_tri_D d
    exact ⟨A a, triangle_adj (tri_mem a b k) ((mem_D ..).2 h) ((mem_A ..).2 rfl) (by simp [A,D])⟩

theorem K_surface (n : ℕ) : IsSurfaceWithBoundary (K n) := by
  constructor
  · intro u v h
    exact edge_cards h
  · intro v
    rcases v with v|v
    · exact link_A v
    · rcases v with v|v
      · exact link_B v
      · exact link_D v

theorem boundary_A {n : ℕ} (a : Fin (n+1)) : IsBoundaryVertex (K n) (A a) := by
  let d := idx a 0 0
  refine ⟨D d, triangle_adj (tri_mem a 0 0) ((mem_A ..).2 rfl) ((mem_D ..).2 rfl) (by simp [A,D]), ?_⟩
  have he : incidentFaces (K n) (A a) (D d) = {tri a 0 0} := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht,ha,hd⟩ := Finset.mem_filter.mp ht
      obtain ⟨i,j,k,rfl⟩ := mem_fs.mp ht
      have hei := (mem_A ..).1 ha
      subst i
      have hd' := congrArg Fin.val ((mem_D ..).1 hd)
      change a.val + 0 + 0 = a.val + j.val + k.val at hd'
      have hj : j = 0 := Fin.ext (by change j.val = 0; omega)
      have hk : k = 0 := Fin.ext (by change k.val = 0; omega)
      subst j; subst k
      simp
    · intro ht
      have : t = tri a 0 0 := Finset.mem_singleton.mp ht
      subst t
      exact Finset.mem_filter.mpr ⟨tri_mem _ _ _, (mem_A ..).2 rfl, (mem_D ..).2 rfl⟩
  rw [he,Finset.card_singleton]

theorem K_near (n : ℕ) (v : Vert n) :
    ∃ b : Vert n, IsBoundaryVertex (K n) b ∧ (K n).skeleton.Reachable v b ∧ (K n).skeleton.dist v b ≤ 1 := by
  rcases v with v|v
  · exact ⟨A v, boundary_A v, SimpleGraph.Reachable.rfl, by simp [A]⟩
  · rcases v with v|v
    · have h : (K n).skeleton.Adj (B v) (A 0) :=
        triangle_adj (tri_mem 0 v 0) ((mem_B ..).2 rfl) ((mem_A ..).2 rfl) (by simp [A,B])
      exact ⟨A 0,boundary_A 0,h.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr h).le⟩
    · obtain ⟨a,b,k,h⟩ := some_tri_D v
      have hadj : (K n).skeleton.Adj (D v) (A a) :=
        triangle_adj (tri_mem a b k) ((mem_D ..).2 h) ((mem_A ..).2 rfl) (by simp [A,D])
      exact ⟨A a,boundary_A a,hadj.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le⟩


theorem count_colors {n C : ℕ} {W : Type} [DecidableEq W] (f : Vert n → W)
    (hface : ∀ t ∈ (K n).faces, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, f a = f b ∨ f a = f c ∨ f b = f c)
    (hfib : ∀ w : W, (Finset.univ.filter (fun v : Vert n => f v = w)).card ≤ C) :
    (n+1)*(n+1) ≤ (4*(n+1))*C := by
  classical
  have hc : ∀ q : Fin (n+1) × Fin (n+1), ∃ p : Vert n × Vert n,
      p.1 ≠ p.2 ∧ p.1 ∈ tri q.1 q.2 0 ∧ p.2 ∈ tri q.1 q.2 0 ∧ f p.2 = f p.1 := by
    intro ⟨a,b⟩
    have ha : A a ∈ tri a b 0 := (mem_A ..).2 rfl
    have hb : B b ∈ tri a b 0 := (mem_B ..).2 rfl
    have hd : D (idx a b 0) ∈ tri a b 0 := (mem_D ..).2 rfl
    rcases hface _ (tri_mem a b 0) _ ha _ hb _ hd with h|h|h
    · exact ⟨(A a,B b), by simp [A,B], ha,hb,h.symm⟩
    · exact ⟨(A a,D (idx a b 0)), by simp [A,D], ha,hd,h.symm⟩
    · exact ⟨(B b,D (idx a b 0)), by simp [B,D], hb,hd,h.symm⟩
  choose p hp using hc
  let fibers (v : Vert n) := Finset.univ.filter (fun u : Vert n => f u = f v)
  let g (q : Fin (n+1) × Fin (n+1)) : Σ v : Vert n, fibers v :=
    ⟨(p q).1, ⟨(p q).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp q).2.2.2⟩⟩⟩
  have gi : Function.Injective g := by
    intro q q' he
    have hh : p q = p q' := congrArg (fun s : Σ v : Vert n, fibers v => (s.1,s.2.val)) he
    have ht := edge_unique (hp q).1 (hp q).2.1 (hp q).2.2.1
      (by rw [hh]; exact (hp q').2.1) (by rw [hh]; exact (hp q').2.2.1)
    apply Prod.ext
    · apply (mem_A ..).1
      rw [← ht]
      exact (mem_A ..).2 rfl
    · apply (mem_B ..).1
      rw [← ht]
      exact (mem_B ..).2 rfl
  have h := Fintype.card_le_of_injective g gi
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma] at h
  have hbound : (∑ v : Vert n, Fintype.card (fibers v)) ≤ ∑ _v : Vert n, C := by
    apply Finset.sum_le_sum
    intro v _
    rw [Fintype.card_coe]
    exact hfib (f v)
  have h' := h.trans hbound
  simp [Vert, Fintype.card_sum] at h'
  nlinarith

end OMA.Aux_mo_283645

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283645.main) := by
  open OMA.S_mo_283645 OMA.Aux_mo_283645 in
  intro h
  obtain ⟨C,hC⟩ := h 1
  obtain ⟨W, hW, G, f, _, hface, hfib⟩ :=
    hC (Vert (4*C)) (K (4*C)) (K_surface _) (K_near _)
  let _ : DecidableEq W := hW
  have hh := count_colors f hface hfib
  nlinarith
