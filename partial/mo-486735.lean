import OMAStatements.S_mo_486735
import Mathlib

-- ID: mo-486735
-- UTC: 2026-12-26T17:29:30Z
-- SHA: 110fdc13a451cf31f9803b581f046768d070b4ba
-- Model: GPT-6
-- The missing step is to construct detours avoiding a fixed shadow
-- of the deleted ideal point, uniformly as the excluded ball grows.
open OMA.S_mo_486735 Set Filter SimpleGraph
open scoped Topology

variable {V : Type*} (G : SimpleGraph V) (o : V)

theorem OMA.partial_1 (lf : ∀ v, (G.neighborSet v).Finite)
    (p : ℕ → ℕ → V) (start : ∀ n, p n 0 = o)
    (geo : ∀ n i j, i ≤ j → j ≤ n → G.dist (p n i) (p n j) = j-i) :
    ∃ r : Ray G o, ∀ i, ∀ᶠ n in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ),
      p n i = r.val i := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have tail (m : ℕ) : ∀ᶠ n in (U : Filter ℕ), m ≤ n :=
    (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)
  have coord (i : ℕ) : ∃ v, ∀ᶠ n in (U : Filter ℕ), p n i = v := by
    induction i with
    | zero => exact ⟨o, Eventually.of_forall start⟩
    | succ i ih =>
      obtain ⟨v,hv⟩ := ih
      have h : (⋃ w ∈ G.neighborSet v, {n | p n (i+1) = w}) ∈ U := by
        change ∀ᶠ n in (U : Filter ℕ), n ∈ (⋃ w ∈ G.neighborSet v, {k | p k (i+1) = w})
        filter_upwards [hv, tail (i+1)] with n hn ht
        refine mem_iUnion₂.mpr ⟨p n (i+1), ?_, rfl⟩
        rw [← hn]
        exact dist_eq_one_iff_adj.mp (by simpa using geo n i (i+1) (by omega) ht)
      obtain ⟨w,_,hw⟩ := (Ultrafilter.finite_biUnion_mem_iff (lf v)).mp h
      exact ⟨w,hw⟩
  choose r hr using coord
  have hd (i j : ℕ) (hij : i ≤ j) : G.dist (r i) (r j) = j-i := by
    obtain ⟨n,hi,hj,ht⟩ := ((hr i).and ((hr j).and (tail j))).exists
    rw [← hi, ← hj]
    exact geo n i j hij ht
  obtain ⟨n,hn⟩ := (hr 0).exists
  refine ⟨⟨r, hn.symm.trans (start n), ?_⟩, hr⟩
  intro i j
  rcases le_total i j with h|h
  · rw [hd i j h, Nat.dist_eq_sub_of_le h]
  · rw [SimpleGraph.dist_comm, hd j i h, Nat.dist_comm, Nat.dist_eq_sub_of_le h]

set_option maxHeartbeats 1500000 in
theorem OMA.partial_2 (con : G.Connected) (lf : ∀ v, (G.neighborSet v).Finite)
    (tr : ∀ v w, ∃ e : G ≃g G, e v = w)
    (δ : ℕ) (hyp : ∀ a b c d, G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ)
    (r : Ray G o) (v : V) :
    ∃ x : Ray G o, G.dist v (x.val (G.dist o v)) ≤ 2*δ := by
  have iso_le (e : G ≃g G) (a b : V) : G.dist (e a) (e b) ≤ G.dist a b := by
    obtain ⟨w,hw⟩ := con.exists_walk_length_eq_dist a b
    simpa [hw] using dist_le (w.map e.toHom)
  have iso (e : G ≃g G) (a b : V) : G.dist (e a) (e b) = G.dist a b :=
    le_antisymm (iso_le e a b) (by simpa using iso_le e.symm (e a) (e b))
  let d := G.dist o v
  have far (n : ℕ) : ∃ w, n ≤ G.dist o w ∧ d + G.dist v w ≤ G.dist o w + δ := by
    let m := n + δ
    obtain ⟨e,he⟩ := tr (r.val m) v
    let a := e (r.val 0)
    let b := e (r.val (m+m))
    have ha : G.dist v a = m := by rw [← he]; simp [a, iso, r.property.2, Nat.dist_zero_right]
    have hb : G.dist v b = m := by
      rw [← he]; simp [b, iso, r.property.2, Nat.dist_eq_sub_of_le]
    have hab : G.dist a b = m+m := by simp [a,b,iso,r.property.2,Nat.dist_zero_left]
    have h := hyp o v a b
    change d + _ ≤ _ at h
    rcases le_total (G.dist o a) (G.dist o b) with h'|h'
    · exact ⟨b, by omega, by omega⟩
    · exact ⟨a, by omega, by omega⟩
  choose w hw using far
  choose p hp using fun n => con.exists_walk_length_eq_dist o (w n)
  have upper (n i j : ℕ) (h : i ≤ j) (hj : j ≤ (p n).length) :
      G.dist ((p n).getVert i) ((p n).getVert j) ≤ j-i := by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j he ih =>
      have t := (con ((p n).getVert i) ((p n).getVert j)).dist_triangle_left
        ((p n).getVert (j+1))
      have h1 := dist_eq_one_iff_adj.mpr ((p n).adj_getVert_succ hj)
      have := ih (by omega)
      omega
  have geo (n i j : ℕ) (h : i ≤ j) (hj : j ≤ G.dist o (w n)) :
      G.dist ((p n).getVert i) ((p n).getVert j) = j-i := by
    rw [← hp] at hj
    have h1 := upper n 0 i (Nat.zero_le _) (h.trans hj)
    have h2 := upper n i j h hj
    have h3 := upper n j (p n).length hj le_rfl
    rw [Walk.getVert_zero] at h1
    rw [Walk.getVert_length] at h3
    have h4 := (con o ((p n).getVert i)).dist_triangle_left ((p n).getVert j)
    have h5 := (con o ((p n).getVert j)).dist_triangle_left (w n)
    have := hp n
    omega
  obtain ⟨x,hx⟩ := OMA.partial_1 G o lf (fun n => (p n).getVert)
    (fun n => (p n).getVert_zero) (fun n i j h hj => geo n i j h (hj.trans (hw n).1))
  obtain ⟨n,he,hn⟩ := ((hx d).and ((eventually_ge_atTop d).filter_mono
    (Ultrafilter.of_le _))).exists
  have hd := hn.trans (hw n).1
  have h1 := geo n 0 d (Nat.zero_le _) hd
  have h2 := geo n d (p n).length (by rwa [hp]) (hp n).le
  rw [Walk.getVert_zero, Nat.sub_zero] at h1
  rw [Walk.getVert_length, hp] at h2
  have h3 := hyp v ((p n).getVert d) o (w n)
  rw [SimpleGraph.dist_comm (u := v) (v := o), SimpleGraph.dist_comm (u := (p n).getVert d) (v := o)] at h3
  have h4 := (hw n).2
  refine ⟨x, ?_⟩
  change G.dist v (x.val d) ≤ _
  rw [← he]
  unfold d at *
  omega

set_option maxHeartbeats 2000000 in
theorem OMA.partial_3 (con : G.Connected) (lf : ∀ v, (G.neighborSet v).Finite)
    (tr : ∀ v w, ∃ e : G ≃g G, e v = w)
    (δ : ℕ) (hyp : ∀ a b c d, G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ) :
    letI : TopologicalSpace V := ⊥
    ∀ S : Set (Boundary G con o),
    (∀ x y : Ray G o, Quotient.mk (raySetoid G con o) x ∈ S →
      Quotient.mk (raySetoid G con o) y ∈ S →
      ∃ (m : ℕ) (W : Set V),
        (∀ r : Ray G o, r.val m ∈ W → Quotient.mk (raySetoid G con o) r ∈ S) ∧
        ∀ n : ℕ,
        let A := {v | n ≤ G.dist o v ∧ ∀ r : Ray G o,
          G.dist v (r.val (G.dist o v)) ≤ 2*δ → r.val m ∈ W}
        ∃ (t : ℕ) (hx : x.val t ∈ A) (hy : y.val t ∈ A),
          (G.induce A).Reachable ⟨_, hx⟩ ⟨_, hy⟩) →
    IsPreconnected S := by
  let _ : TopologicalSpace V := ⊥
  intro S det U B hu hb cover left right
  classical
  by_contra sep
  let q := Quotient.mk (raySetoid G con o)
  obtain ⟨a, ha, au⟩ := left
  obtain ⟨b, hb', bb⟩ := right
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  obtain ⟨m,W,safe,path⟩ := det x y ha hb'
  have rad (r : Ray G o) (i : ℕ) : G.dist o (r.val i) = i := by
    simpa only [r.property.1,Nat.dist_zero_left] using r.property.2 0 i
  have bound (r s : Ray G o) (i j k : ℕ) (hj : i ≤ j) (hk : i ≤ k)
      (close : G.dist (r.val j) (s.val k) ≤ 4*δ+1) :
      G.dist (r.val i) (s.val i) ≤ 10*δ+2 := by
    have h1 := hyp o (r.val j) (r.val i) (s.val k)
    rw [rad, rad, rad, r.property.2, Nat.dist_comm, Nat.dist_eq_sub_of_le hj] at h1
    have h2 := hyp o (s.val k) (s.val i) (r.val i)
    rw [rad, rad, rad, s.property.2, Nat.dist_comm, Nat.dist_eq_sub_of_le hk,
      SimpleGraph.dist_comm (u := s.val k) (v := r.val i),
      SimpleGraph.dist_comm (u := s.val i) (v := r.val i)] at h2
    have h3 := (con o (r.val j)).dist_triangle_left (s.val k)
    rw [rad, rad] at h3
    have h4 := (con o (s.val k)).dist_triangle_left (r.val j)
    rw [rad, rad, SimpleGraph.dist_comm (u := s.val k)] at h4
    omega
  let L : Filter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have tail (i : ℕ) : ∀ᶠ n in L, i ≤ n :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  have lim (f : ℕ → Ray G o) : ∃ r : Ray G o,
      (∀ i, ∀ᶠ n in L, (f n).val i = r.val i) ∧ Tendsto (q ∘ f) L (𝓝 (q r)) := by
    obtain ⟨r, hr⟩ := OMA.partial_1 G o lf (fun n => (f n).val)
      (fun n => (f n).property.1) (fun n i j h _ =>
        ((f n).property.2 i j).trans (Nat.dist_eq_sub_of_le h))
    have ht : Tendsto f L (𝓝 r) := tendsto_subtype_rng.mpr
      (tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' (EventuallyEq.symm (hr i)))
    have cq : Continuous q := continuous_quotient_mk'
    exact ⟨r,hr,cq.continuousAt.tendsto.comp ht⟩
  have uniform : ∃ n : ℕ, ∀ (r s : Ray G o) (j k : ℕ), n ≤ j → n ≤ k →
      r.val m ∈ W → s.val m ∈ W → G.dist (r.val j) (s.val k) ≤ 4*δ+1 →
      q r ∈ U → q s ∈ U := by
    by_contra! h
    choose f g j k hj hk hf hg close fu gu using h
    obtain ⟨r,hr,rt⟩ := lim f
    obtain ⟨s,hs,st⟩ := lim g
    have eq : q r = q s := by
      apply Quotient.sound
      refine ⟨10*δ+2, fun i => ?_⟩
      obtain ⟨n,h1,h2,h3⟩ := ((hr i).and ((hs i).and (tail i))).exists
      rw [← h1, ← h2]
      exact bound _ _ i _ _ (h3.trans (hj n)) (h3.trans (hk n)) (close n)
    obtain ⟨n,hn⟩ := (hr m).exists
    have hS := safe r (hn ▸ hf n)
    rcases cover hS with hU|hB
    · change q r ∈ U at hU
      rw [eq] at hU
      obtain ⟨l,hl⟩ := (st.eventually (hu.eventually_mem hU)).exists
      exact gu l hl
    · obtain ⟨l,hl,he⟩ := ((rt.eventually (hb.eventually_mem hB)).and (hr m)).exists
      exact sep ⟨q (f l), safe _ (hf l), fu l, hl⟩
  obtain ⟨n,unif⟩ := uniform
  choose R hR using OMA.partial_2 G o con lf tr δ hyp x
  let A := {v | n ≤ G.dist o v ∧ ∀ r : Ray G o,
          G.dist v (r.val (G.dist o v)) ≤ 2*δ → r.val m ∈ W}
  obtain ⟨t,hx,hy,⟨p⟩⟩ := path n
  have move (v w : A) (h : (G.induce A).Adj v w) (hv : q (R v) ∈ U) :
      q (R w) ∈ U := by
    refine unif _ _ _ _ v.property.1 w.property.1 (v.property.2 _ (hR v))
      (w.property.2 _ (hR w)) ?_ hv
    have h1 := (con ((R v).val (G.dist o v)) v).dist_triangle_left
      ((R w).val (G.dist o w))
    rw [SimpleGraph.dist_comm (v := (v : V)) (u := (R v).val _)] at h1
    have h2 := (con v w).dist_triangle_left ((R w).val (G.dist o w))
    have h3 := dist_eq_one_iff_adj.mpr (induce_adj.mp h)
    have h4 := hR v
    have h5 := hR w
    omega
  have along {v w : A} (p : (G.induce A).Walk v w) : q (R v) ∈ U → q (R w) ∈ U := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun h0 => ih (move _ _ h h0)
  change n ≤ G.dist o (x.val t) ∧ ∀ r : Ray G o,
    G.dist (x.val t) (r.val (G.dist o (x.val t))) ≤ 2*δ → r.val m ∈ W at hx
  change n ≤ G.dist o (y.val t) ∧ ∀ r : Ray G o,
    G.dist (y.val t) (r.val (G.dist o (y.val t))) ≤ 2*δ → r.val m ∈ W at hy
  simp only [rad] at hx hy
  have start := unif x (R (x.val t)) t t hx.1 hx.1 (hx.2 x (by simp))
    (hx.2 _ (by simpa only [rad] using hR (x.val t)))
    (by have h := hR (x.val t); rw [rad] at h; omega) au
  have finish := unif (R (y.val t)) y t t hy.1 hy.1
    (hy.2 _ (by simpa only [rad] using hR (y.val t))) (hy.2 y (by simp))
    (by rw [SimpleGraph.dist_comm]; have h := hR (y.val t); rw [rad] at h; omega)
    (along p start)
  exact sep ⟨q y, hb', finish, bb⟩

theorem OMA.partial_4 (con : G.Connected) (lf : ∀ v, (G.neighborSet v).Finite)
    (tr : ∀ v w, ∃ e : G ≃g G, e v = w)
    (hyp : IsHyperbolic G) (one : IsOneEnded G) :
    letI : TopologicalSpace V := ⊥
    IsPreconnected (univ : Set (Boundary G con o)) := by
  obtain ⟨δ,h⟩ := hyp
  apply OMA.partial_3 G o con lf tr δ h
  intro x y _ _
  refine ⟨0,univ, fun _ _ => mem_univ _, ?_⟩
  intro n
  let A := {v | n ≤ G.dist o v ∧ ∀ r : Ray G o,
          G.dist v (r.val (G.dist o v)) ≤ 2*δ → r.val 0 ∈ (univ : Set V)}
  have balls (k : ℕ) : {v | G.dist o v ≤ k}.Finite := by
    induction k with
    | zero =>
      apply (finite_singleton o).subset
      intro v hv
      exact ((con o v).dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)).symm
    | succ k ih =>
      apply ((finite_singleton o).union (ih.biUnion (fun v _ => lf v))).subset
      intro v hv
      change G.dist o v ≤ k+1 at hv
      rw [SimpleGraph.dist_comm] at hv
      obtain ⟨p,hp⟩ := con.exists_walk_length_eq_dist v o
      cases p with
      | nil => exact .inl rfl
      | @cons a b c hab p =>
        right
        apply mem_iUnion₂.mpr
        refine ⟨b, ?_, hab.symm⟩
        change G.dist _ b ≤ k
        rw [SimpleGraph.dist_comm]
        simp only [Walk.length_cons] at hp
        have := dist_le p
        omega
  have fin : Aᶜ.Finite := (balls n).subset fun v hv => by
    by_contra hn
    exact hv ⟨le_of_not_ge hn, fun _ _ => mem_univ _⟩
  have uniq : ∃! C : (G.induce A).ConnectedComponent, C.supp.Infinite := by
    have hh := one Aᶜ fin
    rw [show (Aᶜ)ᶜ = A from compl_compl A] at hh
    exact hh
  have rad (r : Ray G o) (i : ℕ) : G.dist o (r.val i) = i := by
    simpa only [r.property.1,Nat.dist_zero_left] using r.property.2 0 i
  have good (r : Ray G o) (i : ℕ) : r.val (n+i) ∈ A :=
    ⟨by rw [rad]; omega, fun _ _ => mem_univ _⟩
  let f := fun (r : Ray G o) (i : ℕ) => (⟨_,good r i⟩ : A)
  let H := G.induce A
  have inf (r : Ray G o) : (H.connectedComponentMk (f r 0)).supp.Infinite := by
    have inj : Function.Injective (f r) := by
      intro i j he
      have e : r.val (n+i) = r.val (n+j) := congrArg Subtype.val he
      have hd := congrArg (G.dist o) e
      rw [rad,rad] at hd
      omega
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    rw [ConnectedComponent.mem_supp_iff]
    induction i with
    | zero => rfl
    | succ i ih =>
      have adj : H.Adj (f r i) (f r (i+1)) := by
        apply induce_adj.mpr
        apply dist_eq_one_iff_adj.mp
        change G.dist (r.val (n+i)) (r.val (n+(i+1))) = 1
        rw [r.property.2, Nat.dist_eq_sub_of_le (by omega)]
        omega
      exact (ConnectedComponent.sound adj.symm.reachable).trans ih
  exact ⟨n+0, good x 0, good y 0, ConnectedComponent.eq.mp (uniq.unique (inf x) (inf y))⟩

set_option maxHeartbeats 1000000 in
theorem OMA.partial_5 (con : G.Connected) (lf : ∀ v, (G.neighborSet v).Finite)
    (tr : ∀ v w, ∃ e : G ≃g G, e v = w)
    (δ : ℕ) (hyp : ∀ a b c d, G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ)
    (z : Ray G o)
    (detour : ∀ x y : Ray G o,
      (∀ D : ℕ, ∃ i, D < G.dist (x.val i) (z.val i)) →
      (∀ D : ℕ, ∃ i, D < G.dist (y.val i) (z.val i)) →
      ∃ m : ℕ, ∀ n : ℕ,
        let A := {v | n ≤ G.dist o v ∧ G.dist o v + 4*δ < G.dist v (z.val m) + m}
        ∃ (t : ℕ) (hx : x.val t ∈ A) (hy : y.val t ∈ A),
          (G.induce A).Reachable ⟨_, hx⟩ ⟨_, hy⟩) :
    letI : TopologicalSpace V := ⊥
    IsPreconnected ({Quotient.mk (raySetoid G con o) z}ᶜ : Set (Boundary G con o)) := by
  apply OMA.partial_3 G o con lf tr δ hyp
  intro x y hx hy
  have far (r : Ray G o) (h : Quotient.mk (raySetoid G con o) r ≠
      Quotient.mk (raySetoid G con o) z) (D : ℕ) : ∃ i, D < G.dist (r.val i) (z.val i) := by
    by_contra! h'
    exact h (Quotient.sound ⟨D,h'⟩)
  obtain ⟨m,hm⟩ := detour x y (far x hx) (far y hy)
  have rad (r : Ray G o) (i : ℕ) : G.dist o (r.val i) = i := by
    simpa only [r.property.1,Nat.dist_zero_left] using r.property.2 0 i
  refine ⟨m, {w | 2*δ < G.dist w (z.val m)}, ?_, ?_⟩
  · intro r hr
    apply mem_compl_singleton_iff.mpr
    intro he
    obtain ⟨D,hD⟩ := Quotient.exact he
    let j := m+D
    have hj : m ≤ j := by omega
    have h1 := hyp o (r.val j) (r.val m) (z.val j)
    rw [rad, rad, rad, r.property.2, Nat.dist_comm, Nat.dist_eq_sub_of_le hj] at h1
    have h2 := hyp o (z.val j) (z.val m) (r.val m)
    rw [rad, rad, rad, z.property.2, Nat.dist_comm, Nat.dist_eq_sub_of_le hj,
      SimpleGraph.dist_comm (u := z.val j) (v := r.val m),
      SimpleGraph.dist_comm (u := z.val m) (v := r.val m)] at h2
    change 2*δ < G.dist (r.val m) (z.val m) at hr
    have h3 : G.dist (r.val j) (z.val j) ≤ D := hD j
    omega
  · intro n
    let A := {v | max n m ≤ G.dist o v ∧ G.dist o v + 4*δ < G.dist v (z.val m) + m}
    let B := {v | n ≤ G.dist o v ∧ ∀ r : Ray G o,
      G.dist v (r.val (G.dist o v)) ≤ 2*δ → 2*δ < G.dist (r.val m) (z.val m)}
    have sub : A ⊆ B := by
      rintro v ⟨h,h'⟩
      refine ⟨(le_max_left _ _).trans h, ?_⟩
      intro r hr
      have h1 := (con v (r.val (G.dist o v))).dist_triangle_left (r.val m)
      have h2 := (con v (r.val m)).dist_triangle_left (z.val m)
      rw [r.property.2, Nat.dist_comm, Nat.dist_eq_sub_of_le ((le_max_right _ _).trans h)] at h1
      omega
    obtain ⟨t,ht,ht',p⟩ := hm (max n m)
    exact ⟨t, sub ht, sub ht', p.map (G.induceHomOfLE sub).toHom⟩
