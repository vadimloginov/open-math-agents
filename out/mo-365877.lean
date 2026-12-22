import OMAStatements.S_mo_365877
import Mathlib
-- ID: mo-365877
-- UTC: 2026-12-22T07:23:52.907Z
-- SHA: b8355c87f683f5f52bde20dde1fd190731f0e5d3
-- Model: GPT-6
open OMA.S_mo_365877
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_365877.main := by
  classical
  intro I A _ _ _ F O B
  have sent (k) : IsSentence (codingSentence O k) := O.probe_sentence _
  refine ⟨sent, ?_⟩
  have fin (p : Formula A) : (freeVars p).Finite := by
    induction p with
    | equal x y => simp [freeVars]
    | rel r xs => simp [freeVars]
    | not p h => exact h
    | and p q h k => exact h.union k
    | existsBlock u p h => exact h.sdiff
    | subst f p h => exact h.image _
  have loc (M : Structure A) (p : Formula A) (v w : A → A)
      (e : Set.EqOn v w (freeVars p)) : Satisfies M p v ↔ Satisfies M p w := by
    induction p generalizing v w with
    | equal x y =>
      rw [Satisfies, Satisfies, e (show x ∈ freeVars _ by simp [freeVars]),
        e (show y ∈ freeVars _ by simp [freeVars])]
    | rel r xs =>
      rw [Satisfies, Satisfies, List.map_congr_left (fun x hx => e (show x ∈ freeVars _ from hx))]
    | not p h => exact not_congr (h v w e)
    | and p q h k =>
      exact and_congr (h v w (e.mono Set.subset_union_left)) (k v w (e.mono Set.subset_union_right))
    | subst f p h => exact h _ _ (fun x hx => e (Set.mem_image_of_mem _ hx))
    | existsBlock u p h =>
      suffices ∀ v w, Set.EqOn v w (freeVars (.existsBlock u p)) →
          Satisfies M (.existsBlock u p) v → Satisfies M (.existsBlock u p) w from
        ⟨this v w e, this w v e.symm⟩
      intro a b hab ha
      rw [Satisfies] at ha ⊢
      obtain ⟨z,hz,hc,hs⟩ := ha
      refine ⟨fun x => if x ∈ u.val then z x else b x, fun x hx => if_neg hx,
        fun x hx => by simpa [hx] using hc x hx, (h z _ ?_).mp hs⟩
      intro x hx
      by_cases he : x ∈ u.val
      · simp [he]
      · simp [he, hz x he, hab (show x ∈ freeVars (.existsBlock u p) from ⟨hx,he⟩)]
  have down {C : Type} {n m : ℕ} {X Y : Structure C}
      (h : ElemAgree n X Y) (le : m ≤ n) : ElemAgree m X Y :=
    fun p hp => h p (hp.trans le)
  have triangle {C : Type} {X Y Z : Structure C} {n : ℕ}
      (xy : X.carrier ⊆ Y.carrier) (yz : Y.carrier ⊆ Z.carrier)
      (xz : ElemAgree (n+1) X Z) (hy : ElemAgree n Y Z) : ElemAgree (n+1) X Y := by
    intro p hp v hv
    have low : ElemAgree n X Y := fun q hq w hw =>
      (xz q (by omega) w hw).trans (hy q hq w (fun x hx => xy (hw x hx))).symm
    induction p generalizing v with
    | equal x y => exact Iff.rfl
    | rel r xs => exact low _ (by simp [qDepth]) v hv
    | not p ih => exact not_congr (ih hp v hv)
    | and p q ih jh =>
      rw [qDepth, max_le_iff] at hp
      exact and_congr (ih hp.1 v (fun x hx => hv x (Or.inl hx)))
        (jh hp.2 v (fun x hx => hv x (Or.inr hx)))
    | subst f p ih => exact ih hp _ (fun x hx => hv _ (Set.mem_image_of_mem _ hx))
    | existsBlock u p ih =>
      have he := xz _ hp v hv
      simp only [qDepth] at hp
      rw [Satisfies, Satisfies] at he ⊢
      constructor
      · rintro ⟨w,hw,hc,hs⟩
        refine ⟨w,hw,fun x hx => xy (hc x hx), (low p (by omega) w ?_).mp hs⟩
        intro x hx
        by_cases h : x ∈ u.val
        · exact hc x h
        · rw [hw x h]; exact hv x ⟨hx,h⟩
      · rintro ⟨w,hw,hc,hs⟩
        refine he.mpr ⟨w,hw,fun x hx => yz (hc x hx), (hy p (by omega) w ?_).mp hs⟩
        intro x hx
        by_cases h : x ∈ u.val
        · exact hc x h
        · rw [hw x h]; exact xy (hv x ⟨hx,h⟩)
  let adm := Admissible F.axioms F.isSmall
  let lit (p : Formula A) (b : Prop) := if b then p else Formula.not p
  have lf (p b) : freeVars (lit p b) = freeVars p := by simp [lit]; split <;> rfl
  have ld (p b) : qDepth (lit p b) = qDepth p := by simp [lit]; split <;> rfl
  have leval (N : Structure A) (p b) : Eval N (lit p b) ↔ (Eval N p ↔ b) := by
    by_cases h : b <;> simp [lit,h,Eval,Satisfies]
  have flip (n) (p : Formula A) (b : Prop) (s : IsSentence p) (d : qDepth p ≤ n)
      (N) (ha : adm N) (he : Eval N p) :
      ∃ M, adm M ∧ Eval M p ∧ (Eval M (O.probe n) ↔ b) := by
    by_contra! h
    have t := O.complete n p (¬ b) s d (by
      intro M a e
      specialize h M a e
      tauto) N ha he
    have k := Nat.find_spec t
    have eq := (O.sound n _ N ha k).symm.trans (O.diagonal n _ N ha k (fun _ => Nat.find_min t))
    tauto
  let bit (S : SourceChain I B) (i : I) (k : ℕ) := Eval (S.stage i) (S.code k)
  let code (S : SourceChain I B) (i : I) (k : ℕ) := lit (codingSentence O k) (bit S i k)
  have cs (S i k) : freeVars (code S i k) = ∅ := (lf _ _).trans (sent k)
  have pd (k) : k+1 ≤ probeDepth O k := by
    induction k with
    | zero => simp [probeDepth]
    | succ k ih => rw [probeDepth]; omega
  have realize (S i) (N : Structure A) (ha : adm N) (p : Formula A)
      (hp : Eval N p) (hc : freeVars p ⊆ N.carrier)
      (pre : ∀ k < qDepth p, Eval N (code S i k)) (K : ℕ) :
      ∃ M, adm M ∧ (∀ k < K, Eval M (code S i k)) ∧
        ∃ v, InCarrier M (freeVars p) v ∧ Satisfies M p v := by
    let u : VarBlock A := ⟨freeVars p, fin p⟩
    let q := Formula.existsBlock u p
    have qs : IsSentence q := by simp [IsSentence,q,freeVars,u]
    have qe : Eval N q := ⟨id,fun _ _ => rfl,fun _ hx => hc hx,hp⟩
    have pack (k : ℕ) : ∃ r : Formula A, IsSentence r ∧
        qDepth r ≤ max (qDepth q) (probeDepth O k) ∧
        ∀ M, Eval M r ↔ Eval M q ∧ ∀ j < k, Eval M (code S i j) := by
      induction k with
      | zero => exact ⟨q,qs,le_max_left _ _,by simp⟩
      | succ k ih =>
        obtain ⟨r,s,d,e⟩ := ih
        refine ⟨.and r (code S i k), ?_, ?_, ?_⟩
        · simp [IsSentence,freeVars,cs,show freeVars r = ∅ from s]
        · unfold code codingSentence
          rw [qDepth,ld,probeDepth]
          omega
        · intro M
          change (Eval M r ∧ Eval M (code S i k)) ↔ _
          rw [e, Nat.forall_lt_succ_right]
          tauto
    have ex (k : ℕ) : ∃ M, adm M ∧ Eval M q ∧ ∀ j < k, Eval M (code S i j) := by
      induction k with
      | zero => exact ⟨N,ha,qe,by simp⟩
      | succ k ih =>
        by_cases h : k < qDepth p
        · exact ⟨N,ha,qe,fun j hj => pre j (by omega)⟩
        obtain ⟨r,s,d,e⟩ := pack k
        obtain ⟨M,a,hm⟩ := ih
        have dd : qDepth q = qDepth p + 1 := rfl
        obtain ⟨L,al,el,bl⟩ := flip (probeDepth O k) r (bit S i k) s
          (by have := pd k; omega) M a ((e M).mpr hm)
        exact ⟨L,al,((e L).mp el).1, (Nat.forall_lt_succ_right).mpr
          ⟨((e L).mp el).2, (leval _ _ _).mpr bl⟩⟩
    obtain ⟨M,a,⟨v,_,h,h'⟩,b⟩ := ex K
    exact ⟨M,a,b,v,h,h'⟩
  let U (i : I) (M : I → Structure A) : Set A :=
    {x | ∃ j, j < i ∧ x ∈ (M j).carrier}
  let D (S : SourceChain I B) (i : I) (M : I → Structure A) (p : Formula A) (j : I) :=
    j < i ∧ ElemAgree (qDepth p) (S.stage j) (S.stage i) ∧
      freeVars p ⊆ (M j).carrier ∧ Eval (M j) p
  let Γ (S : SourceChain I B) (i : I) (M : I → Structure A) : Set (Formula A) :=
    {p | (∃ j, D S i M p j) ∨ ∃ k, p = code S i k}
  let Good (S : SourceChain I B) (M : I → Structure A) (j : I) :=
    adm (M j) ∧ (∀ k, Eval (M j) (code S j k)) ∧
    (∃ x ∈ (M j).carrier, x ∉ U j M) ∧
    ∀ l, l < j → (M l).carrier ⊆ (M j).carrier ∧
      ∀ n, ElemAgree n (S.stage l) (S.stage j) → ElemAgree n (M l) (M j)
  have extend (S : SourceChain I B) (M : I → Structure A) (i : I)
      (ih : ∀ j < i, Good S M j) :
      adm (F.extend (U i M) (Γ S i M)) ∧ U i M ⊆ (F.extend (U i M) (Γ S i M)).carrier ∧
      (∃ x ∈ (F.extend (U i M) (Γ S i M)).carrier, x ∉ U i M) ∧
      Models (F.extend (U i M) (Γ S i M)) (Γ S i M) := by
    have mono {j l} (h : j ≤ l) (hl : l < i) : (M j).carrier ⊆ (M l).carrier := by
      rcases h.eq_or_lt with rfl|e
      · exact Set.Subset.rfl
      · exact ((ih l hl).2.2.2 j e).1
    have trans {j l n} (hj : ElemAgree n (S.stage j) (S.stage i))
        (hl : ElemAgree n (S.stage l) (S.stage i)) (e : j ≤ l) (h : l < i) :
        ElemAgree n (M j) (M l) := by
      rcases e.eq_or_lt with rfl|e
      · exact fun _ _ _ _ => Iff.rfl
      apply ((ih l h).2.2.2 j e).2
      intro p hp v hv
      exact (hj p hp v hv).trans (hl p hp v (fun x hx => S.stage_mono j l e.le (hv x hx))).symm
    let sat (N : Structure A) (v : A → A) (p : Formula A) :=
      InCarrier N (freeVars p) v ∧ Satisfies N p v
    have fs (K : ℕ) (s : Finset (Formula A)) (hs : ∀ p ∈ s, ∃ j, D S i M p j) :
        ∃ N, adm N ∧ (∀ k < K, Eval N (code S i k)) ∧ ∃ v, ∀ p ∈ s, sat N v p := by
      induction s using (measure (fun t : Finset (Formula A) => t.card)).wf.induction with
      | _ s recIH =>
        by_cases emp : s.Nonempty
        swap
        · let r : Formula A := .rel 0 []
          let p := lit r (Eval F.seed r)
          obtain ⟨N,a,b,v,_⟩ := realize S i F.seed F.seed_admissible p
            ((leval _ _ _).mpr Iff.rfl) (by simp [p,lf,r,freeVars]) (by simp [p,ld,r,qDepth]) K
          exact ⟨N,a,b,v,fun p hp => (emp ⟨p,hp⟩).elim⟩
        choose! j hj using hs
        obtain ⟨p,hp,mp⟩ := s.exists_max_image j emp
        obtain ⟨pi,pa,pc,pe⟩ := hj p hp
        by_cases emp' : (s.erase p).Nonempty
        swap
        · have g := ih (j p) pi
          have pre (k) (hk : k < qDepth p) : Eval (M (j p)) (code S i k) := by
            apply (leval _ _ _).mpr
            apply ((leval _ _ _).mp (g.2.1 k)).trans
            exact pa _ ((S.code_depth k).trans hk) id (by
              rw [show freeVars (S.code k) = ∅ from S.code_sentence k]
              simp [InCarrier])
          obtain ⟨N,a,b,v,h⟩ := realize S i _ g.1 p pe pc pre K
          refine ⟨N,a,b,v,fun r hr => ?_⟩
          obtain rfl : r = p := by
            by_contra ne; exact emp' ⟨r, Finset.mem_erase.mpr ⟨ne,hr⟩⟩
          exact h
        obtain ⟨q,hq,mq⟩ := (s.erase p).exists_max_image j emp'
        have qs := Finset.mem_of_mem_erase hq
        have qp := mp q qs
        obtain ⟨qi,qa,qc,qe⟩ := hj q qs
        let t := (s.erase p).erase q
        have merge (r : Formula A) (l : I) (dr : D S i M r l)
            (lift : ∀ N v, sat N v r → ∃ w, sat N w p ∧ sat N w q ∧
              ∀ z ∈ t, sat N v z → sat N w z) :
            ∃ N, adm N ∧ (∀ k < K, Eval N (code S i k)) ∧ ∃ v, ∀ p ∈ s, sat N v p := by
          have lt : (insert r t).card < s.card := by
            have h1 := Finset.card_erase_lt_of_mem hp
            have h2 := Finset.card_erase_lt_of_mem hq
            have h3 := Finset.card_insert_le r t
            unfold t at *
            omega
          have hrec : ∀ z ∈ insert r t, ∃ j, D S i M z j := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl|h
            · exact ⟨l,dr⟩
            · exact ⟨j z,hj z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
          obtain ⟨N,a,b,v,hv⟩ := recIH (insert r t) lt hrec
          obtain ⟨w,wp,wq,wt⟩ := lift N v (hv r (Finset.mem_insert_self _ _))
          refine ⟨N,a,b,w,fun z hz => ?_⟩
          by_cases h : z = p
          · exact h.symm ▸ wp
          by_cases h' : z = q
          · exact h'.symm ▸ wq
          have ht : z ∈ t := by simp [t,h,h',hz]
          exact wt z ht (hv z (Finset.mem_insert_of_mem ht))
        rcases le_or_gt (qDepth q) (qDepth p) with le|gt
        · have hq' := (trans qa (down pa le) qp pi q le_rfl id (fun _ hx => qc hx)).mp qe
          apply merge (.and p q) (j p)
          · exact ⟨pi,down pa (max_le le_rfl le), Set.union_subset pc (qc.trans (mono qp pi)),pe,hq'⟩
          · intro N v h
            exact ⟨v,⟨fun x hx => h.1 x (Or.inl hx), h.2.1⟩,
              ⟨fun x hx => h.1 x (Or.inr hx), h.2.2⟩,fun _ _ hz => hz⟩
        · let u : VarBlock A := ⟨freeVars p \ (M (j q)).carrier, (fin p).sdiff⟩
          let r := Formula.existsBlock u p
          have rc : freeVars r ⊆ (M (j q)).carrier := by
            intro x hx; exact by_contra fun hn => hx.2 ⟨hx.1,hn⟩
          have re : Eval (M (j p)) r := ⟨id,fun _ _ => rfl,fun x hx => pc hx.1,pe⟩
          have ag : ElemAgree (qDepth p+1) (M (j q)) (M (j p)) := by
            rcases qp.eq_or_lt with e|e
            · rw [e]; exact fun _ _ _ _ => Iff.rfl
            exact ((ih _ pi).2.2.2 _ e).2 _ (triangle (S.stage_mono _ _ e.le)
              (S.stage_mono _ _ pi.le) (down qa gt) pa)
          have er := (ag r le_rfl id (fun _ hx => rc hx)).mpr re
          apply merge (.and r q) (j q)
          · exact ⟨qi,down qa (max_le gt le_rfl), Set.union_subset rc qc,er,qe⟩
          · intro N v h
            obtain ⟨w,we,wc,ws⟩ := h.2.1
            have keep (z : Formula A) (hz : freeVars z ⊆ (M (j q)).carrier) (hv : sat N v z) :
                sat N w z := by
              have eq : Set.EqOn w v (freeVars z) := fun x hx => we x (fun he => he.2 (hz hx))
              exact ⟨fun x hx => by rw [eq hx]; exact hv.1 x hx, (loc N z _ _ eq).mpr hv.2⟩
            refine ⟨w,⟨?_,ws⟩,keep q qc ⟨fun x hx => h.1 x (Or.inr hx), h.2.2⟩,?_⟩
            · intro x hx
              by_cases hu : x ∈ u.val
              · exact wc x hu
              · rw [we x hu]; exact h.1 x (Or.inl ⟨hx,hu⟩)
            · intro z hz
              have hz' := Finset.mem_of_mem_erase hz
              exact keep z ((hj z (Finset.mem_of_mem_erase hz')).2.2.1.trans (mono (mq z hz') qi))
    apply F.extend_spec
    · exact F.small_iUnion_lt i (fun j => (M j).carrier) (fun j hj => (ih j hj).1.1)
    · rintro p (⟨j,hj,_,hc,_⟩|⟨k,rfl⟩)
      · exact fun x hx => ⟨j,hj,hc hx⟩
      · simp [cs]
    · rintro x ⟨j,hj,hx⟩ y ⟨l,hl,hy⟩ ne
      have h := max_lt hj hl
      refine Or.inl ⟨max j l,h,S.stage_elem0 _ _ h.le,?_,ne⟩
      exact Set.insert_subset (mono (le_max_left j l) h hx) (Set.singleton_subset_iff.mpr (mono (le_max_right j l) h hy))
    · intro s hs
      have index (p) (hp : p ∈ s) : ∃ k, (∃ j, D S i M p j) ∨ p = code S i k := by
        rcases hs hp with h|⟨k,h⟩
        · exact ⟨0,.inl h⟩
        · exact ⟨k,.inr h⟩
      choose! idx hi using index
      obtain ⟨N,a,b,v,h⟩ := fs (s.sup idx + 1) (s.filter fun p => ∃ j, D S i M p j)
        (fun _ hz => (Finset.mem_filter.mp hz).2)
      refine ⟨N,a,v,fun p hp => ?_⟩
      rcases hi p hp with hd|he
      · exact h p (Finset.mem_filter.mpr ⟨hp,hd⟩)
      · rw [he]
        refine ⟨by simp [cs, InCarrier], (loc N _ id v ?_).mp (b _ (Nat.lt_succ_of_le (Finset.le_sup hp)))⟩
        rw [cs]; exact Set.eqOn_empty _ _
  let wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
  let build (S : SourceChain I B) : I → Structure A := wf.fix fun i prev =>
    let M := fun j => if h : j < i then prev j h else F.seed
    F.extend (U i M) (Γ S i M)
  have step (S i) : build S i = F.extend (U i (build S)) (Γ S i (build S)) := by
    conv => lhs; unfold build; rw [WellFounded.fix_eq]
    change F.extend (U i (fun j => if _ : j < i then build S j else F.seed))
      (Γ S i (fun j => if _ : j < i then build S j else F.seed)) = _
    congr 1
    · ext x
      simp only [U,Set.mem_ofPred_eq]
      apply exists_congr
      intro j
      by_cases h : j < i <;> simp [h]
    · ext p
      simp only [Γ,Set.mem_ofPred_eq,D]
      apply or_congr_left
      apply exists_congr
      intro j
      by_cases h : j < i <;> simp [h]
  refine ⟨build,?_,?_⟩
  · intro S T i e
    induction i using wf.induction with
    | _ i ih =>
      intro h
      rw [step,step]
      have prev (j) (hj : j < i) := ih j hj (fun l hl => h l (hl.trans hj.le))
      congr 1
      · ext x
        simp only [U, Set.mem_ofPred_eq]
        apply exists_congr
        intro j
        by_cases hj : j < i <;> simp [hj,prev]
      · ext p
        simp only [Γ, Set.mem_ofPred_eq, D, code,bit,e,h i le_rfl]
        apply or_congr
        · apply exists_congr
          intro j
          by_cases hj : j < i
          · rw [prev j hj,h j hj.le]
          · simp [hj]
        · rfl
  intro S
  let M := build S
  have good (i) : Good S M i := by
    induction i using wf.induction with
    | _ i ih =>
      have spec : adm (M i) ∧ U i M ⊆ (M i).carrier ∧
          (∃ x ∈ (M i).carrier, x ∉ U i M) ∧ Models (M i) (Γ S i M) := by
        rw [show M i = _ from step S i]
        exact extend S M i ih
      obtain ⟨a,u,r,g⟩ := spec
      refine ⟨a,fun k => g _ (.inr ⟨k,rfl⟩),r,fun j hj => ⟨fun x hx => u ⟨j,hj,hx⟩,?_⟩⟩
      intro n ag p hp v hv
      let f : Renamer A := ⟨fun x => if x ∈ freeVars p then v x else x,
        (fin p).subset (by intro x hx; by_contra hn; exact hx (if_neg hn))⟩
      let q := Formula.subst f p
      have ev (N) : Eval N q ↔ Satisfies N p v := by
        exact loc N p (id ∘ f.map) v (by intro x hx; simp [f,hx])
      have hc : freeVars q ⊆ (M j).carrier := by
        rintro _ ⟨x,hx,rfl⟩
        simpa [f,hx] using hv x hx
      have hl := g (lit q (Eval (M j) q)) (.inl ⟨j,hj,by
        rw [ld]; exact down ag hp, by rw [lf]; exact hc, (leval _ _ _).mpr Iff.rfl⟩)
      exact (ev (M j)).symm.trans (((leval _ _ _).mp hl).symm.trans (ev (M i)))
  have mono {i j} (h : i ≤ j) : (M i).carrier ⊆ (M j).carrier := by
    rcases h.eq_or_lt with rfl|e
    · exact Set.Subset.rfl
    · exact ((good j).2.2.2 i e).1
  have agree {i j n} (h : i ≤ j) (ag : ElemAgree n (S.stage i) (S.stage j)) :
      ElemAgree n (M i) (M j) := by
    rcases h.eq_or_lt with rfl|e
    · exact fun _ _ _ _ => Iff.rfl
    · exact ((good j).2.2.2 i e).2 n ag
  choose fresh hf hn using fun i => (good i).2.2.1
  have limit (p : Formula A) (i : I) (ag : ElemAgree (qDepth p) (S.stage i) S.ambient)
      (v) (hv : InCarrier (M i) (freeVars p) v) :
      Satisfies (M i) p v ↔ Satisfies (colimit M) p v := by
    induction p generalizing i v with
    | equal x y => exact Iff.rfl
    | rel r xs =>
      rw [Satisfies,Satisfies]
      constructor
      · intro h
        refine ⟨i,?_,h⟩
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact hv y hy
      · rintro ⟨j,hj,h⟩
        have hj' : InCarrier (M j) (freeVars (.rel r xs)) v :=
          fun x hx => hj _ (List.mem_map_of_mem hx)
        have eq (l : I) (hl : l ≤ max i j) (hc : InCarrier (M l) (freeVars (.rel r xs)) v) :=
          agree hl (S.stage_elem0 _ _ hl) (.rel r xs) le_rfl v hc
        exact (eq i (le_max_left _ _) hv).mpr ((eq j (le_max_right _ _) hj').mp h)
    | not p ih => exact not_congr (ih i ag v hv)
    | and p q ih jh =>
      exact and_congr (ih i (down ag (le_max_left _ _)) v (fun x hx => hv x (Or.inl hx)))
        (jh i (down ag (le_max_right _ _)) v (fun x hx => hv x (Or.inr hx)))
    | subst f p ih => exact ih i ag _ (fun x hx => hv _ (Set.mem_image_of_mem _ hx))
    | existsBlock u p ih =>
      rw [Satisfies,Satisfies]
      constructor
      · rintro ⟨w,hw,hc,hs⟩
        refine ⟨w,hw,fun x hx => ⟨i,hc x hx⟩,
          (ih i (down ag (Nat.le_succ _)) w ?_).mp hs⟩
        intro x hx
        by_cases h : x ∈ u.val
        · exact hc x h
        · rw [hw x h]; exact hv x ⟨hx,h⟩
      · rintro ⟨w,hw,hc,hs⟩
        have hh (x) (hx : x ∈ u.val) : ∃ j, w x ∈ (M j).carrier := hc x hx
        choose! index hi using hh
        let s := insert i (u.property.toFinset.image index)
        have si : i ∈ s := Finset.mem_insert_self _ _
        obtain ⟨j,hj,aj⟩ := S.reflect (qDepth p) (s.max' ⟨i,si⟩)
        have ij := (s.le_max' i si).trans hj
        have wc : InCarrier (M j) u.val w := by
          intro x hx
          have hx' : index x ∈ s := Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem index (u.property.mem_toFinset.mpr hx))
          exact mono ((s.le_max' _ hx').trans hj) (hi x hx)
        have eq := agree ij (triangle (S.stage_mono i j ij) (S.stage_sub_ambient j) ag aj)
        apply (eq (.existsBlock u p) le_rfl v hv).mpr
        refine ⟨w,hw,wc,(ih j aj w ?_).mpr hs⟩
        intro x hx
        by_cases h : x ∈ u.val
        · exact wc x h
        · rw [hw x h]; exact mono ij (hv x ⟨hx,h⟩)
  refine ⟨fun i => (good i).1,fun i j h => ⟨mono h.le,?_⟩,
    fun _ _ h _ => agree h.le,?_,?_,?_⟩
  · intro e
    exact hn j ⟨i,h,by rw [e]; exact hf j⟩
  · intro sm
    apply F.not_small_of_inj _ sm fresh (fun i => ⟨i,hf i⟩)
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (hn j ⟨i,l,e ▸ hf i⟩).elim
    · exact l
    · exact (hn i ⟨j,l,e.symm ▸ hf j⟩).elim
  · intro p hp
    obtain ⟨i,_,ag⟩ := S.reflect (qDepth p) (Classical.arbitrary I)
    have h : freeVars p = ∅ := F.axioms_sentence _ hp
    exact (limit p i ag id (by simp [h,InCarrier])).mp ((good i).1.2 p hp)
  · intro k
    obtain ⟨i,_,ag⟩ := S.reflect (max (qDepth (codingSentence O k)) (qDepth (S.code k)))
      (Classical.arbitrary I)
    have hs : freeVars (codingSentence O k) = ∅ := sent k
    have ht : freeVars (S.code k) = ∅ := S.code_sentence k
    exact (limit _ i (down ag (le_max_left _ _)) id (by simp [hs,InCarrier])).symm.trans
      (((leval _ _ _).mp ((good i).2.1 k)).trans
        (ag _ (le_max_right _ _) id (by simp [ht,InCarrier])))
