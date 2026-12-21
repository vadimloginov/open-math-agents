import OMAStatements.S_mo_384681
import Mathlib
-- mo-384681 2026-12-21T05:16:23.854Z 2427c2fc02fa6569d7c5f4d713f66166003eb1f7
-- Model: unknown
open OMA.S_mo_384681 Finset
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_384681.main := by
  classical
  intro n r hr
  have rep (B : Family n) : Valid r B ↔ ∃! M : Matroid (Fin n),
      M.E = Set.univ ∧ M.eRank = r ∧
      ∀ b : Finset (Fin n), M.IsBase (b : Set (Fin n)) ↔ b ∈ B := by
    constructor
    · rintro ⟨⟨b,hb⟩,hc,he⟩
      let P := fun s : Set (Fin n) => s.toFinset ∈ B
      have ex : Matroid.ExchangeProperty P := by
        intro s t hs ht a ha
        obtain ⟨y,hy,h⟩ := he _ hs _ ht a (by simpa using ha)
        refine ⟨y,by simpa using hy,?_⟩
        have aux (u : Set (Fin n)) (e : u = ↑(insert y (s.toFinset.erase a))) : P u := by
          subst u; simpa [P,sdiff_singleton_eq_erase] using h
        apply aux; ext; simp
      let M := Matroid.ofIsBaseOfFinite (Set.finite_univ (α := Fin n)) P
        ⟨↑b, by simpa [P]⟩ ex (by simp)
      have spec (c : Finset (Fin n)) : M.IsBase ↑c ↔ c ∈ B := by change P _ ↔ _; simp [P]
      refine ⟨M,⟨rfl,?_,spec⟩,?_⟩
      · rw [← ((spec b).2 hb).encard_eq_eRank]
        simp [hc b hb]
      · rintro N ⟨h,_,hs⟩
        apply Matroid.ext_isBase h
        intro s _
        simpa using (hs s.toFinset).trans (spec s.toFinset).symm
    · rintro ⟨M,⟨_,h,hs⟩,_⟩
      obtain ⟨s,hs'⟩ := M.exists_isBase
      refine ⟨⟨s.toFinset,(hs _).mp (by simpa)⟩,?_,?_⟩
      · intro b hb
        have e := ((hs b).mpr hb).encard_eq_eRank.trans h
        simpa using e
      · intro b hb c hc x hx
        obtain ⟨y,hy,e⟩ := ((hs b).mpr hb).exchange ((hs c).mpr hc) (e := x) (by simpa using hx)
        exact ⟨y,by simpa using hy,(hs _).mp (by simpa [coe_erase] using e)⟩
  have pos : 0 < (powersetCard r (univ : Finset (Fin n))).card := by
    simpa using Nat.choose_pos hr
  obtain ⟨b,hb'⟩ := card_pos.mp pos
  have hb := (mem_powersetCard.mp hb').2
  have ne : Nonempty (State n r) := by
    refine ⟨⟨{b}, ?_⟩⟩
    simp [Valid,hb]
  have vol : Fintype.card (Word n r) = volume n r := by
    match r with
    | 0 => change Fintype.card Unit = 1; simp
    | 1 => change Fintype.card (Fin n → Bool) = 2^n; simp
    | k+2 =>
      change Fintype.card (Slot n k → Option (Fin n)) = _
      simp [Slot,volume,Fintype.card_fun]
  have read : ∀ B : State n r, readWord n r (encode B.val r) = B.val := by
    match r with
    | 0 =>
      rintro ⟨B,⟨b,hb⟩,hc,_⟩
      have e (s) (h : s ∈ B) := card_eq_zero.mp (hc s h)
      have h := e b hb
      subst b
      ext s
      simp only [readWord,mem_singleton]
      exact ⟨by rintro rfl; exact hb,e s⟩
    | 1 =>
      rintro ⟨B,_,hc,_⟩
      ext s
      simp only [readWord,encode,mem_image,mem_filter,mem_univ,true_and,decide_eq_true_eq]
      constructor
      · rintro ⟨i,h,rfl⟩; exact h
      · intro h
        obtain ⟨i,rfl⟩ := card_eq_one.mp (hc s h)
        exact ⟨i,h,rfl⟩
    | k+2 =>
      rintro ⟨B,_,hc,ex⟩
      have slot (A : Finset (Fin n)) (x) (hx : ∀ a ∈ A, a < x) (s : Slot n k)
          (hs : s.val = insert x A) : writeSlot B s = label B A x := by
        have h : s.val.Nonempty := hs.symm ▸ insert_nonempty _ _
        have e : s.val.max' h = x := by
          apply le_antisymm
          · have m := s.val.max'_mem h
            have m := mem_insert.mp (show s.val.max' h ∈ insert x A from (congrArg (fun u => s.val.max' h ∈ u) hs).mp m)
            exact m.elim le_of_eq (fun t => (hx _ t).le)
          · exact le_max' _ _ (by simp [hs])
        simp only [writeSlot,dif_pos h,e]
        rw [hs,erase_insert (show x ∉ A from fun m => (hx x m).false)]
      have test (A : Finset (Fin n)) (x y : Fin n) (ha : A.card = k)
          (hx : ∀ a ∈ A, a < x) (xy : x < y) :
          insert y (insert x A) ∈ B ↔ label B A x ≠ none ∧ label B A y ≠ none ∧
          label B A x ≠ label B A y := by
        have nx : x ∉ A := fun m => (hx x m).false
        have ny : y ∉ A := fun m => (xy.trans (hx y m)).false
        have mem (i j) : j ∈ row B A i ↔ insert j (insert i A) ∈ B := by simp [row]
        constructor
        · intro h
          have a : (row B A x).Nonempty := ⟨y,(mem x y).mpr h⟩
          have d : (row B A y).Nonempty := ⟨x,(mem y x).mpr (by rwa [insert_comm])⟩
          simp only [label,if_pos a,if_pos d,ne_eq,Option.some.injEq,reduceCtorEq,not_false_eq_true,true_and]
          intro e
          have m := min'_mem (univ.filter fun i => row B A i = row B A x)
            ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
          rw [e] at m
          have eq := (mem_filter.mp m).2.symm.trans (mem_filter.mp (min'_mem (univ.filter fun i => row B A i = row B A y) ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).2
          have q := (mem y y).mp (eq ▸ (mem x y).mpr h)
          have v := hc _ q
          simp [ny,ha] at v
        · rintro ⟨a,d,l⟩
          have rx : (row B A x).Nonempty := by by_contra h; simp [label,h] at a
          have ry : (row B A y).Nonempty := by by_contra h; simp [label,h] at d
          by_contra bad
          have sub (i j : Fin n) (hi : i ∉ A) (hj : j ∉ A) (ij : i ≠ j)
              (rj : (row B A j).Nonempty) (no : insert i (insert j A) ∉ B) :
              row B A i ⊆ row B A j := by
            intro z hz
            obtain ⟨w,hw⟩ := rj
            have wi : w ≠ i := by rintro rfl; exact no ((mem _ _).mp hw)
            have wj : w ≠ j := by
              rintro rfl
              have v := hc _ ((mem _ _).mp hw)
              simp [hj,ha] at v
            by_cases wz : w = z
            · exact wz ▸ hw
            have wa : w ∉ A := by
              intro m
              have v := hc _ ((mem _ _).mp hw)
              rw [insert_eq_of_mem (mem_insert_of_mem m),card_insert_of_notMem hj,ha] at v
              omega
            obtain ⟨u,hu,hu'⟩ := ex _ ((mem _ _).mp hw) _ ((mem _ _).mp hz) w
              (by simp [wz,wi,wa])
            rw [erase_insert (by simp [wj,wa])] at hu'
            rcases mem_insert.mp (mem_sdiff.mp hu).1 with rfl|hu2
            · exact (mem _ _).mpr hu'
            rcases mem_insert.mp hu2 with rfl|hu3
            · exact (no hu').elim
            exact ((mem_sdiff.mp hu).2 (by simp [hu3])).elim
          have eq := Subset.antisymm (sub x y nx ny xy.ne ry (by rwa [insert_comm]))
            (sub y x ny nx xy.ne' rx bad)
          apply l
          simp [label,eq]
      apply Finset.ext
      intro b
      simp only [readWord,encode]
      refine Iff.trans (@Finset.mem_filter _ _ _ _ _) ?_
      rw [mem_powersetCard,and_iff_right (subset_univ b)]
      constructor
      · rintro ⟨_,A,x,y,s,t,ha,hx,xy,rfl,hs,ht,h⟩
        rw [slot A x hx s hs,slot A y (fun a m => (hx a m).trans xy) t ht] at h
        exact (test A x y ha hx xy).mpr h
      · intro h
        have cb := hc b h
        have bn := card_pos.mp (by omega : 0 < b.card)
        let y := b.max' bn
        have ym : y ∈ b := max'_mem _ _
        let S := b.erase y
        have cs : S.card = k+1 := by unfold S; rw [card_erase_of_mem ym]; omega
        have sn := card_pos.mp (by omega : 0 < S.card)
        let x := S.max' sn
        have xm : x ∈ S := max'_mem _ _
        let A := S.erase x
        have ca : A.card = k := by unfold A; rw [card_erase_of_mem xm]; omega
        have hx : ∀ a ∈ A, a < x := fun a m =>
          lt_of_le_of_ne (le_max' _ _ (mem_erase.mp m).2) (mem_erase.mp m).1
        have xy : x < y := lt_of_le_of_ne (le_max' _ _ (mem_erase.mp xm).2) (mem_erase.mp xm).1
        have eq : b = insert y (insert x A) := by simp [A,insert_erase xm,S,insert_erase ym]
        let s : Slot n k := ⟨S,mem_powersetCard.mpr ⟨subset_univ _,cs⟩⟩
        let t : Slot n k := ⟨insert y A,mem_powersetCard.mpr ⟨subset_univ _,by
          rw [card_insert_of_notMem (fun m => (xy.trans (hx y m)).false),ca]⟩⟩
        have hs : s.val = insert x A := (insert_erase xm).symm
        refine ⟨cb,A,x,y,s,t,ca,hx,xy,eq,hs,rfl,?_⟩
        rw [slot A x hx s hs,slot A y (fun a m => (hx a m).trans xy) t rfl]
        exact (test A x y ca hx xy).mp (eq ▸ h)
  have unique (B : State n r) : ∃! w : Word n r, decode n r w = some B := by
    refine ⟨encode B.val r,by simp [decode,read B,B.property],?_⟩
    intro w h
    simp only [decode] at h
    split at h
    · rename_i e
      have eq := congrArg Subtype.val (Option.some.inj h)
      rw [← eq]; exact e.2.symm
    · contradiction
  refine ⟨rep,ne,vol,read,unique,?_⟩
  suffices general : ∀ (X Y : Type) [Fintype X] [Fintype Y] (D : Y → Option X),
      (∀ a, ∃! y, D y = some a) → Mixing D from general _ _ _ unique
  intro X Y _ _ D hu x
  letI : Nonempty X := ⟨x⟩
  unfold ExistsUnique at hu
  choose f hf huniq using hu
  have inj : Function.Injective f := fun a b e => Option.some.inj
    ((hf a).symm.trans ((congrArg D e).trans (hf b)))
  letI : Nonempty Y := ⟨f x⟩
  let N := (Fintype.card X : ℝ)
  let M := (Fintype.card Y : ℝ)
  let q := 1 - N / M
  have np : 0 < N := by unfold N; positivity
  have mp : 0 < M := by unfold M; positivity
  have nm : N ≤ M := by unfold N M; exact_mod_cast Fintype.card_le_of_injective f inj
  have qp : 0 ≤ q := sub_nonneg.mpr ((div_le_one mp).mpr nm)
  have sumD (g : Option X → ℝ) :
      ∑ y, g (D y) = (M-N) * g none + ∑ a, g (some a) := by
    have e : ∑ y, (g (D y) - g none) = ∑ a, (g (some a) - g none) := by
      rw [← sum_subset (subset_univ (univ.image f)) (f := fun y => g (D y) - g none)]
      · rw [sum_image inj.injOn]; simp [hf]
      · intro y _ hy
        cases h : D y with
        | none => simp
        | some a => exact (hy (mem_image.mpr ⟨a,mem_univ _,(huniq a y h).symm⟩)).elim
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at e
    unfold M N; linarith
  have prob {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
      finiteProb P = (∑ a, if P a then (1:ℝ) else 0) / Fintype.card α := by
    simp [finiteProb,← sum_filter]
    congr 4 <;> apply Subsingleton.elim
  refine ⟨?_,qp,sub_lt_self _ (div_pos np mp),?_⟩
  · rw [prob]
    have e := sumD (fun z => if z = none then 1 else 0)
    simp only [↓reduceIte,reduceCtorEq,sum_const_zero,mul_one,add_zero] at e
    rw [e]
    change (M-N)/M = 1-N/M
    field_simp
  have count (s : Finset X) : (∑ a : X, if a ∈ s then (1:ℝ) else 0) = s.card := by
    simp [← sum_filter]
  have formula (t : ℕ) (s : Finset X) : sampleProb D x t s =
      (1-q^t) * (s.card / N) + q^t * (if x ∈ s then 1 else 0) := by
    induction t with
    | zero => simp [sampleProb,prob,sampleTape]
    | succ t ih =>
      have recu : sampleProb D x (t+1) s = s.card / M + q * sampleProb D x t s := by
        unfold sampleProb
        rw [prob,prob]
        let G := fun v : Fin t → Y => if sampleTape D x t v ∈ s then (1:ℝ) else 0
        let H := fun v : Fin (t+1) → Y => if sampleTape D x (t+1) v ∈ s then (1:ℝ) else 0
        have step (v : Fin t → Y) : ∑ y : Y, H (Fin.cons y v) =
            (M-N)*G v + s.card := by
          have e := sumD (fun z => if z.getD (sampleTape D x t v) ∈ s then 1 else 0)
          simpa [H,G,sampleTape,count] using e
        have eq : ∑ v, H v = (M-N)*(∑ v, G v) + (Fintype.card (Fin t → Y) : ℝ)*s.card := by
          rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Y)).sum_comp H,Fintype.sum_prod_type,sum_comm]
          change (∑ v, ∑ y, H (Fin.cons y v)) = _
          simp_rw [step]
          rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
        change (∑ v, H v) / _ = _ + q * ((∑ v, G v) / _)
        rw [eq,Fintype.card_congr (Fin.consEquiv (fun _ : Fin (t+1) => Y)).symm,
          Fintype.card_prod,Nat.cast_mul]
        have tp : (0:ℝ) < Fintype.card (Fin t → Y) := by positivity
        unfold q M
        field_simp
        <;> ring
      rw [recu,ih,pow_succ]
      unfold q
      field_simp
      <;> ring
  intro t
  refine ⟨formula t,?_,?_⟩
  · refine ⟨{x},?_⟩
    dsimp only
    rw [formula]
    simp only [card_singleton,Nat.cast_one,mem_singleton,↓reduceIte]
    change |(1-q^t)*(1/N)+q^t*1-1/N| = q^t*(1-1/N)
    rw [show (1-q^t)*(1/N)+q^t*1-1/N = q^t*(1-1/N) by ring,abs_of_nonneg]
    exact mul_nonneg (pow_nonneg qp _) (sub_nonneg.mpr ((div_le_one np).mpr
      (by unfold N; exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos))))
  · rintro _ ⟨s,rfl⟩
    dsimp only
    rw [formula]
    change |(1-q^t)*(s.card/N)+q^t*(if x ∈ s then 1 else 0)-s.card/N| ≤ q^t*(1-1/N)
    have qt := pow_nonneg qp t
    have one : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos)
    have upper : (s.card : ℝ) ≤ N := by unfold N; exact_mod_cast card_le_univ s
    have low : (0:ℝ) ≤ s.card := by positivity
    split
    · rename_i h
      have l : (1:ℝ) ≤ s.card := by exact_mod_cast (show 1 ≤ s.card from card_pos.mpr ⟨x,h⟩)
      rw [abs_le]
      constructor <;> field_simp <;> nlinarith
    · rename_i h
      have u : (s.card : ℝ) + 1 ≤ N := by
        have e := card_le_univ (insert x s)
        rw [card_insert_of_notMem h] at e
        unfold N; exact_mod_cast e
      rw [abs_le]
      constructor <;> field_simp <;> nlinarith

