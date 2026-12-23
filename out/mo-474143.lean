import OMAStatements.S_mo_474143
import Mathlib
-- ID: mo-474143
-- UTC: 2026-12-23T12:49:15Z
-- SHA: deef6956a4c05ff80ad343d199d54e8d89e1160f
-- Model: GPT-6

open Finset FreeGroup OMA.S_mo_474143
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_474143.main := by
  classical
  intro H _ _ _ size
  let G := Subgroup.closure (Set.range (mv (H := H)))
  have gm (s : Move H) : mv s ∈ G := Subgroup.subset_closure ⟨s,rfl⟩
  have oneletter (a b) : (ltr a b).toWord = [(a,b)] := by
    rw [ltr,toWord_mk]; rfl
  have lm (a b) (x : FreeGroup Alph) :
      (ltr a b * x).toWord = List.casesOn x.toWord [(a,b)] (fun c t =>
        if a = c.1 ∧ b = !c.2 then t else (a,b)::c::t) := by
    rw [toWord_mul,oneletter,List.singleton_append,reduce.cons,reduce_toWord]
  have inj : Function.Injective (mv (H := H)) := by
    rintro (⟨⟨a,b⟩,h⟩|⟨a,b⟩|h) (⟨⟨c,d⟩,g⟩|⟨c,d⟩|g) e <;>
      have u := congrArg (fun z : Grp H => z.1.toWord) e <;>
      have v := congrArg Prod.snd e <;>
      simp [mv,oneletter] at u v ⊢ <;> grind
  have sy : ∀ s : Move H, mv s ≠ 1 ∧ (mv s)⁻¹ ∈ Set.range (mv (H := H)) := by
    rintro (⟨⟨a,b⟩,h⟩|⟨a,b⟩|h)
    · refine ⟨fun e => ?_, .intro (.inl ((a,!b),h⁻¹)) ?_⟩
      · simpa [mv,oneletter] using congrArg (fun z : Grp H => z.1.toWord) e
      · rfl
    · refine ⟨fun e => ?_, .intro (.inr (.inl (a,!b))) ?_⟩
      · simpa [mv,oneletter] using congrArg (fun z : Grp H => z.1.toWord) e
      · exact Prod.ext rfl (inv_one.symm)
    · exact ⟨fun e => h.property (congrArg Prod.snd e),
        ⟨.inr (.inr ⟨h.val⁻¹,inv_ne_one.mpr h.property⟩),Prod.ext inv_one.symm rfl⟩⟩
  have gen : G = ⊤ := by
    apply top_unique
    rintro ⟨x,h⟩ topmem
    clear topmem
    have a : (x,(1:H)) ∈ G := by
      induction x using FreeGroup.induction_on with
      | C1 => exact G.one_mem
      | of a =>
        cases a with
        | inl a => exact gm (.inl ((a,true),1))
        | inr a => exact gm (.inr (.inl (a,true)))
      | inv_of a ih => simpa using G.inv_mem ih
      | mul x y ih jh => simpa using G.mul_mem ih jh
    by_cases e : h = 1
    · subst h; exact a
    · simpa [mv] using G.mul_mem a (gm (.inr (.inr ⟨h,e⟩)))
  let len (x : Grp H) := x.1.toWord.length
  have step {n : ℕ} (s : Move H) (p : Fin n → Move H) :
      endpt (Fin.cons s p : Fin (n+1) → Move H) = mv s * endpt p := by
    simp [endpt,List.ofFn_succ]
  have upper {n : ℕ} (p : Fin n → Move H) : wordLen (endpt p) ≤ n :=
    Nat.sInf_le (show n ∈ {k | ∃ q : Fin k → Move H, endpt q = endpt p} from ⟨p,rfl⟩)
  have change (a b) (x : FreeGroup Alph) :
      (ltr a b * x).toWord.length ≤ x.toWord.length + 1 := by
    rw [lm]; cases x.toWord with
    | nil => simp
    | cons c t => dsimp only; split <;> simp only [List.length_cons] <;> omega
  have maxlen {n : ℕ} (p : Fin n → Move H) : len (endpt p) ≤ n := by
    induction n with
    | zero => simp [len,endpt]
    | succ n ih =>
      rw [← Fin.cons_self_tail p,step]
      apply le_trans _ (Nat.succ_le_succ (ih (Fin.tail p)))
      generalize endpt (Fin.tail p) = x
      rcases p 0 with ⟨⟨a,b⟩,h⟩|⟨a,b⟩|h
      · exact change _ _ _
      · exact change _ _ _
      · simp [len,mv]
  have reach {n : ℕ} (p : Fin n → Move H) :
      ∃ q : Fin (wordLen (endpt p)) → Move H, endpt q = endpt p :=
    Nat.sInf_mem (show {k | ∃ q : Fin k → Move H, endpt q = endpt p}.Nonempty from ⟨n,p,rfl⟩)
  have lower {n : ℕ} (p : Fin n → Move H) : len (endpt p) ≤ wordLen (endpt p) := by
    obtain ⟨q,hq⟩ := reach p
    exact (congrArg len hq).symm.le.trans (maxlen q)
  let m := (Fintype.card H : ℝ)
  let d := (Fintype.card (Move H) : ℝ)
  have big : (2:ℝ)^80 ≤ m := by unfold m; exact_mod_cast size
  have vcard : Fintype.card {h : H // h ≠ 1} = Fintype.card H - 1 := by
    simpa using Fintype.card_subtype_compl (fun h : H => h = 1)
  have vreal : (Fintype.card {h : H // h ≠ 1} : ℝ) = m - 1 := by
    rw [vcard,Nat.cast_sub (by omega),Nat.cast_one]
  have dims : d = 4*m + (2048 + (m-1)) := by
    unfold d Move
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    push_cast
    rw [vreal]
    norm_num [m]
  have dp : 0 < d := by linarith
  -- At most one signed heavy letter can cancel the first letter.
  have drift (x : Grp H) :
      d*((len x:ℝ)+1/3) ≤ ∑ s : Move H, (len (mv s * x):ℝ) := by
    obtain ⟨z,hz⟩ : ∃ z : Fin 2 × Bool, ∀ c : Fin 2 × Bool,
        (len x:ℝ)+1-(if z=c then 2 else 0) ≤
          ((ltr (.inl c.1) c.2 * x.1).toWord.length:ℝ) := by
      unfold len
      simp_rw [lm]
      cases x.1.toWord with
      | nil =>
        refine ⟨(0,true),fun c => ?_⟩
        split <;> norm_num
      | cons a t =>
        rcases a with ⟨a|a,b⟩
        · refine ⟨(a,!b),fun ⟨i,j⟩ => ?_⟩
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one,Prod.mk.injEq,Sum.inl.injEq]
          split_ifs <;> try simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
          all_goals first | linarith only | grind
        · refine ⟨(0,true),fun c => ?_⟩
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one,Sum.inl_ne_inr,false_and,if_false]
          split <;> linarith
    have light (c : Fin 1024 × Bool) : (len x:ℝ)-1 ≤
        ((ltr (.inr c.1) c.2 * x.1).toWord.length:ℝ) := by
      unfold len
      rw [lm,sub_le_iff_le_add]
      cases x.1.toWord with
      | nil => simp
      | cons a t => dsimp only; split <;> simp only [List.length_cons,Nat.cast_add,Nat.cast_one] <;> linarith only
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
    calc
      _ = (∑ c : Fin 2 × Bool, ∑ _h : H, ((len x:ℝ)+1-(if z=c then 2 else 0))) +
          ((∑ _c : Fin 1024 × Bool, ((len x:ℝ)-1)) +
           ∑ _h : {h : H // h ≠ 1}, (len x:ℝ)) - (2*m-2048-d/3) := by
            simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
              sum_ite_eq,mem_univ,if_true,vreal,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
            change _ = (m * _ + _) - _
            push_cast
            rw [dims]
            ring
      _ ≤ _ := by
        apply le_trans (sub_le_self _ (by linarith : 0 ≤ 2*m-2048-d/3))
        refine add_le_add (sum_le_sum fun c _ => sum_le_sum fun h _ => ?_)
          (add_le_add (sum_le_sum fun c _ => ?_) (sum_le_sum fun h _ => ?_))
        · rcases c with ⟨i,j⟩; exact hz (i,j)
        · rcases c with ⟨i,j⟩; exact light (i,j)
        · simp [len,mv]
  have total (n : ℕ) :
      d^n * ((n:ℝ)/3) ≤ ∑ p : Fin n → Move H, (len (endpt p):ℝ) := by
    induction n with
    | zero => simp [len,endpt]
    | succ n ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Move H)),Fintype.sum_prod_type_right]
      calc
        _ ≤ ∑ p : Fin n → Move H, d*((len (endpt p):ℝ)+1/3) := by
          rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
            Nat.cast_pow,Nat.cast_succ,pow_succ]
          change _ ≤ d * (_ + d^n * _)
          linarith only [mul_le_mul_of_nonneg_left ih dp.le]
        _ ≤ _ := by
          apply sum_le_sum
          intro p _
          change _ ≤ ∑ s : Move H, (len (endpt (Fin.cons s p : Fin (n+1) → Move H)):ℝ)
          simp_rw [step]
          exact drift _
  have mean (n : ℕ) : (n:ℝ)/3 ≤ meanLen H n ∧ meanLen H n ≤ n := by
    unfold meanLen
    rw [le_div_iff₀ (pow_pos dp n),div_le_iff₀ (pow_pos dp n),mul_comm]
    constructor
    · exact (total n).trans (sum_le_sum fun p _ => by exact_mod_cast lower p)
    · apply le_trans (sum_le_sum (g := fun _ => (n:ℝ)) fun p _ => by exact_mod_cast upper p)
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm]
  refine ⟨inj,sy,gen,mean,?_⟩
  let a : Alph := .inl 0
  let V := {h : H // h ≠ 1}
  have family (n l : ℕ) (hl : l ≤ n) :
      ∃ f : (Fin n → V) → (Fin n → Move H), Function.Injective f ∧
        ∀ u, (endpt (f u)).1 = FreeGroup.of a ^ l := by
    induction n generalizing l with
    | zero =>
      have : l = 0 := by omega
      exact ⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _,by simp [endpt,this]⟩
    | succ n ih =>
      let s (h : V) : Move H := if l = 0 then .inr (.inr h) else .inl ((0,true),h.val)
      obtain ⟨f,fi,fe⟩ := ih (l-1) (by omega)
      refine ⟨fun u => Fin.cons (s (u 0)) (f (Fin.tail u)),?_,?_⟩
      · intro u v e
        obtain ⟨e1,e2⟩ := Fin.cons_inj.mp e
        have e0 : u 0 = v 0 := by
          unfold s at e1
          split at e1
          · simpa using e1
          · apply Subtype.ext; simpa using e1
        exact (Fin.cons_self_tail u).symm.trans ((congrArg₂
          (fun (b : V) (w : Fin n → V) => (Fin.cons b w : Fin (n+1) → V)) e0 (fi e2)).trans (Fin.cons_self_tail v))
      · intro u
        rw [step,Prod.fst_mul,fe]
        cases l with
        | zero => simp [s,mv]
        | succ l => rw [pow_succ']; rfl
  have realize (l : ℕ) : ∃ p : Fin l → Move H, endpt p = (FreeGroup.of a ^ l,1) := by
    induction l with
    | zero => exact ⟨Fin.elim0,by simp [endpt]; rfl⟩
    | succ l ih =>
      obtain ⟨p,hp⟩ := ih
      refine ⟨Fin.cons (.inl ((0,true),1)) p,?_⟩
      rw [step,hp,pow_succ']
      exact Prod.ext rfl (one_mul _)
  have exactlen {n l : ℕ} (p : Fin n → Move H) (hl : 0 < l)
      (hp : (endpt p).1 = FreeGroup.of a ^ l) : wordLen (endpt p) = l := by
    apply le_antisymm
    · cases l with
      | zero => omega
      | succ l =>
        obtain ⟨q,hq⟩ := realize l
        let r : Fin (l+1) → Move H := Fin.cons (.inl ((0,true),(endpt p).2)) q
        have er : endpt r = endpt p := by
          unfold r
          rw [step,hq]
          apply Prod.ext
          · rw [hp,pow_succ']; rfl
          · exact mul_one _
        exact (congrArg wordLen er).symm.le.trans (upper r)
    · apply le_trans _ (lower p)
      simp [len,hp,toWord_of_pow]
  have spmem {n l : ℕ} (p : Fin n → Move H) (h : wordLen (endpt p) = l) :
      endpt p ∈ sphere H l := by
    subst l
    obtain ⟨q,hq⟩ := reach p
    exact mem_filter.mpr ⟨mem_image.mpr ⟨q,mem_univ _,hq⟩,rfl⟩
  let lightPath {l : ℕ} (u : Fin l → Fin 1024) : Fin l → Move H :=
    fun i => .inr (.inl (u i,true))
  have readLight {l : ℕ} (u : Fin l → Fin 1024) :
      (endpt (lightPath u)).1.toWord = List.ofFn (fun i => (Sum.inr (u i),true)) := by
    induction l with
    | zero => simp [endpt]
    | succ l ih =>
      have eq : lightPath u = Fin.cons (.inr (.inl (u 0,true))) (lightPath (Fin.tail u)) :=
        (Fin.cons_self_tail (lightPath u)).symm
      rw [eq,step,Prod.fst_mul]
      change (ltr (.inr (u 0)) true * _).toWord = _
      rw [lm,ih,List.ofFn_succ]
      cases l with
      | zero => simp
      | succ l => simp [List.ofFn_succ,Fin.tail]
  intro n l hl hln hn
  have walks : (m/2)^n ≤ ((walksOn H n l).card:ℝ) := by
    obtain ⟨f,fi,fe⟩ := family n l hln
    have le := card_le_card_of_injOn (s := univ) (t := walksOn H n l) f
      (fun u _ => mem_filter.mpr ⟨mem_univ _,exactlen _ hl (fe u)⟩) fi.injOn
    rw [card_univ,Fintype.card_fun,Fintype.card_fin] at le
    refine le_trans (pow_le_pow_left₀ (by unfold m; positivity) (show m/2 ≤ (Fintype.card V:ℝ) by
      unfold V; rw [vreal]; linarith) n) ?_
    exact_mod_cast le
  have spheres : (1024:ℝ)^l ≤ ((sphere H l).card:ℝ) := by
    have le := card_le_card_of_injOn (s := univ) (t := sphere H l)
      (fun u : Fin l → Fin 1024 => endpt (lightPath u)) (by
        intro u _
        apply spmem
        exact le_antisymm (upper _) (le_trans (by simp [len,readLight]) (lower _))) (by
          intro u _ v _ e
          have eq := congrArg (fun z : Grp H => z.1.toWord) e
          simp only [readLight,List.ofFn_inj] at eq
          funext i
          simpa using congrFun eq i)
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin] at le
    exact_mod_cast le
  have wp : 0 < ((walksOn H n l).card:ℝ) := lt_of_lt_of_le (pow_pos (by linarith) _) walks
  have sp : 0 < ((sphere H l).card:ℝ) := lt_of_lt_of_le (by positivity) spheres
  refine ⟨by exact_mod_cast wp,card_pos.mp (by exact_mod_cast sp),?_⟩
  -- Each light letter costs 64. Cancellation can only lower this cost.
  let c (a : Alph) : ℝ := Sum.elim (fun _ => 1) (fun _ => 64) a
  let C (w : List (Alph × Bool)) := (w.map (fun b => c b.1)).prod
  have cc (a) : 1 ≤ c a := by cases a <;> norm_num [c]
  have Cc (a : Alph × Bool) (t) : C (a::t) = c a.1 * C t := by simp [C]
  have cp (t) : 0 < C t := by
    induction t with
    | nil => simp [C]
    | cons a t ih => rw [Cc]; exact mul_pos (lt_of_lt_of_le zero_lt_one (cc _)) ih
  have redcost (a b) (x : FreeGroup Alph) :
      C (ltr a b * x).toWord ≤ c a * C x.toWord := by
    rw [lm]
    cases x.toWord with
    | nil => exact (Cc (a,b) []).le
    | cons z t =>
      dsimp only
      split
      · exact le_trans (by rw [Cc]; exact le_mul_of_one_le_left (cp _).le (cc _) : C t ≤ C (z::t))
          (le_mul_of_one_le_left (cp _).le (cc _))
      · exact (Cc (a,b) _).le
  let price (s : Move H) : ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 64) (fun _ => 1)) s
  have pr (s) : 0 ≤ price s := by rcases s with s|s|s <;> norm_num [price]
  have walkcost {r : ℕ} (p : Fin r → Move H) :
      C (endpt p).1.toWord ≤ ∏ i, price (p i) := by
    induction r with
    | zero => simp [endpt,C]
    | succ r ih =>
      rw [Fin.prod_univ_succ,← Fin.cons_self_tail p,step,Prod.fst_mul]
      simp only [Fin.cons_zero,Fin.cons_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih (Fin.tail p)) (pr (p 0)))
      rcases p 0 with ⟨⟨a,b⟩,h⟩|⟨a,b⟩|h
      · exact redcost (.inl a) b _
      · exact redcost (.inr a) b _
      · simp [mv,price]
  let T := (Alph × Bool) ⊕ Unit
  let wt : T → ℝ := Sum.elim (fun z => Sum.elim (fun _ => 64) (fun _ => 1) z.1) (fun _ => 64)
  let sym : T → FreeGroup Alph := Sum.elim (fun z => ltr z.1 z.2) (fun _ => 1)
  let read {r : ℕ} (q : Fin r → T) := (List.ofFn fun i => sym (q i)).prod
  let W {r : ℕ} (q : Fin r → T) := ∏ i, wt (q i)
  -- Pad a reduced word with identity symbols. The code weight times
  -- the reduced word cost is then exactly 64^r.
  have encode (r : ℕ) (t : List (Alph × Bool)) (h : t.length ≤ r) :
      ∃ q : Fin r → T, read q = FreeGroup.mk t ∧ W q * C t = 64^r := by
    induction r generalizing t with
    | zero =>
      have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst t
      refine ⟨Fin.elim0,?_,?_⟩
      · simp [read]; rfl
      · simp [W,C]
    | succ r ih =>
      cases t with
      | nil =>
        obtain ⟨q,hq,hw⟩ := ih [] (by simp)
        refine ⟨Fin.cons (.inr ()) q,?_,?_⟩
        · simpa [read,List.ofFn_succ,sym] using hq
        · rw [pow_succ',← hw,← mul_assoc]
          simp [W,Fin.prod_univ_succ,wt]
      | cons z t =>
        obtain ⟨q,hq,hw⟩ := ih t (by simpa using h)
        refine ⟨Fin.cons (.inl z) q,?_,?_⟩
        · unfold read at hq ⊢
          rw [List.ofFn_succ,List.prod_cons]
          simp only [Fin.cons_zero,Fin.cons_succ,hq]
          exact FreeGroup.mul_mk
        · have e : wt (.inl z) * c z.1 = 64 := by
            rcases z with ⟨a|a,b⟩ <;> norm_num [wt,c]
          rw [pow_succ',← hw,Cc]
          unfold W
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero,Fin.cons_succ]
          rw [mul_mul_mul_comm,e]
  have wtpos (z : T) : 0 ≤ wt z := by
    rcases z with ⟨a|a,b⟩|u <;> norm_num [wt]
  have wtSum : ∑ z : T, wt z ≤ 4096 := by
    unfold T wt
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type_right]
    simp only [Sum.elim_inl,Sum.elim_inr]
    simp_rw [Fintype.sum_sum_type (α₁ := Fin 2) (α₂ := Fin 1024)]
    norm_num
  have priceSum : ∑ s : Move H, price s ^ 8 ≤ 16*m := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [price,Sum.elim_inl,Sum.elim_inr,one_pow,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,vreal,Nat.cast_mul]
    unfold m at big ⊢
    push_cast
    linarith only [big]
  -- Codes with weight at least 8^l occupy at most 512^l slots.
  let Q := univ.filter (fun q : Fin l → T => 8^l ≤ W q)
  have qc : (Q.card:ℝ) ≤ 512^l := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 8^l by positivity)
    calc
      _ = ∑ _q ∈ Q, (8:ℝ)^l := by simp
      _ ≤ ∑ q ∈ Q, W q := sum_le_sum fun q hq => (mem_filter.mp hq).2
      _ ≤ ∑ q : Fin l → T, W q :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => prod_nonneg fun i _ => wtpos _
      _ = (∑ z : T, wt z)^l := by
        unfold W
        rw [← Fintype.prod_sum (fun _ : Fin l => wt)]
        simp
      _ ≤ 4096^l := pow_le_pow_left₀ (sum_nonneg fun z _ => wtpos _) wtSum _
      _ = _ := by rw [← mul_pow]; norm_num
  let A := sphere H l ∩ (Q ×ˢ (univ : Finset H)).image (fun z => (read z.1,z.2))
  have sub : A ⊆ sphere H l := inter_subset_left
  have uni : (A.card:ℝ) / (sphere H l).card ≤ m * (1/2:ℝ)^l := by
    rw [div_le_iff₀ sp]
    have ac : A.card ≤ Q.card * Fintype.card H := by
      unfold A
      exact (card_le_card inter_subset_right).trans (card_image_le.trans (by rw [card_product,card_univ]))
    calc
      _ ≤ (Q.card:ℝ)*m := by unfold m; exact_mod_cast ac
      _ ≤ 512^l*m := mul_le_mul_of_nonneg_right qc (by unfold m; positivity)
      _ = m * (1/2:ℝ)^l * 1024^l := by rw [mul_assoc,← mul_pow]; norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left spheres (by unfold m; positivity)
  have inside (p : Fin n → Move H) (hp : p ∈ walksOn H n l)
      (cheap : ∏ i, price (p i) ≤ 8^l) : endpt p ∈ A := by
    have ep := (mem_filter.mp hp).2
    have le : (endpt p).1.toWord.length ≤ l := (lower p).trans ep.le
    obtain ⟨q,hq,hw⟩ := encode l _ le
    rw [mk_toWord] at hq
    have qmem : q ∈ Q := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      apply le_of_mul_le_mul_right _ (cp (endpt p).1.toWord)
      rw [hw]
      calc
        _ ≤ (8:ℝ)^l*8^l := mul_le_mul_of_nonneg_left ((walkcost p).trans cheap) (by positivity)
        _ = _ := by rw [← mul_pow]; norm_num
    exact mem_inter.mpr ⟨spmem p ep,mem_image.mpr
      ⟨(q,(endpt p).2),mem_product.mpr ⟨qmem,mem_univ _⟩,Prod.ext hq rfl⟩⟩
  -- Outside A the eighth power of the walk price exceeds 64^n.
  let B := (walksOn H n l).filter (fun p => endpt p ∉ A)
  let val (p : Fin n → Move H) := ∏ i, price (p i)^8
  have tail : (B.card:ℝ) ≤ (m/4)^n := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 64^n by positivity)
    calc
      _ = ∑ _p ∈ B, (64:ℝ)^n := by simp
      _ ≤ ∑ p ∈ B, val p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h,h'⟩ := mem_filter.mp hp
        have e := lt_of_not_ge (fun t => h' (inside p h t))
        unfold val
        rw [prod_pow]
        calc
          _ ≤ (64:ℝ)^(4*l) := pow_le_pow_right₀ (by norm_num) hn
          _ = ((8:ℝ)^l)^8 := by rw [pow_mul,← pow_mul (8:ℝ),mul_comm l,pow_mul (8:ℝ)]; norm_num
          _ ≤ _ := pow_le_pow_left₀ (by positivity) e.le _
      _ ≤ ∑ p : Fin n → Move H, val p :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => prod_nonneg fun i _ => by positivity
      _ = (∑ s : Move H, price s ^ 8)^n := by
        unfold val
        rw [← Fintype.prod_sum (fun _ : Fin n => fun s : Move H => price s ^ 8)]
        simp
      _ ≤ (16*m)^n := pow_le_pow_left₀ (sum_nonneg fun s _ => by positivity) priceSum _
      _ = _ := by rw [← mul_pow]; congr 1; ring
  refine ⟨A,sub,?_,uni⟩
  have tail' : (B.card:ℝ) ≤ (1/2:ℝ)^n * (walksOn H n l).card := by
    refine tail.trans (le_trans ?_ (mul_le_mul_of_nonneg_left walks (by positivity : 0 ≤ (1/2:ℝ)^n)))
    rw [← mul_pow]
    exact le_of_eq (by congr 1; ring)
  have splitCount : (((walksOn H n l).filter fun p => endpt p ∈ A).card:ℝ) + B.card =
      (walksOn H n l).card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := walksOn H n l) (fun p => endpt p ∈ A))
  unfold condProb
  rw [le_div_iff₀ wp]
  linarith only [splitCount,tail']

