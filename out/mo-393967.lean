import OMAStatements.S_mo_393967
import Mathlib
-- ID: mo-393967
-- UTC: 2026-12-25T14:47:41Z
-- SHA: 5e7238d8334f0c57d1f939c92af501082de1511f
-- Model: GPT-6
open ZFSet Ordinal OMA.S_mo_393967

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_393967.main := by
  classical
  constructor
  · intro l lim hl
    let E := fun i (p : Fml) => Fml.neg (.all i (.neg p))
    let I := fun (p q : Fml) => Fml.neg (.and p (.neg q))
    have se (M : (type_of% (V_ l))) v i p : Sat M v (E i p) ↔ ∃ z ∈ M, Sat M (Function.update v i z) p := by
      simp [E, Sat]
    have si (M : (type_of% (V_ l))) v p q : Sat M v (I p q) ↔ (Sat M v p → Sat M v q) := by
      simp [I, Sat]
    have sa (M : (type_of% (V_ l))) v i p : Sat M v (.all i p) ↔ ∀ z ∈ M, Sat M (Function.update v i z) p := by rw [Sat]
    have sc (M : (type_of% (V_ l))) v p q : Sat M v (.and p q) ↔ Sat M v p ∧ Sat M v q := by rw [Sat]
    have sm (M : (type_of% (V_ l))) v i j : Sat M v (.mem i j) ↔ v i ∈ v j := by rw [Sat]
    let sub := fun i j => Fml.all 9 (I (.mem 9 i) (.mem 9 j))
    let stage := fun i => E 4 (.and (.mem i 4)
      (.all 5 (I (.mem 5 4) (.all 6 (I (.mem 6 5)
        (E 7 (.and (.mem 7 4) (.and (.mem 7 5) (.and (sub 6 7)
          (.all 8 (I (sub 8 7) (.mem 8 5))))))))))))
    have st (d : (type_of% l)) v (i : ℕ) (hi : i < 4) :
        Sat (V_ d) v (stage i) ↔ ∃ a : (type_of% l), Order.succ a < d ∧ v i = V_ a := by
      have ss (x y : (type_of% (V_ l))) (hx : x ∈ V_ d) :
          (∀ z ∈ V_ d, z ∈ x → z ∈ y) ↔ x ⊆ y :=
        ⟨fun h z hz => h z (isTransitive_vonNeumann d x hx hz) hz, fun h _ _ hz => h hz⟩
      have ne : i ≠ 4 := by omega
      simp only [stage, se, sub, si, sa, sc, sm]
      simp [ne]
      constructor
      · rintro ⟨C, hc, hv, H⟩
        have aux (a : (type_of% l)) (N : (type_of% (V_ l))) (hn : N ∈ C) (ha : rank N = a) :
            N = V_ a := by
          induction a using WellFoundedLT.induction generalizing N with
          | ind a ih =>
            apply ZFSet.ext
            intro z
            constructor
            · exact fun hz => mem_vonNeumann.mpr ((rank_lt_of_mem hz).trans_eq ha)
            · intro hz
              obtain ⟨x, hx, hr⟩ := lt_rank_iff.mp ((mem_vonNeumann.mp hz).trans_eq ha.symm)
              have nd := isTransitive_vonNeumann d C hc hn
              have xd := isTransitive_vonNeumann d N nd hx
              obtain ⟨y, yd, yc, yn, xy, hsub⟩ := H N nd hn x xd hx
              have ye := ih (rank y) ((rank_lt_of_mem yn).trans_eq ha) y yc rfl
              have zy : z ⊆ y := by
                rw [ye, subset_vonNeumann]
                exact hr.trans (rank_mono ((ss x y xd).mp xy))
              exact hsub z (mem_vonNeumann_of_subset zy yd) ((ss _ _ (mem_vonNeumann_of_subset zy yd)).mpr zy)
        exact ⟨_, (Order.succ_le_of_lt (rank_lt_of_mem hv)).trans_lt (mem_vonNeumann.mp hc), aux _ _ hv rfl⟩
      · rintro ⟨a, ha, he⟩
        let C := ZFSet.range (fun j : Set.Iic a => V_ j.val)
        have cm (z : (type_of% (V_ l))) : z ∈ C ↔ ∃ b ≤ a, V_ b = z := by
          simp [C, ZFSet.mem_range]
        have hc : C ∈ V_ d := by
          apply mem_vonNeumann.mpr
          apply lt_of_le_of_lt _ ha
          apply rank_le_iff.mpr
          intro z hz
          obtain ⟨b,hb,rfl⟩ := (cm z).mp hz
          simpa using Order.lt_succ_of_le hb
        refine ⟨C,hc,(cm _).mpr ⟨a,le_rfl,he.symm⟩,?_⟩
        intro N nd hn x xd hx
        obtain ⟨b,hb,rfl⟩ := (cm N).mp hn
        have xm := mem_vonNeumann.mp hx
        have yc := (cm _).mpr ⟨rank x, xm.le.trans hb, rfl⟩
        refine ⟨_,isTransitive_vonNeumann d C hc yc,yc,vonNeumann_mem_of_lt xm,
          (ss _ _ xd).mpr (subset_vonNeumann.mpr le_rfl),?_⟩
        intro z zd hz
        exact mem_vonNeumann.mpr ((subset_vonNeumann.mp ((ss _ _ zd).mp hz)).trans_lt xm)
    let j := fun n : ℕ => if n = 0 then 0 else n + 3
    have ji : Function.Injective j := by unfold Function.Injective j; intros; split_ifs at * <;> omega
    have j3 (i : ℕ) : j i ≠ 3 := by unfold j; split <;> omega
    let rel : Fml → Fml := Fml.rec (motive := fun _ => Fml)
      (fun a b => .mem (j a) (j b)) (fun a b => .eq (j a) (j b))
      (fun _ p => .neg p) (fun _ _ p q => .and p q)
      (fun a _ p => .all (j a) (I (.mem (j a) 3) p))
    have sr (d : (type_of% l)) (p : Fml) (v : ℕ → (type_of% (V_ l))) (hv : v 3 ∈ V_ d) :
        Sat (V_ d) v (rel p) ↔ Sat (v 3) (v ∘ j) p := by
      induction p generalizing v with
      | mem => rfl
      | eq => rfl
      | neg p ih => exact not_congr (ih v hv)
      | and p q hp hq => exact and_congr (hp v hv) (hq v hv)
      | all a p ih =>
        change Sat _ _ (.all (j a) (I (.mem (j a) 3) (rel p))) ↔ _
        rw [sa, Sat]
        have aux (z : (type_of% (V_ l))) : Sat (V_ d) (Function.update v (j a) z) (rel p) ↔
            Sat (v 3) (Function.update (v ∘ j) a z) p := by
          have h3 : Function.update v (j a) z 3 = v 3 := Function.update_of_ne (j3 a).symm _ _
          have hh : Function.update v (j a) z ∘ j = Function.update (v ∘ j) a z := by
            funext n
            simp [Function.update_apply, ji.eq_iff]
          rw [ih _ (h3.symm ▸ hv), h3, hh]
        simp only [si, sm, Function.update_self, Function.update_of_ne (j3 a).symm, aux]
        exact ⟨fun h z hz => h z (isTransitive_vonNeumann d _ hv hz) hz, fun h z _ hz => h z hz⟩
    let test := fun p => Fml.and (.mem 0 3) (rel p)
    have tr (d a : (type_of% l)) p (v : ℕ → (type_of% (V_ l))) (x : (type_of% (V_ l)))
        (hx : v ∘ j = asg x ∅) (h : a < d) :
        Sat (V_ d) (Function.update v 3 (V_ a)) (test p) ↔ Models a p x ∅ := by
      have hh : Function.update v 3 (V_ a) ∘ j = asg x ∅ := by
        rw [← hx]; funext n; simp [j3 n]
      have h0 : v 0 = x := congrFun hx 0
      rw [sc, sm, sr d p _ (by simpa using vonNeumann_mem_of_lt h), hh]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0:ℕ) ≠ 3), h0, Models]
      exact ⟨fun h => ⟨h.1, mem_vonNeumann.mpr (by rw [rank_empty]; exact zero_le.trans_lt (mem_vonNeumann.mp h.1)), h.2⟩,
        fun h => ⟨h.1, h.2.2⟩⟩
    have asj (x y : (type_of% (V_ l))) : asg x y ∘ j = asg x ∅ := by
      funext n
      by_cases hn : n = 0
      · simp [j, hn, asg]
      · simp [j, hn, asg]
    have proj (a : (type_of% l)) p x : Models a (E 1 p) x ∅ ↔ ∃ y, Models a p x y := by
      have upd (y : (type_of% (V_ l))) : Function.update (asg x ∅) 1 y = asg x y := by
        funext n
        by_cases hn : n = 1
        · simp [hn, asg]
        · simp [asg, hn]
      simp only [Models, se, upd]
      constructor
      · rintro ⟨hx, _, y, hy, hs⟩
        exact ⟨y, hx, hy, hs⟩
      · rintro ⟨y, hx, hy, hs⟩
        exact ⟨hx, mem_vonNeumann.mpr (by rw [rank_empty]; exact zero_le.trans_lt (mem_vonNeumann.mp hx)), y, hy, hs⟩
    have refl : SingleRepl l ↔ SetReflection l := by
      constructor
      · intro h χ A ha hx
        let ψ := Fml.and (.all 2 (.neg (.mem 2 1))) χ
        have zero {θ : (type_of% l)} {x y} (hy : Models θ ψ x y) : y = ∅ := by
          have hh := hy.2.2
          simp [ψ, Sat, asg] at hh
          apply (eq_empty _).2
          intro z hz
          exact hh.1 z (isTransitive_vonNeumann θ y hy.2.1 hz) hz
        have liftχ {θ : (type_of% l)} {x} (hx : Models θ χ x ∅) : Models θ ψ x ∅ := by
          refine ⟨hx.1, hx.2.1, ?_⟩
          simp only [ψ, Sat]
          exact ⟨by simp [asg], hx.2.2⟩
        obtain ⟨β, hb, H⟩ := h ψ A ha (by
          intro x hxa
          obtain ⟨α, hα, H⟩ := hx x hxa
          exact ⟨α, hα, fun θ ht hl => ⟨∅, liftχ (H θ ht hl), fun _ hy => zero hy⟩⟩)
        refine ⟨β, hb, fun x hxa => ?_⟩
        obtain ⟨y, hy⟩ := H x hxa
        obtain rfl := zero hy
        exact ⟨hy.1, hy.2.1, hy.2.2.2⟩
      · intro h φ A ha hx
        obtain ⟨β, hb, H⟩ := h (E 1 φ) A ha (by
          intro x hxa
          obtain ⟨α, hα, H⟩ := hx x hxa
          exact ⟨α, hα, fun θ ht hl => (proj θ φ x).mpr (H θ ht hl).exists⟩)
        exact ⟨β, hb, fun x hxa => (proj β φ x).mp (H x hxa)⟩
    refine ⟨refl, ?_, ?_⟩
    · intro h ψ A ha H
      let χ := E 3 (.and (stage 3) (test (E 1 ψ)))
      obtain ⟨b,hb,B⟩ := refl.mp h χ A ha (by
        intro x hx
        obtain ⟨y, ⟨a,hal,hy⟩, _⟩ := H x hx
        refine ⟨_, lim.succ_lt hal, fun d hd _ => ?_⟩
        have ad := (Order.lt_succ a).trans hd
        refine ⟨mem_vonNeumann.mpr ((mem_vonNeumann.mp hy.1).trans ad),
          mem_vonNeumann.mpr (by rw [rank_empty]; exact zero_le.trans_lt ad), ?_⟩
        rw [se]
        refine ⟨_, vonNeumann_mem_of_lt ad, ?_⟩
        rw [sc, st _ _ _ (by decide)]
        exact ⟨⟨a,hd,by simp⟩,(tr d a (E 1 ψ) _ x (asj x ∅) ad).mpr ((proj _ _ _).mpr ⟨y,hy⟩)⟩)
      let P := fun y => ∃ x ∈ A, ∃ a < l, Models a ψ x y
      refine ⟨ZFSet.sep P (V_ b), mem_vonNeumann_of_subset (fun _ hz => (mem_sep.mp hz).1)
        (vonNeumann_mem_of_lt hb), fun y => ?_⟩
      rw [mem_sep]
      refine ⟨And.right, fun hy => ⟨?_, hy⟩⟩
      obtain ⟨x,hx,a,ha',hy⟩ := hy
      obtain ⟨_,_,hs⟩ := B x hx
      rw [se] at hs
      obtain ⟨z,hz,hs⟩ := hs
      rw [sc, st _ _ _ (by decide), Function.update_self] at hs
      obtain ⟨⟨t,ht,rfl⟩,hs⟩ := hs
      have tb := vonNeumann_mem_vonNeumann_iff.mp hz
      obtain ⟨w, hw⟩ := (proj _ _ _).mp ((tr b t (E 1 ψ) _ x (asj x ∅) tb).mp hs)
      rw [(H x hx).unique ⟨a,ha',hy⟩ ⟨t,tb.trans hb,hw⟩]
      exact isTransitive_vonNeumann b _ hz hw.2.1
    · intro h
      apply refl.mpr
      intro χ A ha H
      let good := fun i => Fml.all 3 (I (stage 3) (I (.mem i 3) (test χ)))
      let G := fun (x : (type_of% (V_ l))) (d a : (type_of% l)) =>
        ∀ t, a < t → Order.succ t < d → Models t χ x ∅
      have gg (d a : (type_of% l)) (v : ℕ → (type_of% (V_ l))) x (i : ℕ) (hi : i ≠ 3)
          (hv : v ∘ j = asg x ∅) (he : v i = V_ a) :
          Sat (V_ d) v (good i) ↔ G x d a := by
        simp only [good, sa, si, sm, st d _ 3 (by decide), Function.update_self,
          Function.update_of_ne hi, he]
        constructor
        · intro hh t hat ht
          have td := (Order.lt_succ t).trans ht
          exact (tr d t χ v x hv td).mp (hh _ (vonNeumann_mem_of_lt td)
            ⟨t,ht,rfl⟩ (vonNeumann_mem_of_lt hat))
        · rintro hh z hz ⟨t,ht,rfl⟩ hat
          exact (tr d t χ v x hv (vonNeumann_mem_vonNeumann_iff.mp hz)).mpr
            (hh t (vonNeumann_mem_vonNeumann_iff.mp hat) ht)
      let ψ := Fml.and (stage 1) (.and (good 1)
        (.all 2 (I (stage 2) (I (.mem 2 1) (.neg (good 2))))))
      have spec (d : (type_of% l)) x y :
          Sat (V_ d) (asg x y) ψ ↔ ∃ a, Order.succ a < d ∧ y = V_ a ∧ G x d a ∧
            ∀ b < a, ¬ G x d b := by
        rw [sc, st _ _ _ (by decide), sc, sa _ _ 2]
        have h1 : asg x y 1 = y := rfl
        rw [h1]
        have gv (b : (type_of% l)) :
            Sat (V_ d) (Function.update (asg x y) 2 (V_ b)) (good 2) ↔ G x d b := by
          apply gg _ _ _ _ _ (by decide) _ (by simp)
          rw [← asj x y]; funext n
          have : j n ≠ 2 := by unfold j; split <;> omega
          simp [this]
        have sn v p : Sat (V_ d) v (.neg p) ↔ ¬ Sat (V_ d) v p := by rw [Sat]
        simp only [si, sm, st d _ 2 (by decide), Function.update_self,
          Function.update_of_ne (by decide : (1:ℕ) ≠ 2), h1]
        simp only [sn]
        constructor
        · rintro ⟨⟨a,ha,hy⟩,hg,hm⟩
          refine ⟨a,ha,hy,(gg d a _ x 1 (by decide) (asj x y) hy).mp hg,?_⟩
          intro b hb hbg
          exact hm _ (vonNeumann_mem_of_lt (hb.trans ((Order.lt_succ a).trans ha)))
            ⟨b,(Order.succ_le_of_lt hb).trans_lt ((Order.lt_succ a).trans ha),rfl⟩
            (hy.symm ▸ vonNeumann_mem_of_lt hb) ((gv b).mpr hbg)
        · rintro ⟨a,ha,hy,hg,hm⟩
          refine ⟨⟨a,ha,hy⟩,(gg d a _ x 1 (by decide) (asj x y) hy).mpr hg,?_⟩
          rintro z hz ⟨b,hb,rfl⟩ hby
          rw [hy] at hby
          exact fun h => hm b (vonNeumann_mem_vonNeumann_iff.mp hby) ((gv b).mp h)
      let P := fun (x : (type_of% (V_ l))) (a : (type_of% l)) => a < l ∧
        ∀ t, a < t → t < l → Models t χ x ∅
      let R := fun x y => ∃ a < l, ∀ d, a < d → d < l → Models d ψ x y
      have least (x : (type_of% (V_ l))) (hx : x ∈ A) :
          ∃ a, P x a ∧ R x (V_ a) ∧ ∀ y, R x y → y = V_ a := by
        have xl := mem_vonNeumann.mp (isTransitive_vonNeumann l A ha hx)
        obtain ⟨a,ha,hm⟩ := wellFounded_lt.has_min {a | P x a} (H x hx)
        change P x a at ha
        let r := Order.succ (rank x)
        have hr : rank x < r ∧ r < l := ⟨Order.lt_succ _, lim.succ_lt xl⟩
        let c := max r (Order.succ a)
        have cl : c < l := max_lt hr.2 (lim.succ_lt ha.1)
        have stab (d : (type_of% l)) (hd : c < d) (dl : d < l) :
            Models d ψ x (V_ a) ∧ ∀ y, Models d ψ x y → y = V_ a := by
          have ad : Order.succ a < d := (le_max_right _ _).trans_lt hd
          have ga : G x d a := fun t ht htd => ha.2 t ht ((Order.lt_succ t).trans (htd.trans dl))
          have mi (b) (hb : b < a) : ¬ G x d b := by
            intro gb
            apply hm b _ hb
            refine ⟨hb.trans ha.1, fun t ht tl => ?_⟩
            rcases lt_or_ge a t with hat | hta
            · exact ha.2 t hat tl
            · exact gb t ht ((Order.succ_le_succ hta).trans_lt ad)
          refine ⟨⟨mem_vonNeumann.mpr (hr.1.trans ((le_max_left _ _).trans_lt hd)),
            vonNeumann_mem_of_lt ((Order.lt_succ a).trans ad),
            (spec d x _).mpr ⟨a,ad,rfl,ga,mi⟩⟩,?_⟩
          intro y hy
          obtain ⟨b,_,he,gb,mb⟩ := (spec d x y).mp hy.2.2
          rcases lt_trichotomy b a with h|h|h
          · exact (mi b h gb).elim
          · exact h ▸ he
          · exact (mb a h ga).elim
        refine ⟨a,ha,⟨c,cl,fun d hd dl => (stab d hd dl).1⟩,?_⟩
        rintro y ⟨b,hb,hy⟩
        have h := lim.succ_lt (max_lt cl hb)
        exact (stab _ (Order.lt_succ_of_le (le_max_left _ _)) h).2 y
          (hy _ (Order.lt_succ_of_le (le_max_right _ _)) h)
      obtain ⟨B,hB,hmem⟩ := h ψ A ha (by
        intro x hx
        obtain ⟨a,_,hr,hu⟩ := least x hx
        exact ⟨_,hr,hu⟩)
      refine ⟨rank B,mem_vonNeumann.mp hB,?_⟩
      intro x hx
      obtain ⟨a,hp,hr,_⟩ := least x hx
      have hlt := rank_lt_of_mem ((hmem _).mpr ⟨x,hx,hr⟩)
      exact hp.2 _ (by simpa using hlt) (mem_vonNeumann.mp hB)

  · intro κ hk
    have lim := Cardinal.isSuccLimit_ord hk.aleph0_lt.le
    have bound (A : (type_of% (V_ κ.ord))) (ha : A ∈ V_ κ.ord) (f : A → (type_of% κ.ord))
        (hf : ∀ i, f i < κ.ord) : ∃ b < κ.ord, ∀ i, f i < b := by
      obtain ⟨a, h, sub⟩ := mem_vonNeumann'.mp ha
      have hc := card_mono sub
      rw [card_vonNeumann] at hc
      have small : A.card < κ := hc.trans_lt ((Cardinal.preBeth_strictMono h).trans_eq hk.preBeth_ord)
      have hs : (⨆ i, f i) < κ.ord := Ordinal.lift_iSup_lt_of_lt_cof (by
        rw [← Ordinal.lift_cof, hk.isRegular.cof_ord, cardinalMk_coe_sort]
        simpa using small) hf
      exact ⟨_, lim.succ_lt hs, fun i => (le_ciSup bddAbove_of_small i).trans_lt (Order.lt_succ _)⟩
    constructor
    · intro ψ A ha H
      let P := fun x y => ∃ α < κ.ord, ∀ θ, α < θ → θ < κ.ord → Models θ ψ x y
      have ex (i : A) : ∃ y, P i y := (H i i.property).exists
      choose f hf using ex
      have hr (i : A) : rank (f i) < κ.ord := by
        obtain ⟨a, ha, h⟩ := hf i
        exact (mem_vonNeumann.mp (h _ (Order.lt_succ a) (lim.succ_lt ha)).2.1).trans (lim.succ_lt ha)
      obtain ⟨b, hb, h⟩ := bound A ha _ hr
      refine ⟨ZFSet.sep (fun y => ∃ x ∈ A, P x y) (V_ b),
        mem_vonNeumann_of_subset (fun _ hz => (mem_sep.mp hz).1) (vonNeumann_mem_of_lt hb), ?_⟩
      intro y
      rw [mem_sep]
      refine ⟨And.right, fun hy => ⟨?_, hy⟩⟩
      obtain ⟨x, hx, hp⟩ := hy
      rw [(H x hx).unique hp (hf ⟨x, hx⟩)]
      exact mem_vonNeumann.mpr (h _)
    · intro φ A ha H
      choose f hf using fun i : A => H i i.property
      obtain ⟨b, hb, h⟩ := bound A ha f (fun i => (hf i).1)
      exact ⟨b, hb, fun x hx => ((hf ⟨x, hx⟩).2 b (h _) hb).exists⟩

