import OMAStatements.S_mo_366891
import Mathlib

-- Problem: mo-366891
-- Upstream: https://mathoverflow.net/questions/366891
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_366891
open OMA.S_mo_366891 Topology Set Filter
universe u
variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {P Q : BundleData X}

lemma cutoff (x : X) (U : Set X) (hu : U ∈ 𝓝 x) :
    ∃ (r : C(X, ℂ)) (K : Set X), IsClosed K ∧ K ⊆ U ∧
      (∀ᶠ y in 𝓝 x, r y = 1) ∧ (∀ y ∉ K, r y = 0) ∧
      ∀ y, ∃ t : Set.Icc (0 : ℝ) 1, r y = (t.val : ℂ) := by
  obtain ⟨K,hk,ck,ku⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨L,hl,cl,lk⟩ := exists_mem_nhds_isClosed_subset (mem_interior_iff_mem_nhds.mpr hk |>
    isOpen_interior.mem_nhds)
  obtain ⟨r,h0,h1,hr⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl cl (disjoint_compl_left.mono_right lk)
  refine ⟨⟨fun y => r y, Complex.continuous_ofReal.comp r.continuous⟩,K,ck,ku,?_,?_,
    fun y => ⟨⟨r y,hr y⟩,rfl⟩⟩
  · filter_upwards [hl] with y hy
    change (r y : ℂ) = 1
    rw [show r y = 1 from h1 hy, Complex.ofReal_one]
  · intro y hy
    change (r y : ℂ) = 0
    rw [show r y = 0 from h0 (fun h => hy (interior_subset h)), Complex.ofReal_zero]

lemma localize (f : Sec P ≃ₜ Sec Q) (hf : SectionLinear f)
    (s t : Sec P) (x : X) (he : s.val x = t.val x) :
    (f s).val x = (f t).val x := by
  let D := {U : Set X // U ∈ 𝓝 x}
  have : Nonempty D := ⟨⟨univ,univ_mem⟩⟩
  have : IsCodirectedOrder D :=
    ⟨fun a b => ⟨⟨a.val ∩ b.val,inter_mem a.property b.property⟩,
      inter_subset_left,inter_subset_right⟩⟩
  choose r K _ck ku h1 h0 hr using fun i : D => cutoff x i.val i.property
  let g := fun i => blend P (r i) (1 - r i) s t
  have hg : Tendsto g atBot (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro A ca B ob ab
    have aux (U : Set X) (hu : U ∈ 𝓝 x)
        (hh : ∀ y ∈ A, y ∈ U → ∀ i, (g i).val y ∈ B) :
        ∀ᶠ i in atBot, MapsTo (g i).val A B := by
      filter_upwards [eventually_le_atBot (⟨U,hu⟩ : D)] with i hi
      intro y hy
      by_cases h : y ∈ K i
      · exact hh y hy (hi (ku i h)) i
      change P.mix (r i y) (1 - r i y) (s.val y) (t.val y) ∈ B
      rw [h0 i y h, sub_zero, P.mix_right _ _ ((s.property y).trans (t.property y).symm)]
      exact ab hy
    by_cases hx : x ∈ A
    · let I := Set.Icc (0 : ℝ) 1
      let W := TopCat.of (X × I)
      let a : C(W,ℂ) := ⟨fun z => z.2.val, by
        exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)⟩
      let m : C(X × I,P.space) := ⟨_, P.mix_cont W a (1-a)
        ⟨fun z => s.val z.1,s.val.continuous.comp continuous_fst⟩
        ⟨fun z => t.val z.1,t.val.continuous.comp continuous_fst⟩
        (fun z => (s.property z.1).trans (t.property z.1).symm)⟩
      apply aux {y | MapsTo (m.curry y) univ B}
      · apply ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ ob).preimage
          m.curry.continuous).mem_nhds
        intro z _
        change P.mix (z.val : ℂ) (1 - z.val) (s.val x) (t.val x) ∈ B
        rw [he,P.mix_same]
        exact ab hx
      · intro y _ hy i
        obtain ⟨z,hz⟩ := hr i y
        change P.mix (r i y) (1 - r i y) (s.val y) (t.val y) ∈ B
        rw [hz]
        exact hy (mem_univ z)
    · exact aux Aᶜ (ca.isClosed.isOpen_compl.mem_nhds hx) fun _ h h' => (h' h).elim
  have := Q.haus
  have hc : Continuous (fun v : Sec P => (f v).val x) :=
    (continuous_subtype_val.comp f.continuous).eval continuous_const
  apply tendsto_nhds_unique _ (hc.continuousAt.tendsto.comp hg)
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  change (f s).val x = (f (blend P (r i) (1-r i) s t)).val x
  rw [hf]
  change _ = Q.mix (r i x) (1-r i x) ((f s).val x) ((f t).val x)
  rw [(h1 i).self_of_nhds, sub_self, Q.mix_left _ _ (((f s).property x).trans ((f t).property x).symm)]

lemma liftSec (hp : IsBundle P) (p : P.space) :
    ∃ l : P.space → Sec P, ContinuousAt l p ∧ ∀ᶠ q in 𝓝 p, (l q).val (P.pr q) = q := by
  obtain ⟨V,_,_,_,_,_,_,charts⟩ := hp
  obtain ⟨O,e,d,ho,hp,he,hd,hz,hde,hed,_⟩ := charts (P.pr p)
  obtain ⟨r,K,ck,ko,h1,h0,_⟩ := cutoff _ _ (ho.mem_nhds hp)
  let m := fun z : V × X => d (z.2,r z.2 • z.1)
  have cm : Continuous m := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases h : z.2 ∈ O
    · exact (hd.continuousAt ((ho.prod isOpen_univ).mem_nhds ⟨h,mem_univ _⟩)).comp
        (continuous_snd.prodMk ((r.continuous.comp continuous_snd).smul continuous_fst)).continuousAt
    · apply (P.zero.continuous.comp continuous_snd).continuousAt.congr
      filter_upwards [(ck.isOpen_compl.preimage continuous_snd).mem_nhds
        (show z.2 ∉ K from fun a => h (ko a))] with w hw
      change P.zero w.2 = d (w.2,r w.2 • w.1)
      rw [h0 _ hw,zero_smul,hz]
  let M : C(V × X,P.space) := ⟨m,cm⟩
  have pr (v : V) (x : X) : P.pr (M.curry v x) = x := by
    change P.pr (d (x,r x • v)) = x
    by_cases h : x ∈ O
    · exact (hde x h _).1
    rw [h0 x (fun a => h (ko a)),zero_smul,hz,P.pr_zero]
  refine ⟨fun q => ⟨M.curry (e q),pr _⟩,?_,?_⟩
  · exact tendsto_subtype_rng.mpr (M.curry.continuous.continuousAt.comp
      (he.continuousAt ((ho.preimage P.pr.continuous).mem_nhds hp)))
  · filter_upwards [P.pr.continuous.continuousAt.eventually h1,
      (ho.preimage P.pr.continuous).mem_nhds hp] with q h hq
    change d (P.pr q,r (P.pr q) • e q) = q
    rw [h,one_smul,hed q hq]

lemma recover (hp : IsBundle P) (f : Sec P ≃ₜ Sec Q) (hf : SectionLinear f) :
    ∃ F : C(P.space,Q.space), (∀ p, Q.pr (F p) = P.pr p) ∧
      ∀ (s : Sec P) x, F (s.val x) = (f s).val x := by
  choose l cl hl using liftSec hp
  let F := fun p => (f (l p p)).val (P.pr p)
  have ev (s : Sec P) (x : X) : F (s.val x) = (f s).val x := by
    unfold F
    rw [s.property]
    apply localize f hf
    simpa only [s.property] using (hl (s.val x)).self_of_nhds
  have cf : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have c : ContinuousAt (fun q => (f (l p q)).val (P.pr q)) p :=
      ((continuous_subtype_val.comp f.continuous).continuousAt.comp (cl p)).eval
        P.pr.continuous.continuousAt
    apply c.congr
    filter_upwards [hl p] with q h
    exact (ev (l p q) (P.pr q)).symm.trans (congrArg F h)
  exact ⟨⟨F,cf⟩,fun p => (f (l p p)).property _,ev⟩

lemma backward (hp : IsBundle P) (hq : IsBundle Q) (h : SectionIso P Q) :
    BundleIso P Q := by
  obtain ⟨f,hf⟩ := h
  have hi : SectionLinear (P := Q) (Q := P) f.symm := by
    intro a b s t
    apply f.injective
    rw [f.apply_symm_apply,hf,f.apply_symm_apply,f.apply_symm_apply]
  obtain ⟨F,pr,ev⟩ := recover hp f hf
  obtain ⟨G,_,eg⟩ := recover hq f.symm hi
  have left (p : P.space) : G (F p) = p := by
    obtain ⟨l,_,hl⟩ := liftSec hp p
    have e := hl.self_of_nhds
    exact (congrArg (fun q => G (F q)) e.symm).trans (by rw [ev,eg,f.symm_apply_apply,e])
  have right (q : Q.space) : F (G q) = q := by
    obtain ⟨l,_,hl⟩ := liftSec hq q
    have e := hl.self_of_nhds
    exact (congrArg (fun p => F (G p)) e.symm).trans (by rw [eg,ev,f.apply_symm_apply,e])
  refine ⟨⟨⟨F,G,left,right⟩,F.continuous,G.continuous⟩,pr,?_⟩
  intro p q eq a b
  obtain ⟨l,_,hl⟩ := liftSec hp p
  obtain ⟨k,_,hk⟩ := liftSec hp q
  have e := hl.self_of_nhds
  have d := hk.self_of_nhds
  rw [← eq] at d
  have z := ev (blend P (ContinuousMap.const X a) (ContinuousMap.const X b) (l p) (k q)) (P.pr p)
  rw [hf] at z
  change F (P.mix a b ((l p).val (P.pr p)) ((k q).val (P.pr p))) =
    Q.mix a b ((f (l p)).val (P.pr p)) ((f (k q)).val (P.pr p)) at z
  rw [← ev,← ev,e,d] at z
  exact z

omit [CompactSpace X] [T2Space X] in
lemma forward (h : BundleIso P Q) : SectionIso P Q := by
  obtain ⟨f,pr,mix⟩ := h
  let F : Sec P → Sec Q := fun s =>
    ⟨(⟨f,f.continuous⟩ : C(P.space,Q.space)).comp s.val,fun x => (pr _).trans (s.property x)⟩
  let G : Sec Q → Sec P := fun t =>
    ⟨(⟨f.symm,f.symm.continuous⟩ : C(Q.space,P.space)).comp t.val,fun x => by
      change P.pr (f.symm (t.val x)) = x
      rw [← pr,f.apply_symm_apply,t.property]⟩
  have l (s : Sec P) : G (F s) = s :=
    Subtype.ext (ContinuousMap.ext fun _ => f.symm_apply_apply _)
  have r (t : Sec Q) : F (G t) = t :=
    Subtype.ext (ContinuousMap.ext fun _ => f.apply_symm_apply _)
  refine ⟨⟨⟨F,G,l,r⟩,?_,?_⟩,?_⟩
  · exact ((ContinuousMap.continuous_postcomp (⟨f,f.continuous⟩ : C(P.space,Q.space))).comp
      continuous_subtype_val).subtype_mk _
  · exact ((ContinuousMap.continuous_postcomp (⟨f.symm,f.symm.continuous⟩ : C(Q.space,P.space))).comp
      continuous_subtype_val).subtype_mk _
  · intro a b s t
    exact Subtype.ext (ContinuousMap.ext fun x =>
      mix _ _ ((s.property x).trans (t.property x).symm) (a x) (b x))

open scoped ContDiff
noncomputable def phase (t : ℝ) := Complex.exp (t * (Real.pi : ℂ) * Complex.I)

lemma shift (t : ℝ) : phase (t+1) = -phase t := by
  unfold phase
  push_cast
  rw [add_mul,one_mul,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

noncomputable def turn (z : ℝ → ℂ) (s : Raw) : Raw :=
  fun i p => (s i p + s (!i) p + z p.1 * (s i p - s (!i) p)) / 2

lemma undo (z w : ℝ → ℂ) (h : ∀ t, z t * w t = 1) (s : Raw) :
    turn z (turn w s) = s := by
  funext i p
  simp only [turn,Bool.not_not]
  linear_combination (s i p - s (!i) p) / 2 * h p.1

lemma smoothTurn (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hs : ∀ t, z (t+1) = -z t) (b : Bool) (s : Raw) (h : SmoothSection b s) :
    SmoothSection (!b) (turn z s) := by
  obtain ⟨c,xp,tp⟩ := h
  refine ⟨fun i => ?_,fun i t x => ?_,fun i t x => ?_⟩
  · exact (((c i).add (c (!i))).add
      ((hz.comp contDiff_fst).mul ((c i).sub (c (!i))))).div_const _
  · simp only [turn,xp]
  · cases b <;> simp [turn,tp,hs] <;> ring

lemma smooth : SameSmoothModule := by
  let w := fun t => phase (-t)
  have inv (t : ℝ) : w t * phase t = 1 := by
    simp [w,phase,Complex.exp_neg,Complex.exp_ne_zero]
  have c : ContDiff ℝ ∞ phase := by
    unfold phase
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.mul
      contDiff_const).mul contDiff_const)
  have sw (t : ℝ) : w (t+1) = -w t := by
    have e := shift (-(t+1))
    rw [show -(t+1)+1 = -t by ring] at e
    exact (neg_eq_iff_eq_neg.mp e.symm)
  refine ⟨⟨turn phase,turn w,undo w phase inv,
    undo phase w (fun t => (mul_comm _ _).trans (inv t))⟩,?_,?_⟩
  · intro s
    constructor
    · exact smoothTurn phase c shift false s
    · intro h
      have e := smoothTurn w (c.comp contDiff_id.neg) sw true (turn phase s) h
      rw [undo w phase inv] at e
      exact e
  · intro a s t
    funext i p
    simp only [Equiv.coe_fn_mk,turn]
    ring

lemma family : ¬ FamilyMap := by
  rintro ⟨f,h⟩
  let z : Bool × Circle := (false,1)
  have c : Continuous (fun t => (f (t,z)).1) :=
    (f.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have e := isPreconnected_univ.constant c.continuousOn (mem_univ (0+1 : ℝ)) (mem_univ 0)
  rw [h] at e
  exact (Bool.not_eq_self _).mp e

lemma infiniteFiber : InfiniteFiber := by
  intro n
  let e := Set.Infinite.natEmbedding _ (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num))
  let p := fun i : Fin n => (e i.val).val
  let g := fun (i : Fin n) (x : ℝ) =>
    ((Real.cos ((x - p i) * (2 * Real.pi)) - 1 : ℝ) : ℂ)
  have zero (i j : Fin n) : g i (p j) = 0 ↔ i = j := by
    simp only [g,Complex.ofReal_eq_zero,sub_eq_zero,Real.cos_eq_one_iff]
    constructor
    · rintro ⟨k,h⟩
      have hk := mul_right_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) h
      have hi : p i ∈ Ioo (0 : ℝ) 1 := (e i.val).property
      have hj : p j ∈ Ioo (0 : ℝ) 1 := (e j.val).property
      have a : (-1 : ℝ) < k := by linarith [hi.2,hj.1]
      have b : (k : ℝ) < 1 := by linarith [hi.1,hj.2]
      have a' : -1 < k := by exact_mod_cast a
      have b' : k < 1 := by exact_mod_cast b
      rw [show k = 0 by omega,Int.cast_zero] at hk
      exact Fin.ext (e.injective (Subtype.ext (show p i = p j by linarith)))
    · rintro rfl
      exact ⟨0,by simp⟩
  refine ⟨p,fun i x => ∏ k ∈ Finset.univ.erase i, g k x,?_,?_⟩
  · intro i
    constructor
    · apply contDiff_prod
      intro k _
      exact Complex.ofRealCLM.contDiff.comp
        ((((contDiff_id.sub contDiff_const).mul contDiff_const).cos).sub contDiff_const)
    · intro x
      apply Finset.prod_congr rfl
      intro k _
      unfold g
      rw [show (x + 1 - p k) * (2 * Real.pi) =
        (x - p k) * (2 * Real.pi) + 2 * Real.pi by ring,Real.cos_add_two_pi]
  · intro i j
    simp [Finset.prod_eq_zero_iff,zero,ne_comm]

end OMA.Aux_mo_366891

open OMA.Aux_mo_366891 in
theorem OMA.solution : type_of% @OMA.S_mo_366891.main := by
  refine ⟨?_,infiniteFiber,smooth,family⟩
  intro X _ _ P Q hp hq
  exact ⟨forward,backward hp hq⟩
