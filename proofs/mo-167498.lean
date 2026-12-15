import OMAStatements.S_mo_167498
import Mathlib

-- Problem: mo-167498
-- Upstream: https://mathoverflow.net/questions/167498
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_167498
open OMA.S_mo_167498

section
variable {V : Type} [DecidableEq V] {K : V → Type} [∀ v, CommGroup (K v)]
  {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
  (ψ : ∀ v, K v → G)

noncomputable def glob (x : Idele K U) := ∏ᶠ v, ψ v (x.val v)

lemma supp (hu : IsUnramifiedAE U ψ) (x : Idele K U) :
    ∃ S : List V, S.Nodup ∧ ∀ v, v ∉ S → (U v).mem (x.val v) ∧
      ∀ u, (U v).mem u → ψ v u = 1 := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := x.fin_support
  refine ⟨(s ++ t).dedup, List.nodup_dedup _, fun v hv => ?_⟩
  simp at hv
  exact ⟨ht v hv.2, hs v hv.1⟩

lemma fs (hu : IsUnramifiedAE U ψ) (x : Idele K U) :
    Function.HasFiniteMulSupport (fun v => ψ v (x.val v)) := by
  obtain ⟨s, _, hs⟩ := supp ψ hu x
  apply (s.toFinset.finite_toSet).subset
  intro v hv
  simp only [Finset.mem_coe, List.mem_toFinset]
  by_contra hn
  exact hv ((hs v hn).2 _ (hs v hn).1)

lemma formula (s : List V) (x : Idele K U) (hn : s.Nodup)
    (hs : ∀ v, v ∉ s → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) :
    glob ψ x = listProd (s.map fun v => ψ v (x.val v)) := by
  have e : ∀ l : List G, listProd l = l.prod := by
    intro l
    induction l <;> simp_all only [listProd, List.prod_nil, List.prod_cons]
  rw [e, ← List.prod_toFinset _ hn]
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  simp only [Finset.mem_coe, List.mem_toFinset]
  by_contra h
  exact hv ((hs v h).2 _ (hs v h).1)

lemma gm (hp : ∀ v, IsGroupHom (ψ v)) (hu : IsUnramifiedAE U ψ) (x y : Idele K U) :
    glob ψ (ideleMul x y) = glob ψ x * glob ψ y := by
  unfold glob
  simp only [ideleMul, fun v => (hp v).2]
  exact finprod_mul_distrib (fs ψ hu x) (fs ψ hu y)

lemma ge (hp : ∀ v, IsGroupHom (ψ v)) (v : V) (a : K v) :
    glob ψ (embedLocal (U := U) v a) = ψ v a := by
  unfold glob
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := {v}), Finset.prod_singleton]
  · simp [embedLocal]
  intro w hw
  by_contra h
  have hn : w ≠ v := by simpa using h
  exact hw (by simp [embedLocal, hn, (hp w).1])

lemma uniqueG (hp : ∀ v, IsGroupHom (ψ v)) (hu : IsUnramifiedAE U ψ)
    (F : Idele K U → G) (hm : ∀ x y, F (ideleMul x y) = F x * F y)
    (he : ∀ v a, F (embedLocal v a) = ψ v a)
    (hz : ∀ x, (∀ v, (U v).mem (x.val v) → ψ v (x.val v) = 1) →
      (∀ v, (U v).mem (x.val v)) → F x = 1) (x : Idele K U) :
    F x = glob ψ x := by
  obtain ⟨s, hn, hs⟩ := supp ψ hu x
  rw [formula ψ s x hn hs]
  replace hs : ∀ w, w ∉ s → (U w).mem (x.val w) ∧ ψ w (x.val w) = 1 := fun w h => ⟨(hs w h).1, (hs w h).2 _ (hs w h).1⟩
  clear hu
  induction s generalizing x with
  | nil => exact hz x (fun v _ => (hs v (by simp)).2) (fun v => (hs v (by simp)).1)
  | cons v s ih =>
    let y : Idele K U := ideleMul (embedLocal v (x.val v)⁻¹) x
    have yv : y.val v = 1 := by simp [y, ideleMul, embedLocal]
    have yw (w : V) (h : w ≠ v) : y.val w = x.val w := by simp [y, ideleMul, embedLocal, h]
    have hy : ∀ w, w ∉ s → (U w).mem (y.val w) ∧ ψ w (y.val w) = 1 := by
      intro w hw
      by_cases h : w = v
      · subst w
        rw [yv]
        exact ⟨(U v).one_mem, (hp v).1⟩
      rw [yw w h]
      have t := hs w (by simp [h, hw])
      exact t
    have hxy : ideleMul (embedLocal v (x.val v)) y = x := by
      apply (show ∀ a b : Idele K U, a.val = b.val → a = b from by rintro ⟨a,h⟩ ⟨b,i⟩ e; cases (show a = b from e); rfl)
      funext w
      by_cases h : w = v
      · subst w
        simp [ideleMul, embedLocal, yv]
      simp [ideleMul, embedLocal, h, yw w h]
    rw [List.nodup_cons] at hn
    have eq := hm (embedLocal v (x.val v)) y
    rw [hxy, he, ih y hn.2 hy] at eq
    rw [eq, List.map_cons, listProd]
    congr 2
    exact List.map_congr_left fun w hw => by
      rw [yw w (by rintro rfl; exact hn.1 hw)]

end
section
open Polynomial
variable {k : Type} [Field k]

noncomputable def P : List k → k[X]
  | [] => 0
  | a :: l => P l * X + C a

lemma padd (a b : List k) : P (polyAdd a b) = P a + P b := by
  induction a generalizing b with
  | nil => simp [polyAdd, P]
  | cons a l ih =>
    cases b with
    | nil => simp [polyAdd, P]
    | cons b r => simp only [polyAdd, P, ih, map_add]; ring

lemma pscale (c : k) (a : List k) : P (polyScale c a) = C c * P a := by
  induction a with
  | nil => simp [polyScale, P]
  | cons a l ih => simp only [polyScale, P, ih, map_mul]; ring

lemma pmul (a b : List k) : P (polyMul a b) = P a * P b := by
  induction a with
  | nil => simp [polyMul, P]
  | cons a l ih => simp only [polyMul, padd, pscale, P, ih, map_zero]; ring

lemma surj (p : k[X]) : ∃ a : List k, P a = p := by
  by_cases h : p.divX = 0
  · exact ⟨[p.coeff 0], by simpa [P] using (divX_eq_zero_iff.mp h).symm⟩
  have lt : p.divX.natDegree < p.natDegree := by
    have e := congrArg natDegree p.divX_mul_X_add
    rw [add_comm, natDegree_add_eq_right_of_degree_lt (degree_lt_degree (by
      rw [natDegree_C, natDegree_mul_X h]; omega)), natDegree_mul_X h] at e
    omega
  obtain ⟨l, hl⟩ := surj p.divX
  exact ⟨p.coeff 0 :: l, by rw [P, hl, divX_mul_X_add]⟩
termination_by p.natDegree

variable [DecidableEq k]

lemma pzero (a : List k) : P a = 0 ↔ polyTrim a = [] := by
  induction a with
  | nil => simp [P, polyTrim]
  | cons a l ih =>
    rw [P, polyTrim]
    split
    · rename_i h
      simp [ih.mpr h.1, h.2]
    rename_i h
    simp only [List.cons_ne_nil, iff_false]
    intro e
    have ha : a = 0 := by simpa using congrArg (fun p : k[X] => p.coeff 0) e
    simp [ha] at e
    exact h ⟨ih.mp e, ha⟩

lemma trim (a b : List k) : P a = P b ↔ polyTrim a = polyTrim b := by
  induction a generalizing b with
  | nil => rw [P, polyTrim, eq_comm, pzero, eq_comm]
  | cons a l ih =>
    cases b with
    | nil => exact pzero _
    | cons b r =>
      constructor
      · intro e
        have h : a = b := by simpa [P] using congrArg (fun p : k[X] => p.coeff 0) e
        subst b
        simp [P] at e
        rw [polyTrim, polyTrim, (ih r).mp e]
      · intro e
        rw [polyTrim, polyTrim] at e
        split at e <;> split at e <;> simp_all [P]

lemma info (a : List k) : (P a).natDegree = polyDeg a ∧ (P a).leadingCoeff = polyLead a := by
  induction a with
  | nil => simp [P, polyDeg, polyLead, polyTrim]
  | cons a l ih =>
    by_cases h : P l = 0
    · simp [P, h, polyDeg, polyLead, polyTrim, (pzero l).mp h]
      split <;> simp_all only [List.length_nil, List.reverse_nil, List.reverse_cons, List.nil_append, List.length_cons, Nat.zero_sub, Nat.sub_self, and_self]
    have hn := mt (pzero l).mpr h
    have lt : (C a).degree < (P l * X).degree := degree_lt_degree (by
      rw [natDegree_C, natDegree_mul_X h]; omega)
    rw [P, add_comm, natDegree_add_eq_right_of_degree_lt lt, leadingCoeff_add_of_degree_lt lt,
      natDegree_mul_X h, leadingCoeff_mul, leadingCoeff_X, mul_one, ih.1, ih.2]
    simp [polyDeg, polyLead, polyTrim, hn]
    have hr : (polyTrim l).reverse ≠ [] := by simpa
    cases he : (polyTrim l).reverse with
    | nil => contradiction
    | cons b t =>
      have : 0 < (polyTrim l).length := List.length_pos_iff.mpr hn
      simp
      omega

lemma good (a : List k) (hm : (P a).Monic) (hi : Irreducible (P a)) :
    polyIsMonic a ∧ polyIsIrred a := by
  refine ⟨⟨mt (pzero a).mpr hi.ne_zero, (info a).2.symm.trans hm⟩, ?_, ?_⟩
  · rw [← (info a).1]
    by_contra! h
    have e := eq_C_of_natDegree_eq_zero (show (P a).natDegree = 0 by omega)
    have hn : (P a).coeff 0 ≠ 0 := fun h => hi.ne_zero (by rw [e, h, map_zero])
    exact hi.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  intro b c h
  have e := (trim _ _).mpr h
  rw [pmul] at e
  rw [← (info b).1, ← (info c).1]
  exact (hi.isUnit_or_isUnit e.symm).imp natDegree_eq_zero_of_isUnit natDegree_eq_zero_of_isUnit

lemma factorsP (p : k[X]) (hp : p ≠ 0) :
    ∃ (c : k) (ps : List (List k)), c ≠ 0 ∧
      (∀ a ∈ ps, polyIsMonic a ∧ polyIsIrred a) ∧ p = C c * P (polyProd ps) := by
  by_cases h : p.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero h
    exact ⟨p.coeff 0, [], fun hc => hp (by rw [e, hc, map_zero]), by simp,
      by simpa [polyProd, P] using e⟩
  obtain ⟨g, hm, hi, q, eq⟩ := exists_monic_irreducible_factor p
    (fun hu => h (natDegree_eq_zero_of_isUnit hu))
  have hq : q ≠ 0 := fun he => hp (by rw [eq, he, mul_zero])
  obtain ⟨a, ha⟩ := surj g
  have hg := good a (ha.symm ▸ hm) (ha.symm ▸ hi)
  have lt : q.natDegree < p.natDegree := by
    rw [eq, natDegree_mul hi.ne_zero hq]
    have t := hg.2.1
    rw [← (info a).1, ha] at t
    omega
  obtain ⟨c, ps, hc, hs, he⟩ := factorsP q hq
  refine ⟨c, a :: ps, hc, List.forall_mem_cons.mpr ⟨hg, hs⟩, ?_⟩
  rw [eq, he, polyProd, pmul, ha]
  ring
termination_by p.natDegree

lemma sumP (ps : List (List k)) (hs : ∀ a ∈ ps, polyIsMonic a ∧ polyIsIrred a) :
    P (polyProd ps) ≠ 0 ∧ natListSum (ps.map polyDeg) = (P (polyProd ps)).natDegree := by
  induction ps with
  | nil => simp [polyProd, P, natListSum]
  | cons a ps ih =>
    rw [List.forall_mem_cons] at hs
    have ha := mt (pzero a).mp hs.1.1.1
    obtain ⟨hn, he⟩ := ih hs.2
    rw [polyProd, pmul]
    exact ⟨mul_ne_zero ha hn, by rw [List.map_cons, natListSum, he, natDegree_mul ha hn, (info a).1]⟩

lemma degP (f : List k) (c : k) (ps : List (List k)) (hc : c ≠ 0)
    (hs : ∀ a ∈ ps, polyIsMonic a ∧ polyIsIrred a)
    (he : polyTrim f = polyTrim (polyScale c (polyProd ps))) :
    natListSum (ps.map polyDeg) = polyDeg f := by
  rw [← (info f).1, (trim _ _).mpr he, pscale, natDegree_C_mul hc]
  exact (sumP ps hs).2
end

lemma zcast (n : ℤ) (m : ℕ) (hm : 0 < m) :
    ((zToZHat n).val m hm : ℤ) = n % (m : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma zinj (a b : ℤ) (h : zToZHat a = zToZHat b) : a = b := by
  let m := (b - a).natAbs + 1
  have hm : 0 < m := Nat.succ_pos _
  have e : a ≡ b [ZMOD (m : ℤ)] := by
    change a % (m : ℤ) = b % (m : ℤ)
    rw [← zcast a m hm, ← zcast b m hm, h]
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp e) (by omega)
  omega

lemma outside : ∃ w : ZHat, ∀ n : ℤ, zToZHat n ≠ w := by
  let A (m : ℕ) := 2 ^ m.factorization 2
  let B (m : ℕ) := m / A m
  have cop (m : ℕ) (hm : 0 < m) : (A m).Coprime (B m) :=
    (Nat.coprime_ordCompl Nat.prime_two hm.ne').pow_left _
  let r (m : ℕ) (hm : 0 < m) := (Nat.chineseRemainder (cop m hm) 0 1).val
  have spec (m : ℕ) (hm : 0 < m) :
      r m hm ≡ 0 [MOD A m] ∧ r m hm ≡ 1 [MOD B m] :=
    (Nat.chineseRemainder (cop m hm) 0 1).property
  have compat (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (h : d ∣ m) :
      r m hm % m % d = r d hd % d := by
    rw [Nat.mod_mod_of_dvd _ h]
    have e : r m hm ≡ r d hd [MOD A d * B d] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul (cop d hd)).mp
      exact ⟨((spec m hm).1.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hm.ne' h 2)).trans
        (spec d hd).1.symm, ((spec m hm).2.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd h 2)).trans
        (spec d hd).2.symm⟩
    rw [show A d * B d = d from Nat.ordProj_mul_ordCompl_eq_self d 2] at e
    exact e
  let w : ZHat := ⟨fun m hm => r m hm % m, fun _ hm => Nat.mod_lt _ hm, compat⟩
  refine ⟨w, fun n hn => ?_⟩
  let t := n.natAbs
  have ht : t < 2 ^ t := Nat.lt_two_pow_self
  have hm : 0 < 2 ^ t := by omega
  have ea : A (2 ^ t) = 2 ^ t := by simp [A, Nat.factorization_pow, Nat.prime_two.factorization]
  have h0 := (spec _ hm).1
  rw [ea] at h0
  have ez : n % ((2 ^ t : ℕ) : ℤ) = 0 := by
    rw [← zcast n _ hm, hn]
    change ((r _ hm % _ : ℕ) : ℤ) = 0
    exact_mod_cast (show r _ hm % (2 ^ t) = 0 by simpa [Nat.ModEq] using h0)
  have en := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_of_emod_eq_zero ez)
    (by simpa using ht)
  have h3 := (spec 3 (by decide)).2
  rw [show B 3 = 3 by simp [B, A, Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]] at h3
  have e3 := zcast n 3 (by decide)
  rw [hn, en] at e3
  change ((r 3 (by decide) % 3 : ℕ) : ℤ) = _ at e3
  rw [show r 3 (by decide) % 3 = 1 from h3] at e3
  norm_num at e3

end OMA.Aux_mo_167498

open OMA.S_mo_167498 OMA.Aux_mo_167498

theorem OMA.solution : type_of% @OMA.S_mo_167498.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V d K ik U G ig ψ hp hu
    have one : glob ψ (ideleOne (U := U)) = 1 := by
      simp [glob, ideleOne, fun v => (hp v).1]
    refine ⟨glob ψ, ⟨one, gm ψ hp hu, ?_, ge ψ hp, formula ψ⟩, ?_⟩
    · intro x
      apply eq_inv_of_mul_eq_one_left
      rw [← gm ψ hp hu]
      have e : ideleMul (ideleInv x) x = ideleOne := by
        unfold ideleMul ideleOne
        congr 1
        funext v
        simp [ideleInv]
      rw [e, one]
    · rintro F ⟨_, hm, he, hz⟩
      exact uniqueG ψ hp hu F hm he hz
  · intro V d K ik U I sys ψ hp hu hc hl
    let inst : ∀ i, CommGroup (sys.G i) := sys.instG
    have compat (x : Idele K U) {i j : I} (h : sys.le i j) :
        sys.proj h (glob (ψ j) x) = glob (ψ i) x := by
      let F : sys.G j →* sys.G i := ⟨⟨sys.proj h, (sys.proj_hom h).1⟩, (sys.proj_hom h).2⟩
      change F _ = _
      rw [glob, F.map_finprod (fs _ (hu j) x)]
      exact finprod_congr fun v => hc h v _
    let F (x : Idele K U) : ProfiniteLim sys := ⟨fun i => glob (ψ i) x, compat x⟩
    refine ⟨F, fun i => ge _ (hp i), ?_, ?_⟩
    · intro hd i g
      obtain ⟨l, rfl⟩ := hl i g
      obtain ⟨_, ⟨x, rfl⟩, e⟩ := hd l i
      obtain ⟨s, hn, hs⟩ := supp _ (hu i) x
      refine ⟨s.map (fun v => ⟨v, x.val v⟩), ?_⟩
      rw [List.map_map, ← e]
      exact (formula _ s x hn hs).symm
    · intro hg l i
      obtain ⟨s, hs⟩ := hg i (l.val i)
      suffices ∃ x : Idele K U, glob (ψ i) x = listProd (s.map fun p => ψ i p.1 p.2) by
        obtain ⟨x, hx⟩ := this
        exact ⟨F x, ⟨x, rfl⟩, hx.trans hs⟩
      clear hs
      induction s with
      | nil =>
        refine ⟨ideleOne, ?_⟩
        simp [glob, ideleOne, fun v => (hp i v).1, listProd]
      | cons a s ih =>
        obtain ⟨x, hx⟩ := ih
        refine ⟨ideleMul (embedLocal a.1 a.2) x, ?_⟩
        rw [gm _ (hp i) (hu i), ge _ (hp i), hx, List.map_cons, listProd]
  · rintro V d K ik U G ig L D ψ F hp hu ⟨_, hm, he, _⟩ hd v α β x ha hb hba _ hne
    let ψ' (w : V) (a : K w) := if w = v then α (ψ w a) else ψ w a
    let f (z : Idele K U) := ψ v (z.val v)
    let H (z : Idele K U) := F z * α (f z) / f z
    have ker (w : V) (a : K w) : ψ' w a = 1 ↔ ψ w a = 1 := by
      unfold ψ'
      split
      · exact ⟨fun h => by rw [← hba (ψ w a), h, hb.1], fun h => by rw [h, ha.1]⟩
      rfl
    refine ⟨ψ', H, ?_, ?_, ker, ?_, ?_, ?_, ?_⟩
    · intro w
      by_cases hw : w = v
      · simp only [IsGroupHom, ψ', if_pos hw, (hp w).1, (hp w).2, ha.1, ha.2]
        simp
      simpa [ψ', hw] using hp w
    · obtain ⟨s, hs⟩ := hu
      exact ⟨s, fun w hw u h => (ker w u).mpr (hs w hw u h)⟩
    · intro w
      simp only [ker]
    · intro w a
      unfold H
      rw [he]
      by_cases hw : w = v
      · subst w
        simp [ψ', f, embedLocal]
      simp [ψ', hw, f, embedLocal, Ne.symm hw, (hp v).1, ha.1]
    · intro z t
      unfold H
      rw [hm]
      simp only [f, ideleMul, (hp v).2, ha.2]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    · simpa [H, hd, div_eq_one, f] using hne
  · intro k ik dk
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨c, ps, hc, hs, he⟩ := factorsP (P f) (mt (pzero f).mp hf)
      have e := (trim f (polyScale c (polyProd ps))).mp (by rw [pscale, he])
      exact ⟨c, ps, hc, hs, e, degP f c ps hc hs e⟩
    · intro f g c d s t hc hd hs ht ef eg
      rw [degP f c s hc hs ef, degP g d t hd ht eg]
      omega
    · have h : P ([0, 1] : List k) = Polynomial.X := by simp [P]
      have hg := good ([0, 1] : List k) (by rw [h]; exact Polynomial.monic_X)
        (by rw [h]; exact Polynomial.irreducible_X)
      refine ⟨hg.1, hg.2, ?_, ?_, fun m hm => ?_⟩
      · simp [polyDeg, polyTrim]
      · simp [polyDeg, polyTrim]
      · rw [Nat.mod_eq_of_lt (show 2 < m by omega)]
        decide
  · refine ⟨?_, zinj, ?_, outside⟩
    · intro a b
      apply (show ∀ x y : ZHat, x.val = y.val → x = y from by
        rintro ⟨x,h,i⟩ ⟨y,j,l⟩ e; cases (show x = y from e); rfl)
      funext m hm
      apply Nat.cast_injective (R := ℤ)
      rw [zcast]
      simp only [zHatAdd, Int.natCast_emod, Int.natCast_add, zcast, Int.add_emod a b]
    · intro x m hm
      refine ⟨x.val m hm, ?_⟩
      apply Nat.cast_injective (R := ℤ)
      rw [zcast, Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.lt_mod m hm)]
