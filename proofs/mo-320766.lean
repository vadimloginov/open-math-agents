import OMAStatements.S_mo_320766
import Mathlib

-- Problem: mo-320766
-- Upstream: https://mathoverflow.net/questions/320766
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P320766
open OMA.S_mo_320766

theorem k_mul_zero (K : FieldStruct) (x : K.Carrier) : K.mul x K.zero = K.zero := by
  have h1 : K.add (K.mul x K.zero) (K.mul x K.zero) = K.mul x K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul x K.zero))) h1
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2

instance zK (K : FieldStruct) : Zero K.Carrier := ⟨K.zero⟩
instance aK (K : FieldStruct) : Add K.Carrier := ⟨K.add⟩
instance nK (K : FieldStruct) : Neg K.Carrier := ⟨K.neg⟩

noncomputable instance fK (K : FieldStruct) : Field K.Carrier where
  add := K.add
  zero := K.zero
  neg := K.neg
  mul := K.mul
  one := K.one
  inv := K.inv
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero a := (K.add_comm a K.zero).trans (K.zero_add a)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := K.add_left_neg
  add_comm := K.add_comm
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one a := (K.mul_comm a K.one).trans (K.one_mul a)
  zero_mul a := (K.mul_comm K.zero a).trans (k_mul_zero K a)
  mul_zero a := k_mul_zero K a
  left_distrib := K.left_distrib
  right_distrib a b c := by
    change K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  mul_comm := K.mul_comm
  exists_pair_ne := ⟨K.zero, K.one, K.zero_ne_one⟩
  mul_inv_cancel := K.mul_inv_cancel
  inv_zero := K.inv_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem finSum_eq (K : FieldStruct) : ∀ {n : Nat} (f : Fin n → K.Carrier),
    fieldFinSum K f = ∑ i, f i
  | 0, _ => by rw [Fin.sum_univ_zero]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq K]; rfl

theorem part1 (M : Type) [Monoid M] (K : FieldStruct) (r : Nat) (χ : Fin r → (M →* K.Carrier))
    (h : ∀ i j : Fin r, i ≠ j → ∃ m, χ i m ≠ χ j m) (c : Fin r → K.Carrier)
    (hc : ∀ m, ∑ i, c i * χ i m = 0) (i : Fin r) : c i = 0 := by
  have hinj : Function.Injective χ := by
    intro i j hij
    by_contra hne
    obtain ⟨m, hm⟩ := h i j hne
    exact hm (by rw [hij])
  have h1 := (linearIndependent_monoidHom M K.Carrier).comp χ hinj
  rw [Fintype.linearIndependent_iff] at h1
  refine h1 c ?_ i
  funext m
  simpa [Finset.sum_apply] using hc m

section alg
variable {k : FieldStruct}

theorem a_add_zero (A : KAlg k) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem a_self (A : KAlg k) (x : A.Carrier) (h : A.add x x = x) : x = A.zero := by
  have h2 := congrArg (A.add (A.neg x)) h
  rwa [← A.add_assoc, A.add_left_neg, A.zero_add] at h2

theorem a_smul_zero (A : KAlg k) (r) : A.smul r A.zero = A.zero :=
  a_self A _ (by rw [← A.smul_add, A.zero_add])

theorem a_zero_smul (A : KAlg k) (a) : A.smul k.zero a = A.zero :=
  a_self A _ (by rw [← A.add_smul, k.zero_add])

theorem a_mul_one (A : KAlg k) (a) : A.mul a A.one = a := by rw [A.mul_comm, A.one_mul]

theorem hom_ext {A B : KAlg k} {f g : KAlgHom A B} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  congr
  funext a
  exact h a

variable {E : FieldExt k} {A : KAlg k}

def ev (ι : KAlgHom A E.toKAlg) (a : A.Carrier) : E.K.Carrier := ι.toFun a

variable (ι : KAlgHom A E.toKAlg)
theorem ev_zero : ev ι A.zero = 0 := ι.map_zero
theorem ev_one : ev ι A.one = 1 := ι.map_one
theorem ev_add (a b) : ev ι (A.add a b) = ev ι a + ev ι b := ι.map_add a b
theorem ev_mul (a b) : ev ι (A.mul a b) = ev ι a * ev ι b := ι.map_mul a b
theorem ev_smul (r a) : ev ι (A.smul r a) = E.embed r * ev ι a := ι.map_smul r a

theorem R_nil : rawEvalAt A E ι [] = 0 := rfl
theorem R_cons (p l) : rawEvalAt A E ι (p :: l) = p.2 * ev ι p.1 + rawEvalAt A E ι l := rfl

theorem R_append (u v) : rawEvalAt A E ι (u ++ v) = rawEvalAt A E ι u + rawEvalAt A E ι v := by
  induction u with
  | nil => rw [List.nil_append, R_nil, zero_add]
  | cons p u ih => rw [List.cons_append, R_cons, R_cons, ih, add_assoc]

theorem R_smul (c l) : rawEvalAt A E ι (rawTensorSmul A E c l) = c * rawEvalAt A E ι l := by
  induction l with
  | nil => exact (mul_zero c).symm
  | cons p u ih =>
    change rawEvalAt A E ι ((p.1, c * p.2) :: rawTensorSmul A E c u) = _
    rw [R_cons, R_cons, ih]; ring

theorem R_neg (l) : rawEvalAt A E ι (rawTensorNeg A E l) = - rawEvalAt A E ι l := by
  induction l with
  | nil => exact neg_zero.symm
  | cons p u ih =>
    change rawEvalAt A E ι ((p.1, - p.2) :: rawTensorNeg A E u) = _
    rw [R_cons, R_cons, ih]; ring

theorem R_mul1 (a c l) : rawEvalAt A E ι (l.map (fun p => (A.mul a p.1, E.K.mul c p.2))) =
    c * ev ι a * rawEvalAt A E ι l := by
  induction l with
  | nil => exact (mul_zero _).symm
  | cons p u ih =>
    rw [List.map_cons, R_cons, R_cons, ih]
    change c * p.2 * ev ι (A.mul a p.1) + _ = _
    rw [ev_mul]; ring

theorem R_mul (l m) : rawEvalAt A E ι (rawTensorMul A E l m) =
    rawEvalAt A E ι l * rawEvalAt A E ι m := by
  induction l with
  | nil => exact (zero_mul _).symm
  | cons p u ih =>
    obtain ⟨a, c⟩ := p
    rw [rawTensorMul, R_append, R_mul1, ih, R_cons]; ring

theorem R_one : rawEvalAt A E ι [(A.one, E.K.one)] = 1 := by
  rw [R_cons, R_nil, ev_one]
  change (1 : E.K.Carrier) * 1 + 0 = 1
  ring

theorem R_pure (a) : rawEvalAt A E ι [(a, E.K.one)] = ev ι a := by
  rw [R_cons, R_nil]
  change (1 : E.K.Carrier) * _ + 0 = _
  ring

theorem R_rel {l m} (h : (Quot.mk (TensorRel A E) l) = Quot.mk _ m) :
    rawEvalAt A E ι l = rawEvalAt A E ι m :=
  congrArg (evalAtTensor A E ι) h

/-- families of homs inducing a bijection exhaust all homs -/
theorem lemH {n : Nat} (e : Fin n → KAlgHom A E.toKAlg)
    (hi : ∀ l m, (∀ i, rawEvalAt A E (e i) l = rawEvalAt A E (e i) m) →
      (Quot.mk (TensorRel A E) l) = Quot.mk _ m)
    (hs : ∀ φ : Fin n → E.K.Carrier, ∃ l, ∀ i, rawEvalAt A E (e i) l = φ i) :
    Function.Bijective e := by
  classical
  constructor
  · intro i j hij
    by_contra hne
    obtain ⟨l, hl⟩ := hs (fun x => if x = i then 1 else 0)
    have h1 := hl i
    have h2 := hl j
    rw [hij, h2] at h1
    simp [Ne.symm hne] at h1
  · intro ι
    choose L hL using fun i : Fin n => hs (fun x => if x = i then 1 else 0)
    have hex : ∃ i, rawEvalAt A E ι (L i) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have key : ∀ (κ : KAlgHom A E.toKAlg) (s : List (Fin n)),
          rawEvalAt A E κ (s.flatMap L) = (s.map (fun i => rawEvalAt A E κ (L i))).sum := by
        intro κ s
        induction s with
        | nil => rfl
        | cons x s ih => rw [List.flatMap_cons, R_append, ih, List.map_cons, List.sum_cons]
      have h1 := R_rel ι (hi ((List.finRange n).flatMap L) [(A.one, E.K.one)] (by
        intro i
        rw [R_one, key, ← List.ofFn_eq_map, List.sum_ofFn]
        simp [hL]))
      rw [R_one, key, ← List.ofFn_eq_map, List.sum_ofFn] at h1
      simp [hcon] at h1
    obtain ⟨i, hne⟩ := hex
    refine ⟨i, hom_ext fun a => ?_⟩
    have h1 := R_rel ι (hi (rawTensorMul A E (L i) [(a, E.K.one)])
      (rawTensorSmul A E (ev (e i) a) (L i)) (by
        intro j
        rw [R_mul, R_smul, R_pure, hL]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]))
    rw [R_mul, R_smul, R_pure, mul_comm] at h1
    exact (mul_right_cancel₀ hne h1).symm

theorem q_append {l l' m m'} (h : (Quot.mk (TensorRel A E) l) = Quot.mk _ l')
    (h' : (Quot.mk (TensorRel A E) m) = Quot.mk _ m') :
    (Quot.mk (TensorRel A E) (l ++ m)) = Quot.mk _ (l' ++ m') := by
  have hE : Equivalence (TensorRel A E) := ⟨TensorRel.refl, TensorRel.symm, TensorRel.trans⟩
  have a1 := (Equivalence.eqvGen_iff hE).1 (Quot.eqvGen_exact h)
  have a2 := (Equivalence.eqvGen_iff hE).1 (Quot.eqvGen_exact h')
  exact Quot.sound (TensorRel.append_congr a1 a2)

end alg

section gal
variable {k : FieldStruct} (E : GaloisExt k)

def emb : k.Carrier →+* E.K.Carrier where
  toFun := E.embed
  map_zero' := E.embed_zero
  map_one' := E.embed_one
  map_add' := E.embed_add
  map_mul' := E.embed_mul

def actR (σ : Fin E.G.order) : E.K.Carrier →+* E.K.Carrier where
  toFun := E.act σ
  map_zero' := E.act_zero σ
  map_one' := E.act_one_val σ
  map_add' := E.act_add σ
  map_mul' := E.act_mul_val σ

theorem g_right_inv (G : FinGroup) (a) : G.mul a (G.inv a) = G.one := by
  have h : G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) = G.mul a (G.inv a) := by
    rw [G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul]
  rw [← h, G.mul_left_inv, G.one_mul, G.mul_left_inv]

theorem g_bij (G : FinGroup) (a) : Function.Bijective (G.mul a) := by
  rw [← Finite.injective_iff_bijective]
  intro x y h
  have h2 := congrArg (G.mul (G.inv a)) h
  simpa only [← G.mul_assoc, G.mul_left_inv, G.one_mul] using h2

theorem act_inv (σ x) : actR E σ (actR E (E.G.inv σ) x) = x := by
  change E.act σ (E.act _ x) = x
  rw [← E.act_mul, g_right_inv, E.act_one]

theorem ex_tr (x : E.K.Carrier) : ∃ r : k.Carrier, emb E r = ∑ σ, actR E σ x := by
  apply E.fixed_field
  intro ρ
  change actR E ρ _ = _
  rw [map_sum]
  rw [← (g_bij E.G ρ).sum_comp (fun σ => actR E σ x)]
  exact Finset.sum_congr rfl fun σ _ => (E.act_mul ρ σ x).symm

noncomputable def tr (x : E.K.Carrier) : k.Carrier := (ex_tr E x).choose
theorem tr_spec (x) : emb E (tr E x) = ∑ σ, actR E σ x := (ex_tr E x).choose_spec

theorem tr_add (x y) : tr E (x + y) = tr E x + tr E y := by
  apply (emb E).injective
  simp only [map_add, tr_spec, Finset.sum_add_distrib]

theorem actR_emb (σ r) : actR E σ (emb E r) = emb E r := E.act_embed σ r

theorem tr_emb (r x) : tr E (emb E r * x) = r * tr E x := by
  apply (emb E).injective
  simp only [map_mul, tr_spec, actR_emb, Finset.mul_sum]

theorem tr_zero : tr E 0 = 0 := by
  apply (emb E).injective
  simp only [map_zero, tr_spec, Finset.sum_const_zero]

theorem ex_dual : ∃ D : List (E.K.Carrier × E.K.Carrier), ∀ σ,
    (D.map (fun p => p.2 * actR E σ p.1)).sum = if σ = E.G.one then 1 else 0 := by
  obtain ⟨z, hz⟩ := E.galois_split (fun σ => if σ = E.G.one then 1 else 0)
  induction z using Quot.ind with
  | mk D =>
    refine ⟨D, fun σ => ?_⟩
    rw [← hz σ]
    clear hz
    induction D with
    | nil => rfl
    | cons p D ih => rw [List.map_cons, List.sum_cons, ih]; rfl

theorem dual_tr {D : List (E.K.Carrier × E.K.Carrier)} (hD : ∀ σ,
    (D.map (fun p => p.2 * actR E σ p.1)).sum = if σ = E.G.one then 1 else 0) (c) :
    (D.map (fun p => p.2 * emb E (tr E (p.1 * c)))).sum = c := by
  have h : ∀ D : List (E.K.Carrier × E.K.Carrier),
      (D.map (fun p => p.2 * emb E (tr E (p.1 * c)))).sum =
      ∑ σ, (D.map (fun p => p.2 * actR E σ p.1)).sum * actR E σ c := by
    intro D
    induction D with
    | nil => simp
    | cons p D ih =>
      rw [List.map_cons, List.sum_cons, ih, tr_spec, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [List.map_cons, List.sum_cons, map_mul]; ring
  rw [h]
  simp only [hD, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact E.act_one c

theorem ex_t : ∃ t, tr E t = 1 := by
  obtain ⟨D, hD⟩ := ex_dual E
  have h : ∃ v, tr E v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have := dual_tr E hD 1
    simp [hcon] at this
  obtain ⟨v, hv⟩ := h
  exact ⟨emb E (tr E v)⁻¹ * v, by rw [tr_emb, inv_mul_cancel₀ hv]⟩

variable {A : KAlg k}

noncomputable def T (b : E.K.Carrier) : List (A.Carrier × E.K.Carrier) → A.Carrier
  | [] => A.zero
  | p :: l => A.add (A.smul (tr E (b * p.2)) p.1) (T b l)

theorem piA_ev (σ) (ι : KAlgHom A E.toKAlg) (a) : ev (piAction E A σ ι) a = actR E σ (ev ι a) := rfl

theorem ev_T (b l) (ι : KAlgHom A E.toKAlg) : ev ι (T E b l) =
    ∑ σ, actR E σ (b * rawEvalAt A E.toFieldExt (piAction E A (E.G.inv σ) ι) l) := by
  induction l with
  | nil => simp only [T, ev_zero, R_nil, mul_zero, map_zero, Finset.sum_const_zero]
  | cons p l ih =>
    rw [T, ev_add, ev_smul, ih]
    change emb E _ * _ + _ = _
    rw [tr_spec, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [R_cons, piA_ev]
    simp only [mul_add, map_add, map_mul, act_inv, mul_assoc]

theorem T_append (b) (l m : List (A.Carrier × E.K.Carrier)) :
    T E b (l ++ m) = A.add (T E b l) (T E b m) := by
  induction l with
  | nil => exact (A.zero_add _).symm
  | cons p l ih => rw [List.cons_append, T, T, ih, A.add_assoc]

theorem T_single (b) (p : A.Carrier × E.K.Carrier) : T E b [p] = A.smul (tr E (b * p.2)) p.1 := by
  rw [T, T, a_add_zero]

theorem T_rel (b) {l m : List (A.Carrier × E.K.Carrier)} (h : TensorRel A E.toFieldExt l m) :
    T E b l = T E b m := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | append_congr _ _ h1 h2 => rw [T_append, T_append, h1, h2]
  | append_comm u v => rw [T_append, T_append, A.add_comm]
  | add_left a1 a2 c => rw [T_single, T, T_single, A.smul_add]
  | add_right a c1 c2 =>
    rw [T_single, T, T_single, ← A.add_smul]
    change A.smul (tr E (b * (c1 + c2))) a = A.smul (tr E (b * c1) + tr E (b * c2)) a
    rw [mul_add, tr_add]
  | zero_left c => rw [T_single, a_smul_zero]; rfl
  | zero_right a =>
    rw [T_single]
    change A.smul (tr E (b * 0)) a = _
    rw [mul_zero, tr_zero]; exact a_zero_smul A a
  | smul_mid r a c =>
    rw [T_single, T_single]
    change A.smul _ (A.smul r a) = A.smul (tr E (b * (emb E r * c))) a
    rw [mul_left_comm, tr_emb, ← A.smul_mul_assoc, k.mul_comm]; rfl

/-- `a ↦ a ⊗ 1` is injective -/
theorem pure_inj {a b : A.Carrier} (h : (Quot.mk (TensorRel A E.toFieldExt) [(a, E.K.one)]) =
    Quot.mk _ [(b, E.K.one)]) : a = b := by
  obtain ⟨t, ht⟩ := ex_t E
  have h1 := congrArg (Quot.lift (T E t) (fun _ _ h => T_rel E t h)) h
  change T E t [(a, E.K.one)] = T E t [(b, E.K.one)] at h1
  rw [T_single, T_single] at h1
  change A.smul (tr E (t * 1)) a = A.smul (tr E (t * 1)) b at h1
  rw [mul_one, ht] at h1
  exact ((A.smul_one a).symm.trans h1).trans (A.smul_one b)

theorem q_decomp {D : List (E.K.Carrier × E.K.Carrier)} (hD : ∀ σ,
    (D.map (fun p => p.2 * actR E σ p.1)).sum = if σ = E.G.one then 1 else 0)
    (l : List (A.Carrier × E.K.Carrier)) :
    (Quot.mk (TensorRel A E.toFieldExt) l) = Quot.mk _ (D.map (fun p => (T E p.1 l, p.2))) := by
  induction l with
  | nil =>
    clear hD
    induction D with
    | nil => rfl
    | cons p D ih => exact q_append (l := []) (l' := [_]) (Quot.sound (TensorRel.zero_left p.2).symm) ih
  | cons q l ih =>
    have h1 : ∀ D : List (E.K.Carrier × E.K.Carrier),
        (Quot.mk (TensorRel A E.toFieldExt)
          ([(q.1, (D.map (fun p => p.2 * emb E (tr E (p.1 * q.2)))).sum)] ++
            D.map (fun p => (T E p.1 l, p.2)))) =
        Quot.mk _ (D.map (fun p => (T E p.1 (q :: l), p.2))) := by
      intro D
      induction D with
      | nil => exact Quot.sound (TensorRel.zero_right q.1)
      | cons p D ih =>
        have e1 : (Quot.mk (TensorRel A E.toFieldExt) [(T E p.1 (q :: l), p.2)]) =
            Quot.mk _ ([(q.1, p.2 * emb E (tr E (p.1 * q.2)))] ++ [(T E p.1 l, p.2)]) := by
          rw [T]
          refine (Quot.sound (TensorRel.add_left _ _ _)).trans ?_
          refine q_append (l := [_]) (m := [_]) ?_ rfl
          rw [mul_comm p.2]
          exact Quot.sound (TensorRel.smul_mid _ _ _)
        have e2 := q_append e1 ih.symm
        refine Eq.trans ?_ e2.symm
        rw [List.map_cons, List.sum_cons, List.map_cons]
        refine (q_append (Quot.sound (TensorRel.add_right _ _ _)) rfl).trans ?_
        refine q_append (l := [_]) (l' := [_]) (m := _ :: _ :: _) (m' := _ :: _ :: _) rfl ?_
        exact q_append (l := [_, _]) (l' := [_, _]) (Quot.sound (TensorRel.append_comm [_] [_])) rfl
    rw [← h1 D, dual_tr E hD]
    exact q_append (l := [q]) (l' := [q]) rfl ih

theorem lemI {Y : Type} (e : Y → KAlgHom A E.toKAlg)
    (hcl : ∀ σ y, ∃ y', piAction E A σ (e y) = e y')
    (hj : ∀ a b, (∀ y, ev (e y) a = ev (e y) b) → a = b) (l m)
    (h : ∀ y, rawEvalAt A E.toFieldExt (e y) l = rawEvalAt A E.toFieldExt (e y) m) :
    (Quot.mk (TensorRel A E.toFieldExt) l) = Quot.mk _ m := by
  obtain ⟨D, hD⟩ := ex_dual E
  have hT : ∀ b, T E b l = T E b m := by
    intro b
    apply hj
    intro y
    rw [ev_T, ev_T]
    refine Finset.sum_congr rfl fun σ _ => ?_
    obtain ⟨y', hy⟩ := hcl (E.G.inv σ) y
    rw [hy, h]
  rw [q_decomp E hD l, q_decomp E hD m]
  simp only [hT]

theorem cast_bij {α β : Type} (h : α = β) : Function.Bijective (fun z : β => (h ▸ z : α)) := by
  subst h; exact Function.bijective_id

theorem split_data (S : SplitEtaleAlg E) :
    ∃ e : Fin S.deg → KAlgHom S.alg E.toKAlg,
      (∀ l m, (∀ i, rawEvalAt S.alg E.toFieldExt (e i) l = rawEvalAt S.alg E.toFieldExt (e i) m) →
        (Quot.mk (TensorRel S.alg E.toFieldExt) l) = Quot.mk _ m) ∧
      (∀ φ : Fin S.deg → E.K.Carrier, ∃ l, ∀ i, rawEvalAt S.alg E.toFieldExt (e i) l = φ i) := by
  obtain ⟨A, d, ⟨B, ce, h0, h1, ha, hn, hm, hs⟩, ⟨f, g, hfg, hgf⟩⟩ := S
  dsimp only
  let F : List (A.Carrier × E.K.Carrier) → Fin d → E.K.Carrier :=
    fun l => f.toFun (ce ▸ Quot.mk (TensorRel A E.toFieldExt) l)
  have Fr : ∀ {l m}, TensorRel A E.toFieldExt l m → F l = F m := by
    intro l m h
    change f.toFun (ce ▸ Quot.mk (TensorRel A E.toFieldExt) l) = _
    rw [Quot.sound h]
  have F0 : F [] = fun _ => 0 := by
    change f.toFun _ = _
    rw [← h0]; exact f.map_zero
  have F1 : F [(A.one, E.K.one)] = fun _ => 1 := by
    change f.toFun (ce ▸ pureTensor A.one E.K.one) = _
    rw [← h1]; exact f.map_one
  have Fa : ∀ l m, F (l ++ m) = fun i => F l i + F m i := by
    intro l m
    change f.toFun _ = _
    rw [← ha]; exact f.map_add _ _
  have Fm : ∀ l m, F (rawTensorMul A E.toFieldExt l m) = fun i => F l i * F m i := by
    intro l m
    change f.toFun _ = _
    rw [← hm]; exact f.map_mul _ _
  have Fs : ∀ c l, F (rawTensorSmul A E.toFieldExt c l) = fun i => c * F l i := by
    intro c l
    change f.toFun _ = _
    rw [← hs]; exact f.map_smul _ _
  let e : Fin d → KAlgHom A E.toKAlg := fun i =>
    { toFun := fun a => F [(a, E.K.one)] i
      map_zero := by rw [Fr (TensorRel.zero_left _), F0]; rfl
      map_one := by rw [F1]; rfl
      map_add := fun a b => by
        rw [Fr (TensorRel.add_left _ _ _)]
        exact congrFun (Fa [(a, E.K.one)] [(b, E.K.one)]) i
      map_mul := fun a b => by
        have := congrFun (Fm [(a, E.K.one)] [(b, E.K.one)]) i
        change F [(A.mul a b, E.K.mul E.K.one E.K.one)] i = _ at this
        rw [E.K.one_mul] at this
        exact this
      map_smul := fun r a => by
        rw [Fr (TensorRel.smul_mid _ _ _)]
        exact congrFun (Fs (E.embed r) [(a, E.K.one)]) i }
  have he : ∀ i l, rawEvalAt A E.toFieldExt (e i) l = F l i := by
    intro i l
    induction l with
    | nil => rw [F0]; rfl
    | cons p l ih =>
      have h2 := congrFun (Fa [p] l) i
      have h3 := congrFun (Fs p.2 [(p.1, E.K.one)]) i
      change F [(p.1, p.2 * 1)] i = _ at h3
      rw [mul_one] at h3
      rw [R_cons, ih]
      refine Eq.trans ?_ h2.symm
      change _ = F [(p.1, p.2)] i + _
      rw [h3]; rfl
  refine ⟨e, ?_, ?_⟩
  · intro l m h
    have h2 : F l = F m := funext fun i => by rw [← he, ← he, h]
    have h3 := congrArg g.toFun h2
    change g.toFun (f.toFun _) = g.toFun (f.toFun _) at h3
    rw [hgf, hgf] at h3
    exact (cast_bij ce).1 h3
  · intro φ
    obtain ⟨z, hz⟩ := (cast_bij ce).2 (g.toFun φ)
    induction z using Quot.ind with
    | mk l =>
      refine ⟨l, fun i => ?_⟩
      rw [he]
      change f.toFun _ i = _
      dsimp only at hz
      rw [hz]
      exact congrFun (hfg φ) i

theorem R_act (σ) (l : List (A.Carrier × E.K.Carrier)) (ι : KAlgHom A E.toKAlg) :
    rawEvalAt A E.toFieldExt ι (rawTensorAct A E σ l) =
      actR E σ (rawEvalAt A E.toFieldExt (piAction E A (E.G.inv σ) ι) l) := by
  induction l with
  | nil => exact (map_zero (actR E σ)).symm
  | cons p l ih =>
    change rawEvalAt A E.toFieldExt ι ((p.1, actR E σ p.2) :: rawTensorAct A E σ l) = _
    rw [R_cons, R_cons, ih, piA_ev, map_add, map_mul, act_inv]

theorem part2 (S : SplitEtaleAlg E) :
    (∃ (toHom : Fin S.deg → KAlgHom S.alg E.toKAlg)
          (ofHom : KAlgHom S.alg E.toKAlg → Fin S.deg),
          (∀ i, ofHom (toHom i) = i) ∧ (∀ ι, toHom (ofHom ι) = ι)) ∧
       (IsBijective (evalComparison E S.alg)) ∧
       (IsBijective (reconMap E S.alg).toFun) := by
  obtain ⟨e, hi, hs⟩ := split_data E S
  have hb := lemH e hi hs
  let q := Equiv.ofBijective e hb
  have hB : IsBijective (evalComparison E S.alg) := by
    constructor
    · intro x y h
      induction x using Quot.ind with
      | mk l => induction y using Quot.ind with
        | mk m => exact hi l m fun i => congrFun h (e i)
    · intro φ
      obtain ⟨l, hl⟩ := hs (fun i => φ (e i))
      refine ⟨Quot.mk _ l, funext fun ι => ?_⟩
      obtain ⟨i, rfl⟩ := hb.2 ι
      exact hl i
  refine ⟨⟨q, q.symm, q.symm_apply_apply, q.apply_symm_apply⟩, hB, ?_, ?_⟩
  · intro a b h
    apply pure_inj E
    apply hi
    intro i
    rw [R_pure, R_pure]
    exact congrFun (congrArg Subtype.val h) (e i)
  · rintro ⟨f, hf⟩
    obtain ⟨z, hz⟩ := hB.2 f
    induction z using Quot.ind with
    | mk l =>
      obtain ⟨t, ht⟩ := ex_t E
      refine ⟨T E t l, Subtype.ext (funext fun ι => ?_)⟩
      change ev ι (T E t l) = f ι
      have hz' : ∀ κ, rawEvalAt S.alg E.toFieldExt κ l = f κ := fun κ => congrFun hz κ
      have hf' : ∀ σ κ, f (piAction E S.alg σ κ) = actR E σ (f κ) := hf
      rw [ev_T]
      simp only [hz', hf', map_mul, act_inv]
      rw [← Finset.sum_mul, ← tr_spec, ht, map_one, one_mul]

/-! Part 3 -/
def evX (X : FinGSet E.G) (x : Fin X.size) : KAlgHom (MapGAlg E (Fin X.size) X.act) E.toKAlg where
  toFun := fun f => f.val x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_smul := fun _ _ => rfl

theorem evX_act (X : FinGSet E.G) (σ x) :
    evX E X (X.act σ x) = piAction E (MapGAlg E (Fin X.size) X.act) σ (evX E X x) :=
  hom_ext fun f => f.property σ x

theorem evX_inj (X : FinGSet E.G) (l m)
    (h : ∀ i, rawEvalAt _ E.toFieldExt (evX E X i) l = rawEvalAt _ E.toFieldExt (evX E X i) m) :
    (Quot.mk (TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt) l) = Quot.mk _ m :=
  lemI E (evX E X) (fun σ y => ⟨_, (evX_act E X σ y).symm⟩)
    (fun _ _ h => Subtype.ext (funext h)) l m h

theorem x_iff (X : FinGSet E.G) (ρ σ x x0) :
    X.act ρ x = X.act (E.G.mul ρ σ) x0 ↔ x = X.act σ x0 := by
  rw [X.act_mul]
  constructor
  · intro h
    have h2 := congrArg (X.act (E.G.inv ρ)) h
    rwa [← X.act_mul, ← X.act_mul, E.G.mul_left_inv, X.act_one, X.act_one] at h2
  · rintro rfl; rfl

noncomputable def orb (X : FinGSet E.G) (x0 : Fin X.size) (a : E.K.Carrier) :
    (MapGAlg E (Fin X.size) X.act).Carrier :=
  ⟨fun x => ∑ σ, if x = X.act σ x0 then actR E σ a else 0, fun ρ x => by
    change (∑ σ, if X.act ρ x = X.act σ x0 then actR E σ a else 0) =
      actR E ρ (∑ σ, if x = X.act σ x0 then actR E σ a else 0)
    rw [map_sum, ← (g_bij E.G ρ).sum_comp
      (fun σ => if X.act ρ x = X.act σ x0 then actR E σ a else 0)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [x_iff]
    split_ifs
    · exact E.act_mul ρ σ a
    · exact (map_zero (actR E ρ)).symm⟩

theorem evX_surj (X : FinGSet E.G) (φ : Fin X.size → E.K.Carrier) :
    ∃ l, ∀ i, rawEvalAt _ E.toFieldExt (evX E X i) l = φ i := by
  obtain ⟨D, hD⟩ := ex_dual E
  rw [← Finset.univ_sum_single φ]
  apply Finset.sum_induction _
    (fun φ : Fin X.size → E.K.Carrier => ∃ l, ∀ i, rawEvalAt _ E.toFieldExt (evX E X i) l = φ i)
  · rintro a b ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l ++ m, fun i => by rw [R_append, hl, hm]; rfl⟩
  · exact ⟨[], fun _ => rfl⟩
  · intro x0 _
    refine ⟨D.map (fun p => (orb E X x0 p.1, p.2 * φ x0)), fun x => ?_⟩
    have h : ∀ D : List (E.K.Carrier × E.K.Carrier),
        rawEvalAt _ E.toFieldExt (evX E X x) (D.map (fun p => (orb E X x0 p.1, p.2 * φ x0))) =
        ∑ σ, if x = X.act σ x0 then (D.map (fun p => p.2 * actR E σ p.1)).sum * φ x0 else 0 := by
      intro D
      induction D with
      | nil => simp [R_nil]
      | cons p D ih =>
        rw [List.map_cons, R_cons, ih]
        change p.2 * φ x0 * (∑ σ, if x = X.act σ x0 then actR E σ p.1 else 0) + _ = _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs
        · rw [List.map_cons, List.sum_cons]; ring
        · ring
    rw [h]
    simp only [hD]
    rw [Finset.sum_eq_single E.G.one]
    · rw [X.act_one, Pi.single_apply]; simp
    · intro σ _ hσ; simp [hσ]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem desc_bij (X : FinGSet E.G) : Function.Bijective (descentComparison E X) := by
  constructor
  · intro x y h
    induction x using Quot.ind with
    | mk l => induction y using Quot.ind with
      | mk m => exact evX_inj E X l m fun i => congrFun h i
  · intro φ
    obtain ⟨l, hl⟩ := evX_surj E X φ
    exact ⟨Quot.mk _ l, funext hl⟩

def transp {K : FieldStruct} (B : KAlg K) {C : Type} (e : C ≃ B.Carrier) : KAlg K where
  Carrier := C
  zero := e.symm B.zero
  one := e.symm B.one
  add x y := e.symm (B.add (e x) (e y))
  neg x := e.symm (B.neg (e x))
  mul x y := e.symm (B.mul (e x) (e y))
  smul c x := e.symm (B.smul c (e x))
  add_assoc a b c := by simp only [Equiv.apply_symm_apply, B.add_assoc]
  add_comm a b := by rw [B.add_comm]
  zero_add a := by simp only [Equiv.apply_symm_apply, B.zero_add, Equiv.symm_apply_apply]
  add_left_neg a := by simp only [Equiv.apply_symm_apply, B.add_left_neg]
  mul_assoc a b c := by simp only [Equiv.apply_symm_apply, B.mul_assoc]
  mul_comm a b := by rw [B.mul_comm]
  one_mul a := by simp only [Equiv.apply_symm_apply, B.one_mul, Equiv.symm_apply_apply]
  left_distrib a b c := by simp only [Equiv.apply_symm_apply, B.left_distrib]
  smul_one a := by simp only [B.smul_one, Equiv.symm_apply_apply]
  smul_mul_assoc r s a := by simp only [Equiv.apply_symm_apply, B.smul_mul_assoc]
  smul_add r a b := by simp only [Equiv.apply_symm_apply, B.smul_add]
  add_smul r s a := by simp only [Equiv.apply_symm_apply, B.add_smul]
  smul_mul_left r a b := by simp only [Equiv.apply_symm_apply, B.smul_mul_left]

noncomputable def eX (X : FinGSet E.G) :
    BaseChangeCarrier (MapGAlg E (Fin X.size) X.act) E.toFieldExt ≃ (ProdKAlg E.K X.size).Carrier :=
  Equiv.ofBijective _ (desc_bij E X)

noncomputable def splitX (X : FinGSet E.G) : SplitEtaleAlg E where
  alg := MapGAlg E (Fin X.size) X.act
  deg := X.size
  bc :=
    { alg := transp (ProdKAlg E.K X.size) (eX E X)
      carrier_eq := rfl
      zero_eq := (Equiv.symm_apply_eq _).2 (funext fun i => rfl)
      one_eq := (Equiv.symm_apply_eq _).2 (funext fun i => (R_one (evX E X i)).symm)
      add_eq := fun l m => (Equiv.symm_apply_eq _).2 (funext fun i => (R_append (evX E X i) l m).symm)
      neg_eq := fun l => (Equiv.symm_apply_eq _).2 (funext fun i => (R_neg (evX E X i) l).symm)
      mul_eq := fun l m => (Equiv.symm_apply_eq _).2 (funext fun i => (R_mul (evX E X i) l m).symm)
      smul_eq := fun c l => (Equiv.symm_apply_eq _).2 (funext fun i => (R_smul (evX E X i) c l).symm) }
  splitIso :=
    { hom :=
        { toFun := eX E X
          map_zero := Equiv.apply_symm_apply _ _
          map_one := Equiv.apply_symm_apply _ _
          map_add := fun _ _ => Equiv.apply_symm_apply _ _
          map_mul := fun _ _ => Equiv.apply_symm_apply _ _
          map_smul := fun _ _ => Equiv.apply_symm_apply _ _ }
      inv :=
        { toFun := (eX E X).symm
          map_zero := rfl
          map_one := rfl
          map_add := fun a b => by simp only [transp, Equiv.apply_symm_apply]
          map_mul := fun a b => by simp only [transp, Equiv.apply_symm_apply]
          map_smul := fun r a => by simp only [transp, Equiv.apply_symm_apply] }
      hom_inv := (eX E X).apply_symm_apply
      inv_hom := (eX E X).symm_apply_apply }

end gal

/-! Part 4 : GF(4)/GF(2) -/
def F2 : FieldStruct where
  Carrier := Bool
  decEq := inferInstance
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl

/-- `(a, b)` is `a + b ω` with `ω² = ω + 1`. -/
def F4 : FieldStruct where
  Carrier := Bool × Bool
  decEq := inferInstance
  zero := (false, false)
  one := (true, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg := id
  mul x y := (xor (x.1 && y.1) (x.2 && y.2), xor (xor (x.1 && y.2) (x.2 && y.1)) (x.2 && y.2))
  inv x := (xor x.1 x.2, x.2)
  add_assoc := by decide +kernel
  add_comm := by decide +kernel
  zero_add := by decide +kernel
  add_left_neg := by decide +kernel
  mul_assoc := by decide +kernel
  mul_comm := by decide +kernel
  one_mul := by decide +kernel
  left_distrib := by decide +kernel
  zero_ne_one := by decide +kernel
  mul_inv_cancel := by decide +kernel
  inv_zero := rfl

def C2 : FinGroup where
  order := 2
  pos := by decide
  one := 0
  mul a b := a + b
  inv a := a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide

def act4 (σ : Fin 2) (x : Bool × Bool) : Bool × Bool :=
  if σ = 0 then x else (xor x.1 x.2, x.2)

def E4 : GaloisExt F2 where
  K := F4
  embed := fun r => ((r, false) : Bool × Bool)
  embed_zero := rfl
  embed_one := rfl
  embed_add := by unfold F2 F4; decide +kernel
  embed_mul := by unfold F2 F4; decide +kernel
  G := C2
  act := act4
  act_one := by unfold C2 F4; decide +kernel
  act_mul := by unfold C2 F4; decide +kernel
  act_zero := by unfold C2 F4; decide +kernel
  act_one_val := by unfold C2 F4; decide +kernel
  act_add := by unfold C2 F4; decide +kernel
  act_mul_val := by unfold C2 F4; decide +kernel
  act_embed := by unfold C2 F2 F4; decide +kernel
  fixed_field := by unfold C2 F2 F4; decide +kernel
  galois_split := by
    intro φ
    let c : F4.Carrier := F4.add (φ (0 : Fin 2)) (φ (1 : Fin 2))
    let w : F4.Carrier := ((false, true) : Bool × Bool)
    refine ⟨Quot.mk _ [(w, c), (F4.one, F4.add (φ (0 : Fin 2)) (F4.mul c w))], ?_⟩
    have key : ∀ x y : Bool × Bool, ∀ σ : Fin 2,
        F4.add (F4.mul (F4.add x y) (act4 σ (false, true)))
          (F4.add (F4.mul (F4.add x (F4.mul (F4.add x y) ((false, true) : Bool × Bool)))
            (act4 σ (true, false))) F4.zero) = if σ = 0 then x else y := by
      unfold F4; decide +kernel
    intro σ
    refine (key (φ (0 : Fin 2)) (φ (1 : Fin 2)) σ).trans ?_
    change Fin 2 at σ
    fin_cases σ <;> rfl

def X4 : FinGSet E4.G where
  size := 2
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl

theorem part4 : ∃ (k : FieldStruct) (E : GaloisExt k) (A : SplitEtaleAlg E),
       E.G.order = 2 ∧ A.deg = 2 ∧
       ∃ ι1 ι2 : KAlgHom A.alg E.toKAlg, ∃ a : A.alg.Carrier, ι1.toFun a ≠ ι2.toFun a := by
  refine ⟨F2, E4, splitX E4 X4, rfl, rfl, ?_⟩
  obtain ⟨⟨f, g, hgf, _⟩, _⟩ := part2 E4 (splitX E4 X4)
  refine ⟨f (0 : Fin 2), f (1 : Fin 2), ?_⟩
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have h := congrArg g (hom_ext hcon)
  have h2 : (0 : Fin 2) = 1 := (hgf (0 : Fin 2)).symm.trans (h.trans (hgf (1 : Fin 2)))
  exact absurd h2 (by decide)

abbrev monM(M : MonoidStruct) : Monoid M.Carrier where
  mul := M.mul
  one := M.one
  mul_assoc := M.mul_assoc
  one_mul := M.one_mul
  mul_one := M.mul_one

abbrev monA{k : FieldStruct} (A : KAlg k) : Monoid A.Carrier where
  mul := A.mul
  one := A.one
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := a_mul_one A

theorem all : type_of% @OMA.S_mo_320766.main := by
  refine ⟨?_, ?_, ?_, ?_, part4⟩
  · intro M K r χ h c hc
    let _ := monM M
    exact part1 M.Carrier K r
      (fun i => { toFun := (χ i).toFun, map_one' := (χ i).map_one, map_mul' := (χ i).map_mul }) h c
      (fun m => (finSum_eq K _).symm.trans (hc m))
  · intro k E A r ι h c hc
    let _ := monA A
    exact part1 A.Carrier E.K r
      (fun i => { toFun := (ι i).toFun, map_one' := (ι i).map_one, map_mul' := (ι i).map_mul }) h c
      (fun m => (finSum_eq E.K _).symm.trans (hc m))
  · intro k E A
    obtain ⟨h1, h2, h3⟩ := part2 E A
    refine ⟨h1, h2, fun σ l => funext fun ι => R_act E σ l ι, ?_, h3⟩
    intro B f l ι
    change rawEvalAt _ _ _ _ = rawEvalAt _ _ _ _
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.map_cons, R_cons, R_cons, ih]; rfl
  · intro k E X
    have hb := desc_bij E X
    have he := lemH (evX E X) (evX_inj E X) (evX_surj E X)
    exact ⟨⟨fun _ _ h => hb.1 h, hb.2⟩, ⟨splitX E X, rfl, rfl⟩, evX E X, fun _ _ => rfl,
      ⟨fun _ _ h => he.1 h, he.2⟩, evX_act E X⟩

end OMA.P320766

theorem OMA.solution : type_of% @OMA.S_mo_320766.main := by
  exact OMA.P320766.all
