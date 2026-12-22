import OMAReductions.R_mo_208045_R1
import Mathlib
-- ID: mo-208045.R1.H4
-- UTC: 2026-12-22T03:43:51Z
-- SHA: d1b4849708f55c9dbdc3fb8b413235c8124cb811
-- Model: GPT-6

open OMA.S_mo_208045

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_mo_208045_R1.H4 := by
  unfold OMA.R_mo_208045_R1.H4
  suffices h : ∃ (G : Type) (_ : Group G),
      (∀ a b : QuillenPi1 G, a * b = b * a) ∧
      ∃ (g : G) (z : Fin 3 → GroupHomology (SubgroupCarrier (perfectRadical G)) 2),
        z 0 ≠ z 1 ∧ (∀ i, z i + z i = 0) ∧
        ∀ i, (conjHomologyAction G 2).act g (z i) = z (i+1) by
    obtain ⟨G, inst, hab, g, z, hne, ht, hg⟩ := h
    refine ⟨G, inst, hab, g, z 0 + z 1, z 1 + z 2, ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      exact hne (add_right_cancel (he.trans (ht 1).symm))
    · rw [add_add_add_comm, ht, ht, zero_add]
    · rw [add_add_add_comm, ht, ht, zero_add]
    · rw [(conjHomologyAction G 2).act_add, hg, hg]
      rfl
    · rw [(conjHomologyAction G 2).act_add, hg, hg, add_assoc (z 0), ← add_assoc (z 1), ht, zero_add]
      exact add_comm (z 2) (z 0)
  have pairCycle (P : Type) [Group P] (a b : P) (hc : a*b=b*a) (ha : a*a=1) :
      ∃ c : BarCycle P 2, c.val = Quotient.mk (freeAbSetoid _)
        [(1, ![a,b]), (-1, ![b,a])] ∧
        (let z : GroupHomology P 2 := Quotient.mk (homologySetoid P 2) c; z + z = 0) := by
    have d1 (x y : P) : barBoundaryList 1 ![x,y] =
        [(1, ![x]),(-1, ![x*y]),(1, ![y])] := by
      simp only [barBoundaryList, barBoundaryList.go, List.cons.injEq, Prod.mk.injEq]
      repeat' first | constructor | rfl | funext i; fin_cases i <;> rfl
    have d2 (x y z : P) : barBoundaryList 2 ![x,y,z] =
        [(-1, ![x,y]),(1, ![x,y*z]),(-1, ![x*y,z]),(1, ![y,z])] := by
      simp only [barBoundaryList, barBoundaryList.go, List.cons.injEq, Prod.mk.injEq]
      repeat' first | constructor | rfl | funext i; fin_cases i <;> rfl
    let u : BarChain P 2 := Quotient.mk (freeAbSetoid _) [(1, ![a,b]), (-1, ![b,a])]
    have hu : IsBarCycle 2 u := by
      change barBoundary 1 u = 0
      apply Quotient.sound
      intro t
      simp only [listExtend, d1, List.map_cons, List.map_nil, List.cons_append, List.nil_append, one_mul, neg_one_mul, neg_neg]
      simp only [evalChain, hc]
      split_ifs <;> norm_num <;> grind
    refine ⟨⟨u, hu⟩, rfl, ?_⟩
    apply Quotient.sound
    refine ⟨Quotient.mk (freeAbSetoid _) [(1, ![a,a,b]),(-1, ![a,b,a]),(1, ![b,a,a]),
      (1, ![(1:P),1,b]),(1, ![b,1,1])], ?_⟩
    change _ = u + u - 0
    rw [sub_zero]
    apply Quotient.sound
    intro t
    simp only [listExtend, d2, List.map_cons, List.map_nil, List.cons_append, List.nil_append, one_mul, neg_one_mul, neg_neg]
    simp only [evalChain, hc, ha, one_mul, mul_one ]
    have hneg (p : Prop) [Decidable p] : (if p then (-1:Int) else 0) = -(if p then 1 else 0) := by
      split <;> simp
    simp only [hc, ha, one_mul, mul_one, hneg]
    rw [hc]
    try rw [hc]
    try rw [mul_one b]
    rw [ha]
    abel
  have separate (P : Type) [Group P] (f : P → P → ZMod 2)
      (hf : ∀ a b c, -f a b + f a (b*c) - f (a*b) c + f b c = 0)
      (a b c d : P) (h : f a b - f b a ≠ f c d - f d c)
      (u v : BarCycle P 2)
      (hu : u.val = Quotient.mk (freeAbSetoid _) [(1, ![a,b]),(-1, ![b,a])])
      (hv : v.val = Quotient.mk (freeAbSetoid _) [(1, ![c,d]),(-1, ![d,c])]) :
      Quotient.mk (homologySetoid P 2) u ≠ Quotient.mk (homologySetoid P 2) v := by
    intro he
    obtain ⟨w, hw⟩ : IsBarBoundary 2 (u.val - v.val) := Quotient.exact he
    rw [hu,hv] at hw
    let phi := fun t : Fin 2 → P => [(((f (t 0) (t 1)).val : Int), ())]
    have eq := congrArg (freeAbExtend phi) hw
    refine Quotient.inductionOn w (motive := fun w => freeAbExtend phi (barBoundary 2 w) =
        freeAbExtend phi (@Sub.sub (BarChain P 2) _ (Quotient.mk (freeAbSetoid _) [(1, ![a,b]),(-1, ![b,a])] : FreeAb (Fin 2 → P))
          (Quotient.mk (freeAbSetoid _) [(1, ![c,d]),(-1, ![d,c])] : FreeAb (Fin 2 → P))) → False) ?_ eq
    intro l hl
    have e := congrArg (fun n : Int => (n : ZMod 2)) (Quotient.exact hl ())
    have hz : (evalChain (listExtend phi (listExtend (barBoundaryList 2) l)) () : ZMod 2) = 0 := by
      clear hl e
      induction l with
      | nil => rfl
      | cons p l ih =>
        obtain ⟨k,t⟩ := p
        obtain ⟨x,y,z, rfl⟩ : ∃ x y z, t = ![x,y,z] :=
          ⟨t 0,t 1,t 2,by funext i; fin_cases i <;> rfl⟩
        have hd : barBoundaryList 2 ![x,y,z] =
            [(-1, ![x,y]),(1, ![x,y*z]),(-1, ![x*y,z]),(1, ![y,z])] := by
          simp only [barBoundaryList, barBoundaryList.go, List.cons.injEq, Prod.mk.injEq]
          repeat' first | constructor | rfl | funext i; fin_cases i <;> rfl
        simp only [listExtend, hd, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        simp [phi, listExtend, evalChain] at ih ⊢
        linear_combination (norm := ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]) (k : ZMod 2) * hf x y z + ih
    rw [hz] at e
    apply h
    change 0 = (evalChain (listExtend phi [(1, ![a,b]),(-1, ![b,a]),(-1, ![c,d]),(1, ![d,c])]) () : ZMod 2) at e
    simp [listExtend, phi, evalChain] at e
    linear_combination (norm := ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]) -e
  classical
  suffices base : ∃ (D : Type) (_ : Group D), commutator D = ⊤ ∧
      ∃ (a b : D) (f : D → D → ZMod 2), a*b=b*a ∧ a*a=1 ∧ f a b ≠ f b a ∧
      ∀ x y z, -f x y + f x (y*z) - f (x*y) z + f y z = 0 by
    obtain ⟨D, di, hp, a,b,f,hc,ha,hn,hf⟩ := base
    let C := Multiplicative (Fin 3)
    let G := RegularWreathProduct D C
    let K : Subgroup' (RegularWreathProduct D C) := {
      mem := fun x => x.right = 1
      one_mem := rfl
      mul_mem := by intro x y hx hy; simp [hx, hy]
      inv_mem := by intro x hx; simp [hx] }
    let j : (C → D) →* (RegularWreathProduct D C) := {
      toFun := fun u => ⟨u,1⟩
      map_one' := rfl
      map_mul' := by intro u v; apply RegularWreathProduct.ext <;> simp }
    have jk (x : (RegularWreathProduct D C)) (hx : K.mem x) : j x.left = x :=
      RegularWreathProduct.ext rfl (Eq.symm hx)
    have pk : IsPerfect K := by
      intro x hx
      rw [← jk x hx]
      have ht : commutator (C → D) = ⊤ := by
        have h := Subgroup.commutator_pi_pi_of_finite (Gs := fun _ : C => D)
          (fun _ => ⊤) (fun _ => ⊤)
        simp only [← commutator_def, hp, Subgroup.pi_top] at h
        exact h
      have hm : x.left ∈ Subgroup.closure (commutatorSet (C → D)) := by
        rw [← commutator_eq_closure, ht]; trivial
      generalize x.left = v at hm ⊢
      induction hm using Subgroup.closure_induction with
      | mem u hu =>
        obtain ⟨p,q,rfl⟩ := hu
        rw [map_commutatorElement]
        exact GenClosure.of ⟨j p,j q,rfl,rfl,rfl⟩
      | one => rw [map_one]; exact (derivedSubgroup K).one_mem
      | mul p q _ _ h1 h2 => rw [map_mul]; exact (derivedSubgroup K).mul_mem h1 h2
      | inv p _ h1 => rw [map_inv]; exact (derivedSubgroup K).inv_mem h1
    have kin (x : (RegularWreathProduct D C)) (hx : K.mem x) : (perfectRadical (RegularWreathProduct D C)).mem x :=
      GenClosure.of ⟨K,pk,hx⟩
    have kout (x : (RegularWreathProduct D C)) (hx : (perfectRadical (RegularWreathProduct D C)).mem x) : x.right = 1 := by
      change GenClosure _ x at hx
      induction hx with
      | of h =>
        obtain ⟨L,hL,hx⟩ := h
        have hh := hL _ hx
        change GenClosure (fun z : (RegularWreathProduct D C) => ∃ a b : (RegularWreathProduct D C), L.mem a ∧ L.mem b ∧ z = a*b*a⁻¹*b⁻¹) _ at hh
        clear hx
        induction hh with
        | of h => obtain ⟨a,b,_,_,rfl⟩ := h; simp [mul_right_comm]
        | one => rfl
        | mul _ _ h1 h2 => simp [h1,h2]
        | inv _ h1 => simp [h1]
      | one => rfl
      | mul _ _ h1 h2 => simp [h1,h2]
      | inv _ h1 => simp [h1]
    have hab : ∀ a b : QuillenPi1 (RegularWreathProduct D C), a*b=b*a := by
      intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y =>
          apply Quotient.sound
          apply kin
          change ((x*y)⁻¹*(y*x)).right = 1
          rw [RegularWreathProduct.mul_right,RegularWreathProduct.inv_right,RegularWreathProduct.mul_right,RegularWreathProduct.mul_right,mul_comm y.right,inv_mul_cancel]
    let P := SubgroupCarrier (perfectRadical (RegularWreathProduct D C))
    let e : P → D := fun p => p.val.left 1
    have em (p q : P) : e (p*q) = e p * e q := by
      change (p.val*q.val).left 1 = _
      simp [kout p.val p.property,e]
    let t := Multiplicative.ofAdd (1 : Fin 3)
    let g : (RegularWreathProduct D C) := ⟨1,t⟩
    let r : Fin 3 → D → P := fun i x =>
      ⟨j (fun k => if k = Multiplicative.ofAdd i then x else 1), kin _ rfl⟩
    have rm (i : Fin 3) (x y : D) : r i x * r i y = r i (x*y) := by
      apply Subtype.ext
      change (r i x).val * (r i y).val = (r i (x*y)).val
      simp only [r, ← map_mul]
      congr 1
      funext k
      simp only [Pi.mul_apply]
      split <;> simp
    have rc (i : Fin 3) (x : D) : conjOnPerfectRadical g (r i x) = r (i+1) x := by
      apply Subtype.ext
      change g * (r i x).val * g⁻¹ = _
      apply RegularWreathProduct.ext
      · funext k
        simp [r,g,j,inv_mul_eq_iff_eq_mul, t, show Multiplicative.ofAdd (i+1) = t * Multiplicative.ofAdd i by change i+1 = 1+i; exact add_comm _ _]
      · simp [r,g,j]
    have aux (i : Fin 3) := pairCycle P (r i a) (r i b) (by rw [rm,hc,rm]) (by
      rw [rm,ha]
      apply Subtype.ext
      simp [r,j]; rfl)
    choose u hu ht using aux
    refine ⟨(RegularWreathProduct D C), inferInstance, hab, g, fun i => Quotient.mk (homologySetoid P 2) (u i), ?_, ht, ?_⟩
    · apply separate P (fun x y => f (e x) (e y)) (by intro x y z; simp only [em]; apply hf)
        _ _ _ _ _ _ _ (hu 0) (hu 1)
      simp [e,r,j,show (1:C) ≠ Multiplicative.ofAdd (1:Fin 3) by decide,sub_eq_zero,hn]
    · intro i
      apply congrArg (Quotient.mk (homologySetoid P 2))
      apply Subtype.ext
      change barChainMap (conjOnPerfectRadical g) 2 (u i).val = (u (i+1)).val
      rw [hu, hu]
      have hmap (x y : D) : (fun k => conjOnPerfectRadical g (![r i x,r i y] k)) =
          ![r (i+1) x,r (i+1) y] := by funext k; fin_cases k <;> exact rc i _
      change Quotient.mk (freeAbSetoid _) [(1,fun k => conjOnPerfectRadical g (![r i a,r i b] k)),
        (-1,fun k => conjOnPerfectRadical g (![r i b,r i a] k))] = _
      rw [hmap,hmap]
  suffices cover : ∃ (S : Type) (_ : Group S), commutator S = ⊤ ∧
      ∃ (z A B : S), z ≠ 1 ∧ z*z=1 ∧ (∀ x, x*z=z*x) ∧ A*A=z ∧ A*B=z*(B*A) by
    obtain ⟨S,si,hp,z,A,B,hz,hzz,hcen,ha,hb⟩ := cover
    let N : Subgroup S := {
      carrier := {x | x=1 ∨ x=z}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro x y (rfl|rfl) (rfl|rfl) <;> simp [hzz]
      inv_mem' := by
        rintro x (rfl|rfl) <;> simp [inv_eq_of_mul_eq_one_right hzz] }
    letI : N.Normal := ⟨by
      rintro x (rfl|rfl) y
      · exact Or.inl (by simp)
      · exact Or.inr (by rw [hcen, mul_assoc,mul_inv_cancel,mul_one])⟩
    let q := QuotientGroup.mk' N
    have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
    have qz : q z = 1 := QuotientGroup.eq_one_iff _ |>.mpr (Or.inr rfl)
    have perf : commutator (S ⧸ N) = ⊤ := by
      have hh := Subgroup.map_commutator (⊤ : Subgroup S) ⊤ q
      rw [← commutator_def,hp,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr sur] at hh
      exact hh.symm
    let s := Function.surjInv sur
    have qs (x : S ⧸ N) : q (s x) = x := Function.surjInv_eq sur x
    let Z := fun i : ZMod 2 => if i = 0 then (1:S) else z
    have zi : Function.Injective Z := by
      intro i j
      have cases2 : ∀ i : ZMod 2, i=0 ∨ i=1 := by decide
      rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;> simp [Z,hz,Ne.symm hz]
    have zm (i j : ZMod 2) : Z (i+j) = Z i * Z j := by
      have two : (1:ZMod 2)+1=0 := by decide
      have cases2 : ∀ i : ZMod 2, i=0 ∨ i=1 := by decide
      rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;> simp [Z,two,hzz]
    have zc (x : S) (i : ZMod 2) : x * Z i = Z i * x := by
      unfold Z; split <;> simp [hcen]
    have lift (x y : S) (he : q x = q y) : ∃ i, x = Z i * y := by
      have hm : x*y⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
        change q (x*y⁻¹) = 1
        rw [map_mul,map_inv,he,mul_inv_cancel])
      rcases (show x*y⁻¹=1 ∨ x*y⁻¹=z from hm) with h|h
      · exact ⟨0,by simp [Z,mul_inv_eq_one.mp h]⟩
      · exact ⟨1,by simp [Z, (mul_inv_eq_iff_eq_mul.mp h)]⟩
    have ex (x y : S ⧸ N) := lift (s x * s y) (s (x*y)) (by rw [map_mul,qs,qs,qs])
    choose f hf using ex
    have hc : q A * q B = q B * q A := by rw [← map_mul,hb,map_mul,qz,one_mul,map_mul]
    refine ⟨S ⧸ N, inferInstance, perf, q A,q B,f,hc,by rw [← map_mul,ha,qz],?_,?_⟩
    · intro he
      have hab : s (q A) * s (q B) = s (q B) * s (q A) := by rw [hf,hf,he,hc]
      obtain ⟨i,hi⟩ := lift (s (q A)) A (qs _)
      obtain ⟨j,hj⟩ := lift (s (q B)) B (qs _)
      rw [hi,hj,mul_assoc,← mul_assoc A,zc A,mul_assoc (Z j) A,mul_assoc (Z j) B,
        ← mul_assoc B,zc B,mul_assoc (Z i) B,← mul_assoc,← mul_assoc (Z j),← zm,← zm,add_comm i] at hab
      exact hz (mul_right_cancel ((hb.symm.trans (mul_left_cancel hab)).trans (one_mul _).symm))
    · intro x y w
      have h := mul_assoc (s x) (s y) (s w)
      rw [hf,hf, mul_assoc, hf, ← mul_assoc (s x), zc, mul_assoc (Z (f y w)), hf,
        ← mul_assoc,← mul_assoc (Z (f y w)),← zm,← zm,mul_assoc x] at h
      have he := zi (mul_right_cancel h)
      linear_combination -he
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Fact (Even (Fintype.card (Fin 2))) := ⟨by simp⟩
  let A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
    ⟨!![0,1;-1,0], by simp [Matrix.det_fin_two] <;> decide⟩
  let B : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
    ⟨!![2,0;0,3], by simp [Matrix.det_fin_two] <;> decide⟩
  refine ⟨Matrix.SpecialLinearGroup (Fin 2) (ZMod 5),inferInstance,
    Matrix.SL2.commutator_eq_top (a := (2 : ZMod 5)) (by decide) (by decide),-1,A,B,?_,?_,?_,?_,?_⟩
  · intro he
    have hh := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) => x.val 0 0) he
    change (-1 : ZMod 5) = 1 at hh
    exact (by decide : (-1 : ZMod 5) ≠ 1) hh
  · simp
  · intro x; simp
  · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [A,B, Matrix.mul_apply, Fin.sum_univ_two] <;> decide
  · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [A,B, Matrix.mul_apply, Fin.sum_univ_two] <;> decide
