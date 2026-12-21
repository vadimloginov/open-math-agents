import OMAStatements.S_mo_484134
-- mo-484134
-- 2026-12-21T04:42:41Z
-- 1f940a5b33be6dd8bee1a574ea86a3c477920318
-- Model: GPT-6
open OMA.S_mo_484134
open CategoryTheory Opposite
open scoped ENNReal Matrix.Norms.L2Operator
theorem OMA.solution : type_of% @OMA.S_mo_484134.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A D E _ _ _ _ _ _ f g hf hg U h
    rw [Set.image_comp]
    exact hg _ (hf _ h)
  · have point (I A : Type _) [CStarAlgebra A] [NormOneClass A] (U : Set (B I A)) :
        Detect U ↔ ∀ i : I, ∀ a : A, (∀ b ∈ U, a * b i = 0) → a = 0 := by
      constructor
      · intro h i a ha
        let x : B I A := ⟨fun j => if j = i then a else 0, memℓp_infty_iff.mpr
          ⟨‖a‖, by rintro _ ⟨j,rfl⟩; dsimp only; split <;> simp⟩⟩
        have e : x = 0 := by
          apply h
          intro b hb
          apply lp.ext
          funext j
          change (if j = i then a else 0) * b j = 0
          split
          · subst j; exact ha b hb
          · exact zero_mul _
        have t := congrArg (fun z : B I A => z i) e
        change (if i = i then a else 0) = 0 at t
        simpa using t
      · intro h x hx
        apply lp.ext
        funext i
        exact h i (x i) fun b hb => congrArg (fun z : B I A => z i) (hx b hb)
    have pt (I A : Type _) [CStarAlgebra A] [NormOneClass A] (U : Set (B I A)) :
        Detect U ↔ ∀ i : I, ∀ a : A, (∀ b ∈ U, a * b i = 0) → a = 0 := by
      constructor
      · intro h i a ha
        let x : B I A := ⟨fun j => if j = i then a else 0, memℓp_infty_iff.mpr
          ⟨‖a‖, by rintro _ ⟨j,rfl⟩; dsimp only; split <;> simp⟩⟩
        have e : x = 0 := by
          apply h
          intro b hb
          apply lp.ext
          funext j
          change (if j = i then a else 0) * b j = 0
          split
          · subst j; exact ha b hb
          · exact zero_mul _
        have t := congrArg (fun z : B I A => z i) e
        change (if i = i then a else 0) = 0 at t
        simpa using t
      · intro h x hx
        apply lp.ext
        funext i
        exact h i (x i) fun b hb => congrArg (fun z : B I A => z i) (hx b hb)
    have pull (I J A : Type _) [CStarAlgebra A] [NormOneClass A] (f : I → J) :
        Normal (pb (A := A) f) := by
      intro U h
      apply (point I A _).mpr
      intro i a ha
      exact (pt J A U).mp h (f i) a fun b hb => ha _ ⟨b,hb,rfl⟩
    exact pull
  · have point (I A : Type _) [CStarAlgebra A] [NormOneClass A] (U : Set (B I A)) :
        Detect U ↔ ∀ i : I, ∀ a : A, (∀ b ∈ U, a * b i = 0) → a = 0 := by
      constructor
      · intro h i a ha
        let x : B I A := ⟨fun j => if j = i then a else 0, memℓp_infty_iff.mpr
          ⟨‖a‖, by rintro _ ⟨j,rfl⟩; dsimp only; split <;> simp⟩⟩
        have e : x = 0 := by
          apply h
          intro b hb
          apply lp.ext
          funext j
          change (if j = i then a else 0) * b j = 0
          split
          · subst j; exact ha b hb
          · exact zero_mul _
        have t := congrArg (fun z : B I A => z i) e
        change (if i = i then a else 0) = 0 at t
        simpa using t
      · intro h x hx
        apply lp.ext
        funext i
        exact h i (x i) fun b hb => congrArg (fun z : B I A => z i) (hx b hb)
    have pt (I A : Type _) [CStarAlgebra A] [NormOneClass A] (U : Set (B I A)) :
        Detect U ↔ ∀ i : I, ∀ a : A, (∀ b ∈ U, a * b i = 0) → a = 0 := by
      constructor
      · intro h i a ha
        let x : B I A := ⟨fun j => if j = i then a else 0, memℓp_infty_iff.mpr
          ⟨‖a‖, by rintro _ ⟨j,rfl⟩; dsimp only; split <;> simp⟩⟩
        have e : x = 0 := by
          apply h
          intro b hb
          apply lp.ext
          funext j
          change (if j = i then a else 0) * b j = 0
          split
          · subst j; exact ha b hb
          · exact zero_mul _
        have t := congrArg (fun z : B I A => z i) e
        change (if i = i then a else 0) = 0 at t
        simpa using t
      · intro h x hx
        apply lp.ext
        funext i
        exact h i (x i) fun b hb => congrArg (fun z : B I A => z i) (hx b hb)
    have pull (I J A : Type _) [CStarAlgebra A] [NormOneClass A] (f : I → J) :
        Normal (pb (A := A) f) := by
      intro U h
      apply (point I A _).mpr
      intro i a ha
      exact (pt J A U).mp h (f i) a fun b hb => ha _ ⟨b,hb,rfl⟩
    have char (I J : Type _) (F : Z J →⋆ₐ[ℂ] Z I) :
        Normal F ↔ ∃! f : I → J, F = pb f := by
      constructor
      · intro h
        let d (j : J) : Z J := ⟨fun k => if k = j then 1 else 0, memℓp_infty_iff.mpr
          ⟨1, by rintro _ ⟨k,rfl⟩; dsimp only; split <;> simp⟩⟩
        have hd : Detect (Set.range d) := by
          apply (pt J ℂ _).mpr
          intro j a ha
          have t := ha (d j) ⟨j,rfl⟩
          change a * (if j = j then 1 else 0) = 0 at t
          simpa using t
        have ex (i : I) : ∃ j, F (d j) i ≠ 0 := by
          by_contra! hh
          apply one_ne_zero (α := ℂ)
          apply (point I ℂ _).mp (h _ hd) i
          rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
          rw [one_mul, hh]
        choose f hf using ex
        refine ⟨f, ?_, ?_⟩
        · ext b : 1
          apply lp.ext
          funext i
          have e : b * d (f i) = b (f i) • d (f i) := by
            apply lp.ext
            funext k
            change b k * (if k = f i then 1 else 0) = b (f i) * (if k = f i then 1 else 0)
            split
            · subst k; rfl
            · simp
          have t := congrArg F e
          rw [map_mul, map_smul] at t
          exact mul_right_cancel₀ (hf i) (congrArg (fun z : Z I => z i) t)
        · intro g eg
          funext i
          by_contra ne
          apply hf i
          rw [eg]
          change (if g i = f i then (1 : ℂ) else 0) = 0
          exact if_neg ne
      · rintro ⟨f,rfl,_⟩
        exact pull I J ℂ f
    exact char
  · have point (I A : Type _) [CStarAlgebra A] [NormOneClass A] (U : Set (B I A)) :
        Detect U ↔ ∀ i : I, ∀ a : A, (∀ b ∈ U, a * b i = 0) → a = 0 := by
      constructor
      · intro h i a ha
        let x : B I A := ⟨fun j => if j = i then a else 0, memℓp_infty_iff.mpr
          ⟨‖a‖, by rintro _ ⟨j,rfl⟩; dsimp only; split <;> simp⟩⟩
        have e : x = 0 := by
          apply h
          intro b hb
          apply lp.ext
          funext j
          change (if j = i then a else 0) * b j = 0
          split
          · subst j; exact ha b hb
          · exact zero_mul _
        have t := congrArg (fun z : B I A => z i) e
        change (if i = i then a else 0) = 0 at t
        simpa using t
      · intro h x hx
        apply lp.ext
        funext i
        exact h i (x i) fun b hb => congrArg (fun z : B I A => z i) (hx b hb)
    have pt (I A : Type _) [CStarAlgebra A] [NormOneClass A] (U : Set (B I A)) :
        Detect U ↔ ∀ i : I, ∀ a : A, (∀ b ∈ U, a * b i = 0) → a = 0 := by
      constructor
      · intro h i a ha
        let x : B I A := ⟨fun j => if j = i then a else 0, memℓp_infty_iff.mpr
          ⟨‖a‖, by rintro _ ⟨j,rfl⟩; dsimp only; split <;> simp⟩⟩
        have e : x = 0 := by
          apply h
          intro b hb
          apply lp.ext
          funext j
          change (if j = i then a else 0) * b j = 0
          split
          · subst j; exact ha b hb
          · exact zero_mul _
        have t := congrArg (fun z : B I A => z i) e
        change (if i = i then a else 0) = 0 at t
        simpa using t
      · intro h x hx
        apply lp.ext
        funext i
        exact h i (x i) fun b hb => congrArg (fun z : B I A => z i) (hx b hb)
    have pull (I J A : Type _) [CStarAlgebra A] [NormOneClass A] (f : I → J) :
        Normal (pb (A := A) f) := by
      intro U h
      apply (point I A _).mpr
      intro i a ha
      exact (pt J A U).mp h (f i) a fun b hb => ha _ ⟨b,hb,rfl⟩
    have char (I J : Type _) (F : Z J →⋆ₐ[ℂ] Z I) :
        Normal F ↔ ∃! f : I → J, F = pb f := by
      constructor
      · intro h
        let d (j : J) : Z J := ⟨fun k => if k = j then 1 else 0, memℓp_infty_iff.mpr
          ⟨1, by rintro _ ⟨k,rfl⟩; dsimp only; split <;> simp⟩⟩
        have hd : Detect (Set.range d) := by
          apply (pt J ℂ _).mpr
          intro j a ha
          have t := ha (d j) ⟨j,rfl⟩
          change a * (if j = j then 1 else 0) = 0 at t
          simpa using t
        have ex (i : I) : ∃ j, F (d j) i ≠ 0 := by
          by_contra! hh
          apply one_ne_zero (α := ℂ)
          apply (point I ℂ _).mp (h _ hd) i
          rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
          rw [one_mul, hh]
        choose f hf using ex
        refine ⟨f, ?_, ?_⟩
        · ext b : 1
          apply lp.ext
          funext i
          have e : b * d (f i) = b (f i) • d (f i) := by
            apply lp.ext
            funext k
            change b k * (if k = f i then 1 else 0) = b (f i) * (if k = f i then 1 else 0)
            split
            · subst k; rfl
            · simp
          have t := congrArg F e
          rw [map_mul, map_smul] at t
          exact mul_right_cancel₀ (hf i) (congrArg (fun z : Z I => z i) t)
        · intro g eg
          funext i
          by_contra ne
          apply hf i
          rw [eg]
          change (if g i = f i then (1 : ℂ) else 0) = 0
          exact if_neg ne
      · rintro ⟨f,rfl,_⟩
        exact pull I J ℂ f
    intro X Y F
    constructor
    · rintro ⟨hn,hc⟩
      have ex := fun S => (char _ _ (F S)).mp (hn S)
      choose f hf hu using fun S => show ∃ f, _ ∧ ∀ g, _ → g = f from ex S
      have nat (S T : CompHaus) (i : S ⟶ T) (x : Sec X T) :
          Y.obj.map i.op (f T x) = f S (X.obj.map i.op x) := by
        let j := f S (X.obj.map i.op x)
        let d : Z (Sec Y S) := ⟨fun k => if k = j then 1 else 0, memℓp_infty_iff.mpr
          ⟨1, by rintro _ ⟨k,rfl⟩; dsimp only; split <;> simp⟩⟩
        have e := hc S T i d
        rw [hf T, hf S] at e
        have t := congrArg (fun z : Z (Sec X T) => z x) e
        change (if Y.obj.map i.op (f T x) = j then (1 : ℂ) else 0) = (if j = j then 1 else 0) at t
        by_contra ne
        simp [show Y.obj.map i.op (f T x) ≠ j from ne] at t
      let g : X ⟶ Y := ⟨{
        app := fun S => TypeCat.ofHom (f S.unop)
        naturality := by
          intro S T i
          ext x
          exact (nat _ _ i.unop x).symm }⟩
      refine ⟨g, hf, ?_⟩
      intro k hk
      ext S x
      exact congrFun (hu S.unop _ (hk S.unop)) x
    · rintro ⟨g,hg,_⟩
      constructor
      · intro S
        rw [hg]
        exact pull _ _ ℂ _
      · intro S T i b
        rw [hg, hg]
        apply lp.ext
        funext x
        exact congrArg (fun z => b z) (ConcreteCategory.congr_hom (g.hom.naturality i.op) x).symm
  · rintro I ⟨i⟩
    let c (a : Mat) : B I Mat := ⟨fun _ => a, memℓp_infty_iff.mpr
      ⟨‖a‖, by rintro _ ⟨j,rfl⟩; exact le_rfl⟩⟩
    let a : Mat := !![1,0;0,0]
    let b : Mat := !![0,1;0,0]
    refine ⟨c a,c b,fun h => ?_⟩
    have e := congrArg (fun z : B I Mat => z i 0 1) h
    change (a*b) 0 1 = (b*a) 0 1 at e
    simp [a,b,Matrix.mul_apply,Fin.sum_univ_two] at e
