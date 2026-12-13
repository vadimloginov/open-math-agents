import OMAStatements.S_mo_362827
import Mathlib

-- Problem: mo-362827
-- Upstream: https://mathoverflow.net/questions/362827
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_362827 in
theorem OMA.solution : type_of% @OMA.S_mo_362827.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A D
    have cmext : ∀ (a b : CochainMap D.Ω D.Ω), a.f = b.f → a = b := by
      intro a b h
      cases a
      cases b
      congr
    have fac : ∃ (π₀ : CochainMap D.Ω (degZeroComplex A (D.Ω.obj 0)))
        (ιF : CochainMap (degZeroComplex A (D.Ω.obj 0)) D.Ω),
        CochainMap.comp ιF π₀ = D.F := by
      refine ⟨⟨fun n => match n with
          | 0 => A.id (D.Ω.obj 0)
          | m + 1 => A.zero (D.Ω.obj (m + 1)) A.zeroObj,
        fun n => (A.hom_to_zeroObj _).trans (A.hom_to_zeroObj _).symm⟩,
        ⟨fun n => match n with
          | 0 => D.F.f 0
          | m + 1 => A.zero A.zeroObj (D.Ω.obj (m + 1)),
        fun n => match n with
          | 0 => ((D.F.comm 0).trans ((congrArg (fun g => A.comp g (D.Ω.d 0))
              (D.F_pos_zero 0)).trans (A.zero_comp _))).trans (A.zero_comp _).symm
          | m + 1 => (A.hom_from_zeroObj _).trans (A.hom_from_zeroObj _).symm⟩, ?_⟩
      apply cmext
      funext n
      cases n with
      | zero => exact A.comp_id _
      | succ m => exact (A.zero_comp _).trans (D.F_pos_zero m).symm
    obtain ⟨π₀, ιF, hfac⟩ := fac
    refine ⟨⟨π₀, ιF, hfac⟩, ?_⟩
    intro HH n
    have e1 : A.comp (HH.map n ιF) (HH.map n π₀) = HH.map n D.F :=
      (HH.map_comp n ιF π₀).symm.trans (congrArg (HH.map n) hfac)
    refine ⟨⟨HH.map n π₀, HH.map n ιF, e1⟩, ?_⟩
    intro hz
    calc HH.map n D.F = A.comp (HH.map n ιF) (HH.map n π₀) := e1.symm
      _ = A.comp (A.comp (HH.map n ιF) (A.id _)) (HH.map n π₀) := by rw [A.comp_id]
      _ = A.comp (A.comp (HH.map n ιF) (A.zero _ _)) (HH.map n π₀) :=
          congrArg (fun g => A.comp (A.comp (HH.map n ιF) g) (HH.map n π₀)) hz
      _ = A.comp (A.zero _ _) (HH.map n π₀) := by rw [A.comp_zero]
      _ = A.zero _ _ := A.zero_comp _
  · intro k
    have hnz : k.neg k.zero = k.zero := (k.zero_add _).symm.trans (k.add_right_neg _)
    have npow_eq : ∀ x : k.Carrier, npow k k.p x = x := by
      intro x
      have key : ∀ n : Nat, npow k n x =
          Nat.rec (motive := fun _ => k.Carrier) k.one (fun _ acc => k.mul x acc) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg (k.mul x) ih
      exact (key k.p).trans (k.frob_id x)
    have nsmul_eq : ∀ x : k.Carrier, nsmul k k.p x = k.zero := by
      intro x
      have key : ∀ n : Nat, nsmul k n x =
          Nat.rec (motive := fun _ => k.Carrier) k.zero (fun _ acc => k.add x acc) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg (k.add x) ih
      exact (key k.p).trans (k.char_p x)
    refine ⟨?_, ?_⟩
    · intro x
      have ext : ∀ a b : P1H0dR k, a.f₀ = b.f₀ → a.f₁ = b.f₁ → a = b := by
        intro a b h0 h1
        cases a
        cases b
        congr
      apply ext
      · funext n
        show (if n = 0 then npow k k.p (x.f₀ 0) else k.zero) = x.f₀ n
        by_cases hn : n = 0
        · rw [if_pos hn, hn]
          exact npow_eq _
        · rw [if_neg hn]
          have hc : n < 0 ∨ n > 0 := by omega
          rcases hc with h | h
          · exact (x.hf₀ n h).symm
          · exact ((x.glue n).trans (x.hf₁ n h)).symm
      · funext n
        show (if n = 0 then npow k k.p (x.f₁ 0) else k.zero) = x.f₁ n
        by_cases hn : n = 0
        · rw [if_pos hn, hn]
          exact npow_eq _
        · rw [if_neg hn]
          have hc : n < 0 ∨ n > 0 := by omega
          rcases hc with h | h
          · exact ((x.glue n).symm.trans (x.hf₀ n h)).symm
          · exact (x.hf₁ n h).symm
    · have resp : ∀ a b : LaurentPoly k, P1H2Rel k a b → a (-1) = b (-1) := by
        intro a b hab
        obtain ⟨c, hc⟩ := hab
        have h1 : dLaurent k c.h (-1) = k.zero := rfl
        have h2 : c.ω₁ (-1) = k.zero := c.hω₁ (-1) (Int.le_refl _)
        have h3 : c.ω₀ (-1) = k.zero := c.hω₀ (-1) (by omega)
        have hd : dTot1 k c (-1) = k.zero := by
          show k.add (dLaurent k c.h (-1)) (k.add (c.ω₁ (-1)) (k.neg (c.ω₀ (-1)))) = k.zero
          rw [h1, h2, h3, hnz, k.add_zero, k.add_zero]
        exact (hc (-1)).trans ((congrArg (k.add (b (-1))) hd).trans (k.add_zero _))
      refine ⟨fun _ => Quot.mk (P1H2Rel k) (fun _ => k.zero), ?_, fun _ => rfl, ?_⟩
      · intro η
        apply congrArg (Quot.mk (P1H2Rel k))
        funext m
        show k.zero = (if (m + 1) % (Int.ofNat k.p) = 0 then
          nsmul k k.p (npow k k.p (η ((m + 1) / (Int.ofNat k.p) - 1))) else k.zero)
        split
        · exact (nsmul_eq _).symm
        · rfl
      · refine ⟨Quot.mk (P1H2Rel k) (fun n => if n = -1 then k.one else k.zero), ?_⟩
        intro h
        have h2 := congrArg (Quot.lift (fun η : LaurentPoly k => η (-1)) resp) h
        have h3 : k.zero = (if (-1 : Int) = -1 then k.one else k.zero) := h2
        exact k.zero_ne_one (h3.trans (if_pos rfl))
  · exact ⟨{
      Carrier := Bool
      zero := false
      one := true
      add := fun a b => bne a b
      neg := fun a => a
      mul := fun a b => a && b
      zero_ne_one := by decide
      add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
      add_comm := by intro a b; cases a <;> cases b <;> rfl
      zero_add := by intro a; cases a <;> rfl
      add_zero := by intro a; cases a <;> rfl
      add_right_neg := by intro a; cases a <;> rfl
      p := 2
      p_pos := by decide
      char_p := by intro x; cases x <;> rfl
      frob_id := by intro x; cases x <;> rfl }⟩
