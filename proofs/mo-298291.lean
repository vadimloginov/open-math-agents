import OMAStatements.S_mo_298291
import Mathlib

-- Problem: mo-298291
-- Upstream: https://mathoverflow.net/questions/298291
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_298291
open OMA.S_mo_298291 IFormula

theorem det (M : ITTM) (i : Nat → Bool) (a : WOrd) (x y : Config)
    (h : RunsTo M i a x) (g : RunsTo M i a y) : x = y := by
  induction h generalizing y with
  | zero => cases g; rfl
  | succ h ih =>
    cases g with
    | succ g => rw [ih _ g]
  | @lim f cs x h s p t ih =>
    cases g with
    | @lim _ ds _ g u v w =>
      have e : cs = ds := funext fun n => ih n _ (g n)
      subst ds
      have et : x.tape = y.tape := by
        funext c
        exact Bool.eq_iff_iff.mpr ((t c).trans (w c).symm)
      cases x
      cases y
      simp_all only

def machine : ITTM :=
  ⟨fun q b => if q = 0 ∧ b = false then (0, false, .right) else (3, true, .left)⟩

def run (i : Nat → Bool) : Nat → Config
  | 0 => ⟨0, 0, i⟩
  | n+1 => step machine (run i n)

theorem scan (i : Nat → Bool) (n : Nat) (h : ∀ j < n, i j = false) :
    run i n = ⟨0, n, i⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih (fun j hj => h j (by omega))]
    simp [step, machine, h n (by omega)]
    funext c
    by_cases e : c = n
    · subst c; simp [h n (by omega)]
    · simp [e]

theorem back (i : Nat → Bool) (n : Nat) (h : (run i n).state = 3) (m : Nat) :
    (run i (n+m)).state = 3 ∧ (run i (n+m)).head = (run i n).head - m := by
  induction m with
  | zero => exact ⟨h, rfl⟩
  | succ m ih =>
    rw [← Nat.add_assoc, run]
    simp [step, machine, ih.1, ih.2, Nat.sub_sub]

theorem limitRun (i : Nat → Bool) :
    ∃ x, RunsTo machine i omegaOrd x ∧
      (x.tape 0 = true ↔ ∀ k, ∃ n, k ≤ n ∧ (run i n).tape 0 = true) := by
  classical
  refine ⟨⟨2, 0, fun c => decide (∀ k, ∃ n, k ≤ n ∧ (run i n).tape c = true)⟩,
    RunsTo.lim (cs := run i) ?_ rfl rfl (by simp), by simp⟩
  intro n
  induction n with
  | zero => exact .zero
  | succ n ih => exact .succ ih

theorem yes (i : Nat → Bool) (hi : ∃ k, i (k+1) = true) :
    ∃ x, RunsTo machine i omegaOrd x ∧ x.tape 0 = true := by
  obtain ⟨x, hx, ht⟩ := limitRun i
  refine ⟨x, hx, ht.mpr ?_⟩
  have E : ∃ n, i n = true := by
    obtain ⟨k,hk⟩ := hi
    exact ⟨_,hk⟩
  let j := Nat.find E
  have hj : i j = true := Nat.find_spec E
  have hs : (run i (j+1)).state = 3 := by
    rw [run, scan i j (fun a ha => Bool.eq_false_iff.mpr (Nat.find_min E ha))]
    simp [step, machine, hj]
  intro k
  let m := (run i (j+1)).head + k
  obtain ⟨s,p⟩ := back i _ hs m
  have z : (run i (j+1+m)).head = 0 := p.trans (Nat.sub_eq_zero_of_le (Nat.le_add_right _ _))
  refine ⟨j+1+m+1, by unfold m; omega, ?_⟩
  rw [run]
  simp [step, machine, s, z]

inductive D (P : IFormula → Prop) (G : List IFormula) : IFormula → Prop
  | base {a} : P a → D P G a
  | ipc {a} : IProv a → D P G a
  | hyp {a} : a ∈ G → D P G a
  | app {a b} : D P G (imp a b) → D P G a → D P G b

variable {P : IFormula → Prop} {G : List IFormula} {a b c : IFormula}

theorem top : D P (a :: G) a := .hyp (by simp)

theorem wk (h : D P G a) : D P (b :: G) a := by
  induction h with
  | base h => exact .base h
  | ipc h => exact .ipc h
  | hyp h => exact .hyp (List.mem_cons_of_mem _ h)
  | app _ _ f x => exact .app f x

theorem konst (h : D P G b) : D P G (imp a b) := .app (.ipc (.axK _ _)) h

theorem ded (h : D P (a :: G) b) : D P G (imp a b) := by
  induction h with
  | base h => exact konst (.base h)
  | ipc h => exact konst (.ipc h)
  | hyp h =>
    rcases List.mem_cons.mp h with e|e
    · rw [e]
      exact .app (.app (.ipc (.axS a (imp a a) a)) (.ipc (.axK _ _))) (.ipc (.axK _ _))
    · exact konst (.hyp e)
  | app _ _ f x => exact .app (.app (.ipc (.axS _ _ _)) f) x

theorem closeI (h : D IProv [] a) : IProv a := by
  induction h with
  | base h | ipc h => exact h
  | hyp h => simp at h
  | app _ _ f x => exact .mp f x

theorem closeC (h : D CProv [] a) : CProv a := by
  induction h with
  | base h => exact h
  | ipc h => exact .ofIProv h
  | hyp h => simp at h
  | app _ _ f x => exact .mp f x

theorem pairD (x : D P G a) (y : D P G b) : D P G (and a b) :=
  .app (.app (.ipc (.axAndI _ _)) x) y
theorem fstD (x : D P G (and a b)) : D P G a := .app (.ipc (.axAndEL _ _)) x
theorem sndD (x : D P G (and a b)) : D P G b := .app (.ipc (.axAndER _ _)) x
theorem nn (x : D P G a) : D P G (ineg (ineg a)) := ded (.app top (wk x))
theorem contra (f : D P G (imp a b)) (n : D P G (ineg b)) : D P G (ineg a) :=
  ded (.app (wk n) (.app (wk f) top))
theorem stableNeg (x : D P G (ineg (ineg (ineg a)))) : D P G (ineg a) :=
  ded (.app (wk x) (nn top))
theorem mapNN (f : D P G (imp a b)) (x : D P G (ineg (ineg a))) :
    D P G (ineg (ineg b)) := ded (.app (wk x) (contra (wk f) top))

theorem stable (a : IFormula) : IProv (imp (ineg (ineg (dnTrans a))) (dnTrans a)) := by
  induction a with
  | atom _ | or _ _ _ _ => exact closeI (ded (stableNeg top))
  | bot => exact closeI (ded (.app top (ded top)))
  | and a b ha hb =>
    exact closeI (ded (pairD (.app (.ipc ha) (mapNN (.ipc (.axAndEL _ _)) top))
      (.app (.ipc hb) (mapNN (.ipc (.axAndER _ _)) top))))
  | imp a b _ hb =>
    apply closeI
    rw [dnTrans]
    apply ded
    apply ded
    exact .app (.ipc hb) (mapNN (ded (.app top (wk top))) (wk top))

def alt (a b : IFormula) := ineg (and (ineg a) (ineg b))
theorem altL (x : D P G a) : D P G (alt a b) := ded (.app (fstD top) (wk x))
theorem altR (x : D P G b) : D P G (alt a b) := ded (.app (sndD top) (wk x))
theorem altE (f : D P G (imp a c)) (g : D P G (imp b c)) (x : D P G (alt a b)) :
    D P G (ineg (ineg c)) :=
  ded (.app (wk x) (pairD (contra (wk f) top) (contra (wk g) top)))

theorem translateI (h : IProv a) : IProv (dnTrans a) := by
  induction h with
  | axK _ _ => exact .axK _ _
  | axS _ _ _ => exact .axS _ _ _
  | axEFQ _ => exact .axEFQ _
  | axAndI _ _ => exact .axAndI _ _
  | axAndEL _ _ => exact .axAndEL _ _
  | axAndER _ _ => exact .axAndER _ _
  | axOrIL _ _ => exact closeI (ded (altL top))
  | axOrIR _ _ => exact closeI (ded (altR top))
  | axOrE a b c =>
    exact closeI (ded (ded (ded (.app (.ipc (stable c)) (altE (wk (wk top)) (wk top) top)))))
  | mp _ _ f x => exact .mp f x

theorem translateC (h : CProv a) : IProv (dnTrans a) := by
  induction h with
  | ofIProv h => exact translateI h
  | axDNE a => exact stable a
  | mp _ _ f x => exact .mp f x

theorem equivC (a : IFormula) : CProv (imp a (dnTrans a)) ∧ CProv (imp (dnTrans a) a) := by
  induction a with
  | atom p => exact ⟨closeC (ded (nn top)), .axDNE _⟩
  | bot => exact ⟨closeC (ded top), closeC (ded top)⟩
  | imp a b ha hb =>
    rw [dnTrans]
    exact ⟨closeC (ded (ded (.app (.base hb.1) (.app (wk top) (.app (.base ha.2) top))))),
      closeC (ded (ded (.app (.base hb.2) (.app (wk top) (.app (.base ha.1) top)))))⟩
  | and a b ha hb =>
    rw [dnTrans]
    exact ⟨closeC (ded (pairD (.app (.base ha.1) (fstD top)) (.app (.base hb.1) (sndD top)))),
      closeC (ded (pairD (.app (.base ha.2) (fstD top)) (.app (.base hb.2) (sndD top))))⟩
  | or a b ha hb =>
    constructor
    · exact .mp (.mp (.ofIProv (.axOrE a b _)) (closeC (ded (altL (.app (.base ha.1) top)))))
        (closeC (ded (altR (.app (.base hb.1) top))))
    · exact closeC (ded (.app (.base (.axDNE _)) (altE
        (ded (.app (.ipc (.axOrIL _ _)) (.app (.base ha.2) top)))
        (ded (.app (.ipc (.axOrIR _ _)) (.app (.base hb.2) top))) top)))

theorem lemNN (a : IFormula) : IProv (ineg (ineg (or a (ineg a)))) := by
  apply closeI
  apply ded
  have n : D IProv [ineg (or a (ineg a))] (ineg a) := contra (.ipc (.axOrIL _ _)) top
  exact .app top (.app (.ipc (.axOrIR _ _)) n)

end OMA.Aux_mo_298291

open OMA.S_mo_298291 OMA.Aux_mo_298291

theorem OMA.solution : type_of% @OMA.S_mo_298291.main := by
  refine ⟨det, ⟨machine, ?_, fun i _ h => yes i h⟩, ?_, equivC, ?_, lemNN⟩
  · intro i h0 h
    obtain ⟨x, hx, ht⟩ := limitRun i
    refine ⟨x, hx, Bool.eq_false_iff.mpr fun e => ?_⟩
    obtain ⟨n, _, hn⟩ := ht.mp e 0
    have H : ∀ j < n, i j = false := by
      intro j _
      cases j with
      | zero => exact h0
      | succ j => exact h j
    rw [scan i n H] at hn
    simp [h0] at hn
  · rintro φ diag ct ⟨h, dec⟩
    obtain ⟨d, hd⟩ := diag h (ct h)
    have E := dec d
    simp only [hd] at E
    by_cases e : h d = 0 <;> simp [e] at E
  · intro a
    exact ⟨translateC, fun h => .mp (equivC a).2 (.ofIProv h)⟩
