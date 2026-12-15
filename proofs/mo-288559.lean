import OMAStatements.S_mo_288559
import Mathlib

-- Problem: mo-288559
-- Upstream: https://mathoverflow.net/questions/288559
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_288559
open OMA.S_mo_288559

lemma mapped {G H : AbGroup} (f : AbHom G H) (n : Nat) (a : G.carrier) :
    f.toFun (nsmul G n a) = nsmul H n (f.toFun a) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => rw [nsmul, f.map_add, ih, nsmul]

lemma distribute (G : AbGroup) (n : Nat) (a b : G.carrier) :
    nsmul G n (G.add a b) = G.add (nsmul G n a) (nsmul G n b) := by
  induction n with
  | zero => exact (G.zero_add G.zero).symm
  | succ n ih =>
    simp only [nsmul, ih, G.add_assoc]
    rw [← G.add_assoc b, G.add_comm b (nsmul G n a), G.add_assoc]

lemma sum (G : AbGroup) (m n : Nat) (a : G.carrier) :
    nsmul G (m + n) a = G.add (nsmul G m a) (nsmul G n a) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (G.zero_add _).symm
  | succ m ih => rw [Nat.succ_add, nsmul, ih, nsmul, G.add_assoc]

lemma descend (C : CoarseModuliPic) (N : Nat) (h : HasUniformStabBound C N)
    (L : C.PicStack.carrier) :
    ∃ a, C.pullback.toFun a = nsmul C.PicStack N L := by
  apply (C.descent_iff _).mpr
  intro x
  rw [mapped]
  exact h.2 x _

lemma iso (C : CoarseModuliPic) (N : Nat) (h : HasUniformStabBound C N) :
    IsRationalIso C.pullback := by
  constructor
  · intro a ha
    have e := C.pullback_injective a C.PicM.zero (ha.trans C.pullback.map_zero.symm)
    exact ⟨1, Nat.zero_lt_one, (C.PicM.add_zero a).trans e⟩
  · intro b
    exact ⟨N, h.1, descend C N h b⟩

lemma valMul (m : Nat) (hm : 0 < m) (n : Nat) (a : Fin m) :
    (nsmul (cyclicAbGroup m hm) n a : Fin m).val = (n * a.val) % m := by
  induction n with
  | zero => change 0 = (0 * a.val) % m; simp
  | succ n ih =>
    change (a.val + (nsmul (cyclicAbGroup m hm) n a : Fin m).val) % m = _
    rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

lemma bound : HasUniformStabBound m11Pic 12 := by
  refine ⟨by decide, ?_⟩
  have aux (m : Nat) (hm : 0 < m) (hd : m ∣ 12) (a : Fin m) :
      nsmul (cyclicAbGroup m hm) 12 a = (cyclicAbGroup m hm).zero := by
    apply Fin.ext
    exact (valMul m hm 12 a).trans (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_mul_right 12 a.val)))
  intro x
  cases x
  · exact aux 6 (by decide) (by decide)
  · exact aux 4 (by decide) (by decide)

end OMA.Aux_mo_288559

open OMA.S_mo_288559 OMA.Aux_mo_288559

theorem OMA.solution : type_of% @OMA.S_mo_288559.main := by
  refine ⟨?_, ?_, ⟨?_, descend m11Pic 12 bound hodgeClassM11, iso m11Pic 12 bound⟩, ?_⟩
  · intro C N h L
    obtain ⟨a, ha⟩ := descend C N h L
    exact ⟨a, ha, fun b hb => C.pullback_injective b a (hb.trans ha.symm)⟩
  · intro C N h
    refine ⟨iso C N h, ?_⟩
    intro a b x y ha hb
    rw [C.pullback.map_add, ha, hb, distribute]
  · rintro k hk hlt ⟨a, ha⟩
    have e : 0 = (k * 1) % 12 :=
      (congrArg (fun z : Fin 12 => z.val) ha).trans (valMul 12 (by decide) k ⟨1, by decide⟩)
    rw [Nat.mul_one, Nat.mod_eq_of_lt hlt] at e
    exact (Nat.ne_of_gt hk) e.symm
  · intro C S N a L h k
    have e : C.pullback.toFun (nsmul C.PicM k a) = nsmul C.PicStack (k * N) L := by
      induction k with
      | zero => rw [Nat.zero_mul]; exact C.pullback.map_zero
      | succ k ih =>
        rw [nsmul, C.pullback.map_add, h, ih, Nat.succ_mul, Nat.add_comm, sum]
    refine ⟨e, ?_⟩
    rw [← e]
    exact ⟨S.secPullback _⟩
