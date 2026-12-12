import OMAStatements.S_mo_231796
import Mathlib

-- Problem: mo-231796
-- Upstream: https://mathoverflow.net/questions/231796
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_231796
open OMA.S_mo_231796

def family (p : ℕ × Bool) : LimC := by
  refine ⟨fun J => ⟨(p.1, if p.1 ∈ J then p.2 else false), fun hn => by simp [hn]⟩, ?_⟩
  intro J K h
  apply Subtype.ext
  by_cases hn : p.1 ∈ J
  · simp [transition, hn, h hn]
  · simp [transition, hn]

def index (x : LimC) := (x.1 ∅).1.1

lemma common (x : LimC) (J : Finset ℕ) : (x.1 J).1.1 = index x :=
  congrArg (fun y : C ∅ => y.1.1) (x.2 (Finset.empty_subset J))

def read (x : LimC) : ℕ × Bool := (index x, (x.1 {index x}).1.2)

lemma recover (x : LimC) : family (read x) = x := by
  apply Subtype.ext
  funext J
  apply Subtype.ext
  apply Prod.ext
  · exact (common x J).symm
  change (if index x ∈ J then (x.1 {index x}).1.2 else false) = (x.1 J).1.2
  split
  next hn =>
    have h : {index x} ⊆ J := Finset.singleton_subset_iff.mpr hn
    have he := congrArg (fun y : C {index x} => y.1.2) (x.2 h)
    simpa [transition, common] using he.symm
  next hn =>
    exact ((x.1 J).2 (by rw [common]; exact hn)).symm

lemma read_family (p : ℕ × Bool) : read (family p) = p := by
  simp [read, index, family]

end OMA.Aux_mo_231796

open OMA.Aux_mo_231796 OMA.S_mo_231796 in
theorem OMA.solution : type_of% @OMA.S_mo_231796.main := by
  refine ⟨⟨read, family, recover, read_family⟩, fun J x => common x J, ?_⟩
  rintro ⟨J, f, _, hf⟩
  obtain ⟨n, hn⟩ := J.finite_toSet.exists_notMem
  change n ∉ J at hn
  have he : limProj J (family (n, false)) = limProj J (family (n, true)) := by
    apply Subtype.ext
    simp [limProj, family, hn]
  have h := (hf (family (n, false))).symm.trans ((congrArg f he).trans (hf (family (n, true))))
  change read (family (n, false)) = read (family (n, true)) at h
  simp [read_family] at h
