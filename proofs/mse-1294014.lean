import OMAStatements.S_mse_1294014
import Mathlib

-- Problem: mse-1294014
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mse_1294014
open OMA.S_mse_1294014 FirstOrder FirstOrder.Language Cardinal
open scoped FirstOrder

abbrev interp (p : Prop) : setLanguage.Structure ℕ where
  funMap := fun {_} e => Empty.elim e
  RelMap := fun {_} _ _ => p

noncomputable def test : setLanguage.Sentence :=
  Formula.iExs Unit (Relations.formula₂ (L := setLanguage) ⟨rfl⟩
    (.var (.inr ())) (.var (.inr ())))

lemma testIff (p : Prop) : let _ := interp p; ℕ ⊨ test ↔ p := by
  intro inst
  rw [test, Sentence.Realize, Formula.realize_iExs]
  exact ⟨fun ⟨_, hw⟩ => hw, fun hp => ⟨fun _ => 0, hp⟩⟩

variable {M : Type} [setLanguage.Structure M]

lemma distinct {α : Type} {k : ℕ} (f : Fin k → α) (v : α → M) :
    (distinctVars f).Realize v ↔ Function.Injective (v ∘ f) := by
  simp only [distinctVars, Formula.realize_iInf, Formula.realize_not, varEq,
    Formula.realize_equal, Term.realize_var]
  exact ⟨fun h i j e => by_contra fun ne => h ⟨(i,j), ne⟩ e,
    fun h ij e => ij.property (h e)⟩

lemma size {k l : ℕ} (h : (k : Cardinal) ≤ #M) :
    M ⊨ sameSize k l ↔ k = l := by
  rw [sameSize, Sentence.Realize, Formula.realize_iExs]
  simp only [Formula.realize_inf, distinct, coveredVars, Formula.realize_iInf,
    Formula.realize_iSup, varEq, Formula.realize_equal, Term.realize_var,
    Function.comp_apply, Sum.elim_inr]
  constructor
  · rintro ⟨v, ⟨hf,hg⟩, hfg,hgf⟩
    have e : Set.range (fun i => v (.inl i)) = Set.range (fun j => v (.inr j)) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨j,hj⟩ := hfg i
        exact ⟨j,hj.symm⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨i,hi⟩ := hgf j
        exact ⟨i,hi.symm⟩
    have c := congrArg (fun s : Set M => #s) e
    rw [mk_range_eq (fun i => v (.inl i)) hf, mk_range_eq (fun j => v (.inr j)) hg, mk_fin, mk_fin] at c
    exact_mod_cast c
  · rintro rfl
    rw [← mk_fin] at h
    obtain ⟨f⟩ := h
    exact ⟨Sum.elim f f, ⟨f.injective,f.injective⟩, fun i => ⟨i,rfl⟩, fun i => ⟨i,rfl⟩⟩

lemma prime {n : ℕ} (hn : 2 ≤ n) (h : (n : Cardinal) ≤ #M) :
    M ⊨ primeSentence n ↔ n.Prime := by
  rw [primeSentence, Sentence.Realize, Formula.realize_iInf]
  constructor
  · intro hp
    by_contra he
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp he
    have ha' : 2 ≤ a := by nlinarith
    have hb' : 2 ≤ b := by nlinarith
    apply Formula.realize_not.mp (hp (⟨a-2,by omega⟩,⟨b-2,by omega⟩))
    apply (size h).mpr
    change n = (a-2+2)*(b-2+2)
    rwa [Nat.sub_add_cancel ha', Nat.sub_add_cancel hb', eq_comm]
  · intro hp ab
    apply Formula.realize_not.mpr
    intro he
    have eq := (size h).mp he
    apply (Nat.not_prime_iff_exists_mul_eq hn).mpr _ hp
    exact ⟨ab.1.val+2, ab.2.val+2, by nlinarith, by nlinarith, eq.symm⟩

end OMA.Aux_mse_1294014

open OMA.S_mse_1294014 OMA.Aux_mse_1294014 FirstOrder FirstOrder.Language
open scoped FirstOrder

theorem OMA.solution : type_of% @OMA.S_mse_1294014.main := by
  refine ⟨?_, ?_, ?_⟩
  · let _ := interp True
    exact ⟨Theory.ModelType.of _ ℕ⟩
  · intro hc
    rcases hc.2 test with ht | ht
    · let _ := interp False
      exact (testIff False).mp (Theory.models_sentence_iff.mp ht (Theory.ModelType.of _ ℕ))
    · let _ := interp True
      have hh : ℕ ⊨ test.not := Theory.models_sentence_iff.mp ht (Theory.ModelType.of _ ℕ)
      exact (Sentence.realize_not _).mp hh ((testIff True).mpr trivial)
  · intro T n hs hc hn
    rw [Theory.models_sentence_iff] at hc
    have e (M : Theory.ModelType.{0,0,0} T) : M ⊨ primeSentence n ↔ n.Prime :=
      prime hn ((Sentence.realize_cardGe _ _).mp (hc M))
    simp only [Theory.models_sentence_iff, Sentence.realize_not, e]
    obtain ⟨M⟩ := hs
    exact ⟨⟨fun h => h M, fun h _ => h⟩, ⟨fun h => h M, fun h _ => h⟩,
      (em n.Prime).imp (fun h _ => h) (fun h _ => h)⟩
