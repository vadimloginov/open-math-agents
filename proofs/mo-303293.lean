import OMAStatements.S_mo_303293
import Mathlib

-- Problem: mo-303293
-- Upstream: https://mathoverflow.net/questions/303293
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_303293
namespace OMA.Aux_mo_303293
variable {C : CatData} {A B X Y K : C.Obj}

lemma selfIso {f : C.Hom X Y} (h : Ortho C f f) : IsIso C f := by
  obtain ⟨g, hg, _⟩ := h (C.id X) (C.id Y) (by rw [C.comp_id, C.id_comp])
  exact ⟨g, hg⟩

lemma isoRight {m : C.Hom X Y} (hm : IsIso C m) (e : C.Hom A B) : Ortho C e m := by
  obtain ⟨i, hi, hj⟩ := hm
  intro u v s
  refine ⟨C.comp i v, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, ← s, ← C.comp_assoc, hi, C.id_comp]
  · rw [← C.comp_assoc, hj, C.id_comp]
  · intro w _ hw
    rw [← hw, ← C.comp_assoc, hi, C.id_comp]

lemma compRight {Z : C.Obj} {e : C.Hom A B} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : Ortho C e f) (hg : Ortho C e g) : Ortho C e (C.comp g f) := by
  intro u v s
  rw [C.comp_assoc] at s
  obtain ⟨d, ⟨hd, hd'⟩, ud⟩ := hg _ _ s
  obtain ⟨w, ⟨hw, hw'⟩, uw⟩ := hf _ _ hd.symm
  refine ⟨w, ⟨hw, by rw [C.comp_assoc, hw', hd']⟩, ?_⟩
  intro z hz hz'
  exact uw z hz (ud _ (by rw [C.comp_assoc, hz]) (by rw [← C.comp_assoc, hz']))

lemma splitEff {e : C.Hom A B} {p q : C.Hom K A}
    (hs : IsSplitEpi C e) (hp : IsPullback C p q e e) : IsEffectiveEpi C e := by
  obtain ⟨s, h⟩ := hs
  refine ⟨K, p, q, hp, hp.1, ?_⟩
  intro T u hu
  obtain ⟨w, ⟨a,b⟩, _⟩ := hp.2 (C.comp s e) (C.id A)
    (by rw [← C.comp_assoc, h, C.id_comp, C.comp_id])
  refine ⟨C.comp u s, ?_, ?_⟩
  · rw [C.comp_assoc, ← a, ← C.comp_assoc, hu, C.comp_assoc, b, C.comp_id]
  · intro z hz
    rw [← hz, C.comp_assoc, h, C.comp_id]

lemma effEpi {e : C.Hom A B} (he : IsEffectiveEpi C e) : IsEpi C e := by
  obtain ⟨_, p, q, _, h, t⟩ := he
  intro T a b hab
  obtain ⟨_, _, u⟩ := t (C.comp a e) (by rw [C.comp_assoc, h, C.comp_assoc])
  exact (u a rfl).trans (u b hab.symm).symm

lemma monoRight {m : C.Hom X Y} (hm : IsMono C m) :
    RightOrtho C (IsEffectiveEpi C) m := by
  intro A B e he u v s
  have ep := @effEpi C A B e he
  obtain ⟨_, p, q, _, h, t⟩ := he
  obtain ⟨w, hw, uw⟩ := t u (hm _ _ (by
    rw [← C.comp_assoc, ← C.comp_assoc, s, C.comp_assoc, h, C.comp_assoc]))
  exact ⟨w, ⟨hw, ep _ _ (by rw [C.comp_assoc, hw, s])⟩, fun z hz _ => uw z hz⟩

lemma splitMono (hc : HasBinCoprod C) {m : C.Hom X Y}
    (hm : RightOrtho C (IsSplitEpi C) m) : IsMono C m := by
  intro Z a b h
  obtain ⟨S, i, j, t⟩ := hc Z Z
  obtain ⟨e, ⟨ei, ej⟩, _⟩ := t (C.id Z) (C.id Z)
  obtain ⟨u, ⟨ui, uj⟩, _⟩ := t a b
  obtain ⟨_, _, uniq⟩ := t (C.comp m a) (C.comp m b)
  have s : C.comp m u = C.comp (C.comp m a) e := by
    refine (uniq _ ?_ ?_).trans (uniq _ ?_ ?_).symm
    · rw [C.comp_assoc, ui]
    · rw [C.comp_assoc, uj]
    · rw [C.comp_assoc, ei, C.comp_id]
    · rw [C.comp_assoc, ej, C.comp_id, h]
  obtain ⟨w, ⟨hw, _⟩, _⟩ := hm e ⟨i, ei⟩ _ _ s
  rw [← ui, ← uj, ← hw, C.comp_assoc, ei, C.comp_assoc, ej]

end OMA.Aux_mo_303293
open OMA.Aux_mo_303293

theorem OMA.solution : type_of% @OMA.S_mo_303293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C L
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X Y f hf A B e _
      exact isoRight hf e
    · intro X Y Z f g hf hg A B e he
      exact compRight (hf e he) (hg e he)
    · intro P A B Y p q f g hp hg D E e he u v s
      obtain ⟨a,t⟩ := hp
      obtain ⟨d, ⟨de, gd⟩, ud⟩ := hg e he (C.comp q u) (C.comp f v)
        (by rw [← C.comp_assoc, ← a, C.comp_assoc, s, C.comp_assoc])
      obtain ⟨w, ⟨pw,qw⟩, uw⟩ := t v d gd.symm
      refine ⟨w, ⟨?_,pw⟩, ?_⟩
      · obtain ⟨_, _, uniq⟩ := t (C.comp p u) (C.comp q u)
          (by rw [← C.comp_assoc, a, C.comp_assoc])
        exact (uniq _ (by rw [← C.comp_assoc, pw, s])
          (by rw [← C.comp_assoc, qw, de])).trans (uniq u rfl rfl).symm
      · intro z ze pz
        exact uw z pz (ud _ (by rw [C.comp_assoc, ze])
          (by rw [← C.comp_assoc, ← a, C.comp_assoc, pz]))
    · intro A B X Y f g hr hg D E e he u v s
      obtain ⟨i,r,j,t,ri,tj,gi,fr⟩ := hr
      obtain ⟨d, ⟨de,gd⟩, ud⟩ := hg e he (C.comp i u) (C.comp j v)
        (by rw [← C.comp_assoc, gi, C.comp_assoc, s, C.comp_assoc])
      refine ⟨C.comp r d, ⟨?_,?_⟩, ?_⟩
      · rw [C.comp_assoc, de, ← C.comp_assoc, ri, C.id_comp]
      · rw [← C.comp_assoc, fr, C.comp_assoc, gd, ← C.comp_assoc, tj, C.id_comp]
      · intro z ze fz
        have h := ud (C.comp i z) (by rw [C.comp_assoc, ze])
          (by rw [← C.comp_assoc, gi, C.comp_assoc, fz])
        rw [← h, ← C.comp_assoc, ri, C.id_comp]
    · intro X Y Z f g h mg A B e he u v s
      obtain ⟨d, ⟨de,gd⟩, ud⟩ := h e he u (C.comp g v)
        (by rw [C.comp_assoc, s, C.comp_assoc])
      rw [C.comp_assoc] at gd
      exact ⟨d, ⟨de, mg _ _ gd⟩, fun z ze fz => ud z ze (by rw [C.comp_assoc, fz])⟩
  · intro C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B K e p q hs hp
      exact splitEff hs hp
    · intro A B e he
      exact effEpi he
    · intro X Y m hm A B e he u v s
      obtain ⟨Z,f,g,h,t⟩ := hm
      obtain ⟨w, hw, uw⟩ := t v (he _ _ (by
        rw [C.comp_assoc, C.comp_assoc, ← s, ← C.comp_assoc, h, C.comp_assoc]))
      obtain ⟨_, _, uniq⟩ := t (C.comp m u) (by rw [← C.comp_assoc, h, C.comp_assoc])
      exact ⟨w, ⟨(uniq _ (by rw [← C.comp_assoc, hw, s])).trans (uniq u rfl).symm,
        hw⟩, fun z _ hz => uw z hz⟩
    · intro X Y m hm
      exact monoRight hm
    · intro hc X Y m hm
      exact splitMono hc hm
    · intro hk hc X Y m
      constructor
      · intro hm
        apply splitMono hc
        intro A B e he
        obtain ⟨_, _, _, hp⟩ := hk e
        exact hm e (splitEff he hp)
      · exact fun h => monoRight h
  · intro C L R sys
    obtain ⟨right, left, fac⟩ := sys
    refine ⟨?_, ?_⟩
    · intro X Y f
      constructor
      · rintro ⟨l,r⟩
        exact selfIso ((right f).mp r f l)
      · intro h
        refine ⟨(left f).mpr ?_, (right f).mpr ?_⟩
        · obtain ⟨i,a,b⟩ := h
          intro A B m _ u v s
          refine ⟨C.comp u i, ⟨?_,?_⟩, ?_⟩
          · rw [C.comp_assoc, a, C.comp_id]
          · rw [← C.comp_assoc, s, C.comp_assoc, b, C.comp_id]
          · intro z hz _
            rw [← hz, C.comp_assoc, b, C.comp_id]
        · intro A B e _
          exact isoRight h e
    · intro hc hs
      have sub : ∀ {X Y : C.Obj} (m : C.Hom X Y), R m → IsMono C m := by
        intro X Y m r
        apply splitMono hc
        intro A B e he
        exact (right m).mp r e (hs e he)
      refine ⟨sub, ?_, ?_⟩
      · intro h A B l hl ml
        exact selfIso ((right l).mp ((h l).mpr ml) l hl)
      · intro h X Y m
        refine ⟨sub m, ?_⟩
        intro mm
        obtain ⟨M,l,r,hl,hr,a⟩ := fac m
        have ml : IsMono C l := by
          intro T u v s
          apply mm
          rw [← a, C.comp_assoc, s, C.comp_assoc]
        rw [← a]
        apply (right _).mpr
        intro A B e he
        exact compRight (isoRight (h l hl ml) e) ((right r).mp hr e he)
  · have mono : IsMono finPosetCat discToChain := by
      intro Z a b h
      cases a
      cases b
      have eq := congrArg (fun (u : PosetHom Z boolChain) => u.toFun) h
      congr
    have epi : IsEpi finPosetCat discToChain := by
      intro Z a b h
      have eq := congrArg (fun (u : PosetHom boolDisc Z) => u.toFun) h
      cases a
      cases b
      congr
    have bad : ¬ IsIso finPosetCat discToChain := by
      rintro ⟨i, hi, _⟩
      change PosetHom boolChain boolDisc at i
      have fix : ∀ x : Fin 2, i.toFun x = x :=
        fun x => congrArg (fun (u : PosetHom boolDisc boolDisc) => u.toFun x) hi
      have eq : i.toFun (0 : Fin 2) = i.toFun (1 : Fin 2) :=
        i.monotone (x := (0 : Fin 2)) (y := (1 : Fin 2)) (Nat.zero_le _)
      rw [fix, fix] at eq
      exact (show (0 : Fin 2) ≠ 1 by decide) eq
    exact ⟨mono, epi, bad, fun h => bad (selfIso (h _ epi)), monoRight mono,
      fun h => bad (selfIso (monoRight mono _ h))⟩
