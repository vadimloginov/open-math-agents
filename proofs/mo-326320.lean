import OMAStatements.S_mo_326320
import Mathlib

-- Problem: mo-326320
-- Upstream: https://mathoverflow.net/questions/326320
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_326320

namespace OMA.Aux_mo_326320

variable {C : Cat} {x y : C.Obj} {P Q : Span C x y}

theorem characterize (S : Span C x y) :
    IsProduct S ↔ IsWeakProduct S ∧ IsJointlyMonic S := by
  constructor
  · intro hp
    constructor
    · intro z f g
      obtain ⟨h, a, b, _⟩ := hp z f g
      exact ⟨h, a, b⟩
    · intro z h k a b
      obtain ⟨_, _, _, uniq⟩ := hp z (C.comp S.p1 k) (C.comp S.p2 k)
      exact (uniq h a b).trans (uniq k rfl rfl).symm
  · rintro ⟨hw, hm⟩ z f g
    obtain ⟨h, a, b⟩ := hw z f g
    exact ⟨h, a, b, fun k c d => hm z k h (c.trans a.symm) (d.trans b.symm)⟩

theorem topSpan (hp : IsProduct P) (hw : IsWeakProduct Q) : SpanLe Q P := by
  obtain ⟨u, a, b, _⟩ := hp Q.obj Q.p1 Q.p2
  refine ⟨⟨u, a, b⟩, ?_⟩
  intro z g
  obtain ⟨f, c, d⟩ := hw z (C.comp P.p1 g) (C.comp P.p2 g)
  refine ⟨f, (characterize P |>.mp hp).2 z (C.comp u f) g ?_ ?_⟩
  · rw [C.comp_assoc, a, c]
  · rw [C.comp_assoc, b, d]

theorem descend (hm : IsJointlyMonic P) (hle : SpanLe P Q) : IsJointlyMonic Q := by
  obtain ⟨u, surj⟩ := hle
  intro z h k
  obtain ⟨a, rfl⟩ := surj z h
  obtain ⟨b, rfl⟩ := surj z k
  intro e d
  rw [C.comp_assoc, C.comp_assoc, u.comm1] at e
  rw [C.comp_assoc, C.comp_assoc, u.comm2] at d
  rw [hm z a b e d]

theorem collapse (hp : IsProduct P) (hq : IsMaximalWeakProduct Q) : IsProduct Q := by
  obtain ⟨w, m⟩ := (characterize P).mp hp
  exact (characterize Q).mpr ⟨hq.1, descend m (hq.2 P w (topSpan hp hq.1))⟩

theorem inverseLaw (hp : IsProduct P) (u : SpanHom P Q) (v : SpanHom Q P) :
    C.comp v.f u.f = C.id P.obj := by
  apply ((characterize P).mp hp).2
  · rw [C.comp_assoc, v.comm1, u.comm1, C.comp_id]
  · rw [C.comp_assoc, v.comm2, u.comm2, C.comp_id]

theorem standard : IsProduct (finProdSpan 2 2 (by decide)) := by
  intro z f g
  change Nat at z
  change Fin z → Fin 2 at f g
  let h : Fin z → Fin 4 := fun i => ⟨2 * (f i).val + (g i).val, by omega⟩
  refine ⟨h, ?_, ?_, ?_⟩
  · funext i
    apply Fin.ext
    change (2 * (f i).val + (g i).val) / 2 = (f i).val
    omega
  · funext i
    apply Fin.ext
    change (2 * (f i).val + (g i).val) % 2 = (g i).val
    omega
  · intro k a b
    change Fin z → Fin 4 at k
    funext i
    have e : (k i).val / 2 = (f i).val := congrArg Fin.val (congrFun a i)
    have d : (k i).val % 2 = (g i).val := congrArg Fin.val (congrFun b i)
    apply Fin.ext
    change (k i).val = 2 * (f i).val + (g i).val
    omega

end OMA.Aux_mo_326320

open OMA.Aux_mo_326320

theorem OMA.solution : type_of% @OMA.S_mo_326320.main := by
  refine ⟨fun _ _ _ S => characterize S, ?_, ?_, ?_, ?_, ?_⟩
  · intro C x y Q P u
    constructor
    · exact fun h => h P.obj (C.id P.obj)
    · rintro ⟨s, hs⟩ z g
      exact ⟨C.comp s g, by rw [C.comp_assoc, hs, C.id_comp]⟩
  · intro C x y P
    exact ⟨⟨C.id P.obj, C.comp_id _, C.comp_id _⟩, fun _ g => ⟨g, C.id_comp g⟩⟩
  · rintro C x y R Q P ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨⟨C.comp v.f u.f, ?_, ?_⟩, ?_⟩
    · rw [C.comp_assoc, v.comm1, u.comm1]
    · rw [C.comp_assoc, v.comm2, u.comm2]
    · intro z g
      obtain ⟨f, rfl⟩ := hv z g
      obtain ⟨k, rfl⟩ := hu z f
      exact ⟨k, (C.comp_assoc v.f u.f k).symm⟩
  · intro C x y P hp
    refine ⟨fun _ => topSpan hp, ⟨((characterize P).mp hp).1,
      fun _ hw _ => topSpan hp hw⟩, fun _ => collapse hp, ?_⟩
    intro A B ha hb u
    obtain ⟨v, _⟩ := topSpan (collapse hp ha) hb.1
    exact ⟨v.f, inverseLaw (collapse hp ha) u v, inverseLaw (collapse hp hb) v u⟩
  · have weak : IsWeakProduct finDoubledSpan := by
      intro z f g
      change Nat at z
      change Fin z → Fin 2 at f g
      let h : Fin z → Fin 8 := fun i => ⟨2 * (f i).val + (g i).val, by omega⟩
      refine ⟨h, ?_, ?_⟩
      · funext i
        apply Fin.ext
        change (2 * (f i).val + (g i).val) % 4 / 2 = (f i).val
        omega
      · funext i
        apply Fin.ext
        change (2 * (f i).val + (g i).val) % 2 = (g i).val
        omega
    have bad : ¬ IsJointlyMonic finDoubledSpan := by
      intro hm
      have e := hm (1 : Nat) (fun _ => (0 : Fin 8)) (fun _ => (4 : Fin 8))
        (by funext i; change finDoubledSpan.p1 (0 : Fin 8) = finDoubledSpan.p1 (4 : Fin 8); decide)
        (by funext i; change finDoubledSpan.p2 (0 : Fin 8) = finDoubledSpan.p2 (4 : Fin 8); decide)
      exact (by decide : (0 : Fin 8) ≠ 4) (congrFun e (0 : Fin 1))
    refine ⟨standard, weak, bad, topSpan standard weak,
      fun le => bad (descend ((characterize _).mp standard).2 le),
      fun h => bad ((characterize _).mp (collapse standard h)).2, ?_, ?_,
      ⟨fun _ f => ⟨f, rfl⟩, fun _ g => ⟨g, rfl⟩⟩, ?_⟩
    · intro z h k _ _
      funext i
      exact Fin.elim0 (h i)
    · intro hw
      obtain ⟨h, _⟩ := hw (1 : Nat) (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 2))
      exact Fin.elim0 (h (0 : Fin 1))
    · intro hw
      obtain ⟨h, a, b⟩ := hw (1 : Nat) (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
      exact (by decide : (0 : Fin 2) ≠ 1) (congrFun (a.symm.trans b) (0 : Fin 1))
