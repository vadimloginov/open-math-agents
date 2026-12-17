import OMAStatements.S_mo_379592
import Mathlib

-- Problem: mo-379592
-- Upstream: https://mathoverflow.net/questions/379592
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_379592
open OMA.S_mo_379592

lemma extend {K : Type} {F : (K → Prop) → Prop} (hf : IsFilter F)
    (S T : K → Prop) (cover : ∀ x, S x ∨ T x) (ht : ¬ F T) :
    IsFilter (FilterExt F S) := by
  obtain ⟨top, _, up, meet⟩ := hf
  refine ⟨⟨_, top, fun _ _ _ => trivial⟩, ?_, ?_, ?_⟩
  · rintro ⟨A, ha, h⟩
    exact ht (up A T ha fun x hx => (cover x).resolve_left (h x hx))
  · rintro A B ⟨C, hc, h⟩ sub
    exact ⟨C, hc, fun x hx hs => sub x (h x hx hs)⟩
  · rintro A B ⟨C, hc, h⟩ ⟨D, hd, g⟩
    exact ⟨_, meet C D hc hd, fun x hx hs => ⟨h x hx.1 hs, g x hx.2 hs⟩⟩

end OMA.Aux_mo_379592

open OMA.S_mo_379592

theorem OMA.solution : type_of% @OMA.S_mo_379592.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro K I U M ⟨⟨⟨top, bot, up, meet⟩, ultra⟩, comp, np⟩ ⟨mt, neg, mm⟩ mc
    refine ⟨⟨⟨fun _ h => h.1, ⟨mt, top⟩, fun h => bot h.2, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · exact fun A B ha mb sub => ⟨mb, up A B ha.2 sub⟩
    · exact fun A B ha hb => ⟨mm A B ha.1 hb.1, meet A B ha.2 hb.2⟩
    · intro A ma
      exact (ultra A).imp (fun h => ⟨ma, h⟩) (fun h => ⟨neg A ma, h⟩)
    · exact fun f h => ⟨mc f fun i => (h i).1, comp f fun i => (h i).2⟩
    · exact fun x h => np x h.2
  · rintro K I M U full ⟨⟨_, top, bot, up, meet⟩, ultra⟩ comp np
    exact ⟨⟨⟨top, bot, fun A B h => up A B h (full B), meet⟩,
      fun A => ultra A (full A)⟩, comp, np⟩
  · intro K F S T hf cover disj ns nt
    refine ⟨OMA.Aux_mo_379592.extend hf S T cover nt,
      OMA.Aux_mo_379592.extend hf T S (fun x => (cover x).symm) ns,
      fun A h => ⟨A, h, fun _ hx _ => hx⟩, fun A h => ⟨A, h, fun _ hx _ => hx⟩,
      ⟨_, hf.1, fun _ _ h => h⟩, ⟨_, hf.1, fun _ _ h => h⟩, ?_⟩
    rintro G ⟨_, bot, up, meet⟩ gs gt
    exact bot (up _ _ (meet S T gs gt) disj)
  · rintro K U n c ⟨⟨top, bot, up, meet⟩, ultra⟩ bound
    by_contra bad
    have large : ∀ m ≤ n, U (fun x => m ≤ c x) := by
      intro m
      induction m with
      | zero => exact fun _ => up _ _ top fun x _ => Nat.zero_le (c x)
      | succ m ih =>
        intro h
        have hn := (ultra (fun x => c x = m)).resolve_left (fun hm => bad ⟨m, h, hm⟩)
        apply up _ _ (meet _ _ (ih (Nat.le_of_succ_le h)) hn)
        intro x hx
        exact Nat.lt_of_le_of_ne hx.1 (Ne.symm hx.2)
    exact bot (up _ _ (large n le_rfl) fun x hx => Nat.not_lt_of_ge hx (bound x))
  · intro P Q leP leQ rp rq
    constructor
    · rintro G ⟨⟨⟨p,q⟩, h⟩, up, dir⟩
      refine ⟨⟨⟨p,q,h⟩, ?_, ?_⟩, ⟨⟨q,p,h⟩, ?_, ?_⟩⟩
      · rintro a b ⟨s, ha⟩ hab
        exact ⟨s, up (a,s) (b,s) ha ⟨hab, rq s⟩⟩
      · rintro a b ⟨s, ha⟩ ⟨t, hb⟩
        obtain ⟨r, hr, ra, rb⟩ := dir (a,s) (b,t) ha hb
        exact ⟨r.1, ⟨r.2, hr⟩, ra.1, rb.1⟩
      · rintro a b ⟨s, ha⟩ hab
        exact ⟨s, up (s,a) (s,b) ha ⟨rp s, hab⟩⟩
      · rintro a b ⟨s, ha⟩ ⟨t, hb⟩
        obtain ⟨r, hr, ra, rb⟩ := dir (s,a) (t,b) ha hb
        exact ⟨r.2, ⟨r.1, hr⟩, ra.2, rb.2⟩
    · rintro GP GQ ⟨⟨p,hp⟩, pu, pd⟩ ⟨⟨q,hq⟩, qu, qd⟩
      refine ⟨⟨⟨(p,q),hp,hq⟩, ?_, ?_⟩, ?_⟩
      · exact fun a b ha hab => ⟨pu _ _ ha.1 hab.1, qu _ _ ha.2 hab.2⟩
      · intro a b ha hb
        obtain ⟨s, hs, sa, sb⟩ := pd _ _ ha.1 hb.1
        obtain ⟨t, ht, ta, tb⟩ := qd _ _ ha.2 hb.2
        exact ⟨(s,t), ⟨hs,ht⟩, ⟨sa,ta⟩, ⟨sb,tb⟩⟩
      · intro D
        constructor
        · rintro ⟨s, hs, hd⟩
          exact ⟨(s,q), ⟨hs,hq⟩, hd⟩
        · rintro ⟨a, ha, hd⟩
          exact ⟨a.1, ha.1, hd⟩
