import OMAStatements.S_mo_35309
import Mathlib

-- Problem: mo-35309
-- Upstream: https://mathoverflow.net/questions/35309
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_35309
open OMA.S_mo_35309
variable {R A B P : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing P]
  {i : R → A} {j : R → B} {u : A → P} {v : B → P}
  {M N T K : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup T] [AddCommGroup K]

def ah (f : M → N) (h : S_mo_35309.IsAddHom f) : M →+ N :=
  AddMonoidHom.mk' f h

def rep (s : A → M → M) (h : IsModuleAction s) (a : A) : AddMonoid.End M :=
  ah _ (h.2.2.2 a)

lemma repHom {s : A → M → M} (h : IsModuleAction s) :
    S_mo_35309.IsRingHom (rep s h) :=
  ⟨AddMonoidHom.ext h.1, fun x y => AddMonoidHom.ext (h.2.2.1 x y),
    fun x y => AddMonoidHom.ext (h.2.1 x y)⟩

lemma extend (H : IsRingPushout i j u v) (s : A → M → M) (t : B → M → M)
    (hs : IsModuleAction s) (ht : IsModuleAction t)
    (bal : ∀ r m, s (i r) m = t (j r) m)
    (comm : ∀ a b m, s a (t b m) = t b (s a m)) :
    ∃ w : P → M → M, (IsModuleAction w ∧ (∀ a m, w (u a) m = s a m) ∧
      (∀ b m, w (v b) m = t b m)) ∧
      ∀ z : P → M → M, IsModuleAction z → (∀ a m, z (u a) m = s a m) →
        (∀ b m, z (v b) m = t b m) → ∀ p m, z p m = w p m := by
  obtain ⟨w, ⟨hw, ha, hb⟩, uniq⟩ := H.2.2.2.2.2 (AddMonoid.End M) _ _
    (repHom hs) (repHom ht) (fun r => AddMonoidHom.ext (bal r))
    (fun a b => AddMonoidHom.ext (comm a b))
  refine ⟨fun p m => w p m, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun m => DFunLike.congr_fun hw.1 m,
      fun p q m => DFunLike.congr_fun (hw.2.2 p q) m,
      fun p q m => DFunLike.congr_fun (hw.2.1 p q) m, fun p => map_add (w p)⟩
  · exact fun a m => DFunLike.congr_fun (ha a) m
  · exact fun b m => DFunLike.congr_fun (hb b) m
  · intro z hz h k p m
    exact DFunLike.congr_fun (uniq _ (repHom hz) (fun a => AddMonoidHom.ext (h a))
      (fun b => AddMonoidHom.ext (k b)) p) m

lemma restrictAct (hu : S_mo_35309.IsRingHom u) {w : P → M → M} (h : IsModuleAction w) :
    IsModuleAction (fun a m => w (u a) m) := by
  exact ⟨by dsimp; rw [hu.1]; exact h.1,
    fun a b m => by dsimp; rw [hu.2.2, h.2.1], fun a b m => by dsimp; rw [hu.2.1, h.2.2.1],
    fun a => h.2.2.2 _⟩

lemma commute {s : A → M → M} (h : IsModuleAction s) (a b : A) (m : M) :
    s a (s b m) = s b (s a m) := by rw [← h.2.1, mul_comm, h.2.1]

lemma linear (H : IsRingPushout i j u v) {s : P → M → M} {t : P → N → N}
    (hs : IsModuleAction s) (ht : IsModuleAction t) {f : M → N}
    (hf : S_mo_35309.IsAddHom f)
    (ha : ∀ a m, f (s (u a) m) = t (u a) (f m))
    (hb : ∀ b m, f (s (v b) m) = t (v b) (f m)) :
    S_mo_35309.IsLinearMap s t f := by
  let D : Subring P := {
    carrier := {p | ∀ m, f (s p m) = t p (f m)}
    one_mem' := fun m => by rw [hs.1, ht.1]
    add_mem' := by
      intro p q hp hq m
      rw [hs.2.2.1, ht.2.2.1, hf, hp m, hq m]
    mul_mem' := by
      intro p q hp hq m
      rw [hs.2.1, ht.2.1, hp _, hq m]
    zero_mem' := by
      intro m
      have z (x : M) : s 0 x = 0 := map_zero (ah (fun p => s p x) (fun p q => hs.2.2.1 p q x))
      rw [z, show f 0 = 0 from map_zero (ah f hf)]
      exact (map_zero (ah (fun p => t p (f m)) (fun p q => ht.2.2.1 p q _))).symm
    neg_mem' := by
      intro p hp m
      have e : s (-p) m = -s p m := map_neg (ah (fun q => s q m) (fun x y => hs.2.2.1 x y m)) p
      rw [e, show f (-s p m) = -f (s p m) from map_neg (ah f hf) _, hp m]
      exact (map_neg (ah (fun q => t q (f m)) (fun x y => ht.2.2.1 x y _)) p).symm }
  obtain ⟨_, _, hu, hv, eq, up⟩ := H
  obtain ⟨g, ⟨hg, ga, gb⟩, _⟩ := up D (fun a => ⟨u a, ha a⟩) (fun b => ⟨v b, hb b⟩)
    ⟨Subtype.ext hu.1, fun x y => Subtype.ext (hu.2.1 x y), fun x y => Subtype.ext (hu.2.2 x y)⟩
    ⟨Subtype.ext hv.1, fun x y => Subtype.ext (hv.2.1 x y), fun x y => Subtype.ext (hv.2.2 x y)⟩
    (fun r => Subtype.ext (eq r)) (fun a b => Subtype.ext (mul_comm (u a) (v b)))
  obtain ⟨_, _, uniq⟩ := up P u v hu hv eq (fun _ _ => mul_comm _ _)
  refine ⟨hf, fun p => ?_⟩
  have e : p = (g p).val := (uniq id ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ => rfl) (fun _ => rfl) p).trans (uniq (fun x => (g x).val)
    ⟨congrArg Subtype.val hg.1, fun x y => congrArg Subtype.val (hg.2.1 x y),
      fun x y => congrArg Subtype.val (hg.2.2 x y)⟩
    (fun a => congrArg Subtype.val (ga a)) (fun b => congrArg Subtype.val (gb b)) p).symm
  rw [e]
  exact (g p).property

lemma tensorExt {s : R → M → M} {t : R → N → N} {q : M → N → T}
    (L : IsRTensorProduct s t q) {f g : T → K}
    (hf : S_mo_35309.IsAddHom f) (hg : S_mo_35309.IsAddHom g)
    (e : ∀ m n, f (q m n) = g (q m n)) : ∀ x, f x = g x := by
  obtain ⟨_, _, uniq⟩ := L.2 K (fun m n => g (q m n))
    ⟨fun x y n => by dsimp; rw [L.1.1, hg], fun m x y => by dsimp; rw [L.1.2.1, hg],
      fun r m n => congrArg g (L.1.2.2 r m n)⟩
  exact fun x => (uniq f hf e x).trans (uniq g hg (fun _ _ => rfl) x).symm

lemma actions {s : A → M → M} {t : B → N → N} {q : M → N → T}
    (H : IsRingPushout i j u v) (hs : IsModuleAction s) (ht : IsModuleAction t)
    (L : IsRTensorProduct (fun r m => s (i r) m) (fun r n => t (j r) n) q) :
    ∃ w : P → T → T, (IsModuleAction w ∧
      (∀ a m n, w (u a) (q m n) = q (s a m) n) ∧
      (∀ b m n, w (v b) (q m n) = q m (t b n))) ∧
      ∀ z : P → T → T, IsModuleAction z →
        (∀ a m n, z (u a) (q m n) = q (s a m) n) →
        (∀ b m n, z (v b) (q m n) = q m (t b n)) → ∀ p x, z p x = w p x := by
  have bal : ∀ r m n, q (s (i r) m) n = q m (t (j r) n) := L.1.2.2
  choose F hF using fun a : A => L.2 T (fun m n => q (s a m) n)
    ⟨fun x y n => by dsimp; rw [hs.2.2.2, L.1.1], fun m => L.1.2.1 _,
      fun r m n => by dsimp; rw [commute hs a, bal]⟩
  choose G hG using fun b : B => L.2 T (fun m n => q m (t b n))
    ⟨fun x y n => L.1.1 _ _ _, fun m x y => by dsimp; rw [ht.2.2.2, L.1.2.1],
      fun r m n => by dsimp; rw [commute ht b, bal]⟩
  have fa := fun a => (hF a).1.1
  have ga := fun b => (hG b).1.1
  have fe := fun a => (hF a).1.2
  have ge := fun b => (hG b).1.2
  have fm : IsModuleAction F := by
    refine ⟨?_, ?_, ?_, fa⟩
    · exact tensorExt L (g := id) (fa 1) (fun _ _ => rfl) (by intros; rw [fe, hs.1]; rfl)
    · intro a b
      refine tensorExt L (fa _) (fun x y => ?_) (fun m n => ?_)
      · rw [fa b, fa a]
      · rw [fe, fe, fe, hs.2.1]
    · intro a b
      refine tensorExt L (fa _) (fun x y => ?_) (fun m n => ?_)
      · rw [fa a, fa b, add_add_add_comm]
      · rw [fe, fe, fe, hs.2.2.1, L.1.1]
  have gm : IsModuleAction G := by
    refine ⟨?_, ?_, ?_, ga⟩
    · exact tensorExt L (g := id) (ga 1) (fun _ _ => rfl) (by intros; rw [ge, ht.1]; rfl)
    · intro a b
      refine tensorExt L (ga _) (fun x y => ?_) (fun m n => ?_)
      · rw [ga b, ga a]
      · rw [ge, ge, ge, ht.2.1]
    · intro a b
      refine tensorExt L (ga _) (fun x y => ?_) (fun m n => ?_)
      · rw [ga a, ga b, add_add_add_comm]
      · rw [ge, ge, ge, ht.2.2.1, L.1.2.1]
  have eq : ∀ r x, F (i r) x = G (j r) x := fun r =>
    tensorExt L (fa _) (ga _) (by intros; rw [fe, ge, bal])
  have c : ∀ a b x, F a (G b x) = G b (F a x) := by
    intro a b
    refine tensorExt L (fun x y => ?_) (fun x y => ?_) (fun m n => ?_)
    · rw [ga b, fa a]
    · rw [fa a, ga b]
    · rw [ge, fe, fe, ge]
  obtain ⟨w, ⟨hw, wa, wb⟩, uniq⟩ := extend H F G fm gm eq c
  refine ⟨w, ⟨hw, fun a m n => (wa a _).trans (fe a m n),
    fun b m n => (wb b _).trans (ge b m n)⟩, ?_⟩
  intro z hz za zb
  exact uniq z hz (fun a => (hF a).2 _ (hz.2.2.2 _) (za a))
    (fun b => (hG b).2 _ (hz.2.2.2 _) (zb b))

lemma liftMap {s : A → M → M} {t : B → N → N} {q : M → N → T}
    {w : P → T → T} {k : P → K → K}
    (H : IsRingPushout i j u v)
    (L : IsRTensorProduct (fun r m => s (i r) m) (fun r n => t (j r) n) q)
    (hw : IsModuleAction w)
    (wa : ∀ a m n, w (u a) (q m n) = q (s a m) n)
    (wb : ∀ b m n, w (v b) (q m n) = q m (t b n))
    (hk : IsModuleAction k) (f : M → N → K)
    (fa : ∀ x y n, f (x+y) n = f x n + f y n)
    (fb : ∀ m x y, f m (x+y) = f m x + f m y)
    (sa : ∀ a m n, f (s a m) n = k (u a) (f m n))
    (sb : ∀ b m n, f m (t b n) = k (v b) (f m n)) :
    ∃ h : T → K, (S_mo_35309.IsLinearMap w k h ∧ ∀ m n, h (q m n) = f m n) ∧
      ∀ g : T → K, S_mo_35309.IsAddHom g → (∀ m n, g (q m n) = f m n) →
        ∀ x, g x = h x := by
  obtain ⟨h, ⟨hh, e⟩, uniq⟩ := L.2 K f
    ⟨fa, fb, fun r m n => by dsimp; rw [sa, sb, H.2.2.2.2.1]⟩
  refine ⟨h, ⟨linear H hw hk hh ?_ ?_, e⟩, uniq⟩
  · intro a
    refine tensorExt L (fun x y => ?_) (fun x y => ?_) (fun m n => ?_)
    · rw [hw.2.2.2, hh]
    · rw [hh, hk.2.2.2]
    · rw [wa, e, e, sa]
  · intro b
    refine tensorExt L (fun x y => ?_) (fun x y => ?_) (fun m n => ?_)
    · rw [hw.2.2.2, hh]
    · rw [hh, hk.2.2.2]
    · rw [wb, e, e, sb]

end OMA.Aux_mo_35309

open OMA.Aux_mo_35309

theorem OMA.solution : type_of% @OMA.S_mo_35309.main := by
  intro R A B P _ _ _ _ i j u v H
  refine ⟨⟨fun _ _ => extend H, ?_⟩, ?_, ?_⟩
  · intro M _ w hw
    exact ⟨restrictAct H.2.2.1 hw, restrictAct H.2.2.2.1 hw,
      fun r m => congrArg (fun p => w p m) (H.2.2.2.2.1 r),
      fun a b => commute hw _ _⟩
  · intro M N _ _ s t f hs ht
    exact ⟨fun h => ⟨⟨h.1, fun a => h.2 (u a)⟩, ⟨h.1, fun b => h.2 (v b)⟩⟩,
      fun h => linear H hs ht h.1.1 h.1.2 h.2.2⟩
  intro M N T _ _ _ s t q hs ht L
  obtain ⟨w, ⟨hw, wa, wb⟩, uniq⟩ := actions H hs ht L
  refine ⟨w, ⟨hw, wa, wb⟩, uniq, ?_, ?_⟩
  · intro K _ k hk
    constructor
    · intro h hh
      refine ⟨fun m => ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x y
        dsimp
        rw [L.1.2.1, hh.1]
      · intro b n
        dsimp
        rw [← wb, hh.2]
      · intros
        rw [L.1.1, hh.1]
      · intros
        rw [← wa, hh.2]
    · intro f h a c
      obtain ⟨g, hg, un⟩ := liftMap H L hw wa wb hk f a (fun m => (h m).1) c
        (fun b m => (h m).2 b)
      exact ⟨g, hg, fun z hz => un z hz.1⟩
  intro d e D E hd hD
  obtain ⟨_, ⟨da, ds⟩, ⟨ea, es⟩, dd, ee, de⟩ := hd
  obtain ⟨_, ⟨Da, Ds⟩, ⟨Ea, Es⟩, DD, EE, DE⟩ := hD
  obtain ⟨F, ⟨hf, fe⟩, uf⟩ := liftMap H L hw wa wb hw
    (fun m n => q (d m) n + q (e m) (D n))
    (by intros; rw [da, ea, L.1.1, L.1.1, add_add_add_comm])
    (by intros; rw [Da, L.1.2.1, L.1.2.1, add_add_add_comm])
    (by intros; rw [ds, es, hw.2.2.2, wa, wa])
    (by intros; rw [Ds, hw.2.2.2, wb, wb])
  obtain ⟨G, ⟨hg, ge⟩, ug⟩ := liftMap H L hw wa wb hw (fun m n => q (e m) (E n))
    (by intros; rw [ea, L.1.1])
    (by intros; rw [Ea, L.1.2.1])
    (by intros; rw [es, wa])
    (by intros; rw [Es, wb])
  refine ⟨F, G, ⟨hw, hf, hg, ?_, ?_, ?_⟩, fe, ge,
    fun x y hx hy ex ey => ⟨uf x hx ex, ug y hy ey⟩⟩
  · have z (n : N) : q 0 n = 0 := map_zero (ah (fun m => q m n) (fun x y => L.1.1 x y n))
    have Z (m : M) : q m 0 = 0 := map_zero (ah (q m) (L.1.2.1 m))
    have neg (m : M) (n : N) : q (-m) n = -q m n :=
      map_neg (ah (fun x => q x n) (fun x y => L.1.1 x y n)) m
    refine tensorExt L (fun x y => ?_) (fun x y => ?_) (fun m n => ?_)
    · rw [hf.1, hf.1]
    · rw [add_zero]
    · rw [fe, hf.1, fe, fe, dd, DD, de, z, Z, neg, zero_add, add_zero, add_neg_cancel]
  · refine tensorExt L (g := id) (fun x y => ?_) (fun _ _ => rfl) (fun m n => ?_)
    · rw [hg.1, hg.1]
    · rw [ge, ge, ee, EE]; rfl
  · have neg (m : M) (n : N) : q (-m) n = -q m n :=
      map_neg (ah (fun x => q x n) (fun x y => L.1.1 x y n)) m
    have neg' (m : M) (n : N) : q m (-n) = -q m n := map_neg (ah (q m) (L.1.2.1 m)) n
    refine tensorExt L (fun x y => ?_) (fun x y => ?_) (fun m n => ?_)
    · rw [hg.1, hf.1]
    · rw [hf.1, hg.1, neg_add]
    · rw [ge, fe, fe, hg.1, ge, ge, de, DE, neg, neg', neg_add]
