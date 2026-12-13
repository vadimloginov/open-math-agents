import OMAStatements.S_mo_472789
import Mathlib

-- Problem: mo-472789
-- Upstream: https://mathoverflow.net/questions/472789
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H472789
open OMA.S_mo_472789

variable {S : SiteData} {G : GroupSheaf S} {T : S.Obj}

theorem rr (F : Presheaf S T) {U V W : S.Obj} {f : S.Hom U T} {g : S.Hom V T} {k : S.Hom W T}
    (h1 : S.Hom U V) (h2 : S.Hom V W) (h : S.Hom U W) (e : S.comp h1 h2 = h)
    (p1 : S.comp h1 g = f) (p2 : S.comp h2 k = g) (x : F.Sect k) :
    F.res h1 p1 (F.res h2 p2 x) = F.res h (by rw [← e, S.comp_assoc, p2, p1]) x := by
  rw [F.res_comp]; subst e; rfl

theorem mor_ext {U : S.Obj} {f : S.Hom U T} {E₁ E₂ : GTorsor G T} (φ ψ : LocalTorsorMor E₁ E₂ f)
    (h : ∀ {W : S.Obj} (k : S.Hom W U) {kf : S.Hom W T} (hkf : S.comp k f = kf)
      (y : E₁.presheaf.Sect kf), φ.map k hkf y = ψ.map k hkf y) : φ = ψ := by
  cases φ with
  | mk m1 n1 a1 =>
    cases ψ with
    | mk m2 n2 a2 =>
      congr 1
      funext W k kf hkf y
      exact h k hkf y

noncomputable def coord (E : GTorsor G T) {U : S.Obj} {f : S.Hom U T}
    (b z : E.presheaf.Sect f) : G.Sect U :=
  Classical.choose (E.act_surj b z)

theorem coord_spec (E : GTorsor G T) {U : S.Obj} {f : S.Hom U T} (b z : E.presheaf.Sect f) :
    E.act b (coord E b z) = z :=
  Classical.choose_spec (E.act_surj b z)

theorem coord_uniq (E : GTorsor G T) {U : S.Obj} {f : S.Hom U T} (b z : E.presheaf.Sect f)
    (c : G.Sect U) (h : E.act b c = z) : coord E b z = c :=
  E.act_inj b ((coord_spec E b z).trans h.symm)

theorem coord_res (E : GTorsor G T) {U V : S.Obj} {f : S.Hom U T} {g : S.Hom V T}
    (m : S.Hom U V) (p : S.comp m g = f) (b z : E.presheaf.Sect g) :
    coord E (E.presheaf.res m p b) (E.presheaf.res m p z) = G.res m (coord E b z) := by
  apply coord_uniq
  rw [← E.act_nat, coord_spec]

noncomputable def mkMor {E₁ E₂ : GTorsor G T} {U : S.Obj} {f : S.Hom U T}
    (b : E₁.presheaf.Sect f) (e : E₂.presheaf.Sect f) : LocalTorsorMor E₁ E₂ f where
  map := fun {_} k {_} hkf z =>
    E₂.act (E₂.presheaf.res k hkf e) (coord E₁ (E₁.presheaf.res k hkf b) z)
  map_nat := by
    intro W₁ W₂ k₁ k₂ kf₁ kf₂ m hmk hkf₁ hkf₂ x
    have hB : E₁.presheaf.res k₁ hkf₁ b = E₁.presheaf.res m
        (by rw [← hkf₂, ← S.comp_assoc, hmk, hkf₁]) (E₁.presheaf.res k₂ hkf₂ b) :=
      (rr E₁.presheaf m k₂ k₁ hmk _ hkf₂ b).symm
    try dsimp only
    rw [E₂.act_nat, rr E₂.presheaf m k₂ k₁ hmk]
    exact congrArg (E₂.act _) (coord_uniq E₁ _ _ _ (by rw [hB, ← E₁.act_nat, coord_spec]))
  map_act := by
    intro W k kf hkf x a
    try dsimp only
    rw [E₂.act_mul]
    exact congrArg (E₂.act _) (coord_uniq E₁ _ _ _ (by rw [← E₁.act_mul, coord_spec]))

theorem mkMor_map_id {E₁ E₂ : GTorsor G T} {U : S.Obj} {f : S.Hom U T}
    (b : E₁.presheaf.Sect f) (e : E₂.presheaf.Sect f) :
    (mkMor b e).map (S.id U) (S.id_comp f) b = e := by
  show E₂.act (E₂.presheaf.res (S.id U) (S.id_comp f) e)
    (coord E₁ (E₁.presheaf.res (S.id U) (S.id_comp f) b) b) = e
  rw [E₂.presheaf.res_id, E₁.presheaf.res_id, coord_uniq E₁ b b G.one (E₁.act_one b), E₂.act_one]

theorem mkMor_eq {E₁ E₂ : GTorsor G T} {U : S.Obj} {f : S.Hom U T}
    (φ : LocalTorsorMor E₁ E₂ f) (b : E₁.presheaf.Sect f) (e : E₂.presheaf.Sect f)
    (h : φ.map (S.id U) (S.id_comp f) b = e) : mkMor b e = φ := by
  apply mor_ext
  intro W k kf hkf z
  show E₂.act (E₂.presheaf.res k hkf e) (coord E₁ (E₁.presheaf.res k hkf b) z) = φ.map k hkf z
  have hz := coord_spec E₁ (E₁.presheaf.res k hkf b) z
  have hn := φ.map_nat (k₁ := k) (k₂ := S.id U) k (S.comp_id k) hkf (S.id_comp f) b
  have hm : φ.map k hkf z = E₂.act (φ.map k hkf (E₁.presheaf.res k hkf b))
      (coord E₁ (E₁.presheaf.res k hkf b) z) := by rw [← φ.map_act, hz]
  rw [hm, hn, h]

theorem resMap {E₁ E₂ : GTorsor G T} {U V : S.Obj} {F : S.Hom V T} {F' : S.Hom U T}
    (φ : LocalTorsorMor E₁ E₂ F) (h : S.Hom U V) (p : S.comp h F = F') (b : E₁.presheaf.Sect F) :
    (resLocalTorsorMor h p φ).map (S.id U) (S.id_comp F') (E₁.presheaf.res h p b) =
      E₂.presheaf.res h p (φ.map (S.id V) (S.id_comp F) b) :=
  φ.map_nat h (by rw [S.comp_id, S.id_comp]) _ _ b

noncomputable def coreIso (E₁ E₂ : GTorsor G T) {T' : S.Obj} (u : S.Hom T' T)
    (x₁ : E₁.presheaf.Sect u) (x₂ : E₂.presheaf.Sect u) :
    PresheafIso (pullbackPresheaf (isomPresheaf E₁ E₂) u) (groupPresheaf G T') where
  toFun := fun {U} f φ => coord E₂ (E₂.presheaf.res f rfl x₂)
    (LocalTorsorMor.map (φ : LocalTorsorMor E₁ E₂ (S.comp f u)) (S.id U) (S.id_comp _)
      (E₁.presheaf.res f rfl x₁))
  invFun := fun {U} f g => (mkMor (E₁.presheaf.res f rfl x₁)
    (E₂.act (E₂.presheaf.res f rfl x₂) (g : G.Sect U)) : LocalTorsorMor E₁ E₂ (S.comp f u))
  toFun_nat := by
    intro U V f g h hgf φ
    subst hgf
    change LocalTorsorMor E₁ E₂ (S.comp g u) at φ
    have e1 : E₁.presheaf.res (S.comp h g) rfl x₁ =
        E₁.presheaf.res h (S.comp_assoc h g u).symm (E₁.presheaf.res g rfl x₁) :=
      (rr E₁.presheaf h g (S.comp h g) rfl _ rfl x₁).symm
    have e2 : E₂.presheaf.res (S.comp h g) rfl x₂ =
        E₂.presheaf.res h (S.comp_assoc h g u).symm (E₂.presheaf.res g rfl x₂) :=
      (rr E₂.presheaf h g (S.comp h g) rfl _ rfl x₂).symm
    show coord E₂ (E₂.presheaf.res (S.comp h g) rfl x₂)
      (LocalTorsorMor.map (resLocalTorsorMor h (S.comp_assoc h g u).symm
        (φ : LocalTorsorMor E₁ E₂ (S.comp g u))) (S.id U) (S.id_comp _)
        (E₁.presheaf.res (S.comp h g) rfl x₁)) =
      G.res h (coord E₂ (E₂.presheaf.res g rfl x₂)
        (LocalTorsorMor.map (φ : LocalTorsorMor E₁ E₂ (S.comp g u)) (S.id V) (S.id_comp _)
          (E₁.presheaf.res g rfl x₁)))
    rw [e1, e2, resMap, coord_res]
  invFun_nat := by
    intro U V f g h hgf y
    subst hgf
    change G.Sect V at y
    have e1 : E₁.presheaf.res (S.comp h g) rfl x₁ =
        E₁.presheaf.res h (S.comp_assoc h g u).symm (E₁.presheaf.res g rfl x₁) :=
      (rr E₁.presheaf h g (S.comp h g) rfl _ rfl x₁).symm
    have e2 : E₂.presheaf.res (S.comp h g) rfl x₂ =
        E₂.presheaf.res h (S.comp_assoc h g u).symm (E₂.presheaf.res g rfl x₂) :=
      (rr E₂.presheaf h g (S.comp h g) rfl _ rfl x₂).symm
    show mkMor (E₁.presheaf.res (S.comp h g) rfl x₁)
        (E₂.act (E₂.presheaf.res (S.comp h g) rfl x₂) (G.res h (y : G.Sect V))) =
      resLocalTorsorMor h (S.comp_assoc h g u).symm
        (mkMor (E₁.presheaf.res g rfl x₁) (E₂.act (E₂.presheaf.res g rfl x₂) (y : G.Sect V)))
    apply mkMor_eq
    rw [e1, resMap, mkMor_map_id, E₂.act_nat, ← e2]
  left_inv := by
    intro U f φ
    exact mkMor_eq φ _ _ (coord_spec E₂ _ _).symm
  right_inv := by
    intro U f g
    exact coord_uniq E₂ _ _ _ (mkMor_map_id _ _).symm

def idPull (F : Presheaf S T) : PresheafIso F (pullbackPresheaf F (S.id T)) where
  toFun := fun {U} f x => (F.res (S.id U) (f := S.comp f (S.id T))
    (by rw [S.id_comp, S.comp_id]) x : F.Sect (S.comp f (S.id T)))
  invFun := fun {U} f y => (F.res (S.id U) (f := f) (g := S.comp f (S.id T))
    (by rw [S.id_comp, S.comp_id]) y : F.Sect f)
  toFun_nat := by
    intro U V f g h hgf x
    show F.res (S.id U) _ (F.res h hgf x) = F.res h _ (F.res (S.id V) _ x)
    rw [rr F (S.id U) h h (S.id_comp h), rr F h (S.id V) h (S.comp_id h)]
  invFun_nat := by
    intro U V f g h hgf y
    change F.Sect (S.comp g (S.id T)) at y
    show F.res (S.id U) _ (F.res h _ y) = F.res h hgf (F.res (S.id V) _ y)
    rw [rr F (S.id U) h h (S.id_comp h), rr F h (S.id V) h (S.comp_id h)]
  left_inv := by
    intro U f x
    show F.res (S.id U) _ (F.res (S.id U) _ x) = x
    rw [rr F (S.id U) (S.id U) (S.id U) (S.id_comp _)]
    exact F.res_id x
  right_inv := by
    intro U f x
    change F.Sect (S.comp f (S.id T)) at x
    show F.res (S.id U) _ (F.res (S.id U) _ x) = x
    rw [rr F (S.id U) (S.id U) (S.id U) (S.id_comp _)]
    exact F.res_id x

def isoTrans {F₁ F₂ F₃ : Presheaf S T} (a : PresheafIso F₁ F₂) (b : PresheafIso F₂ F₃) :
    PresheafIso F₁ F₃ where
  toFun := fun f x => b.toFun f (a.toFun f x)
  invFun := fun f y => a.invFun f (b.invFun f y)
  toFun_nat := by
    intro U V f g h hgf x
    show b.toFun f (a.toFun f (F₁.res h hgf x)) = F₃.res h hgf (b.toFun g (a.toFun g x))
    rw [a.toFun_nat, b.toFun_nat]
  invFun_nat := by
    intro U V f g h hgf y
    show a.invFun f (b.invFun f (F₃.res h hgf y)) = F₁.res h hgf (a.invFun g (b.invFun g y))
    rw [b.invFun_nat, a.invFun_nat]
  left_inv := by
    intro U f x
    show a.invFun f (b.invFun f (b.toFun f (a.toFun f x))) = x
    rw [b.left_inv, a.left_inv]
  right_inv := by
    intro U f y
    show b.toFun f (a.toFun f (a.invFun f (b.invFun f y))) = y
    rw [a.right_inv, b.right_inv]

def isoSymm {F₁ F₂ : Presheaf S T} (a : PresheafIso F₁ F₂) : PresheafIso F₂ F₁ where
  toFun := fun f y => a.invFun f y
  invFun := fun f x => a.toFun f x
  toFun_nat := fun h hgf y => a.invFun_nat h hgf y
  invFun_nat := fun h hgf x => a.toFun_nat h hgf x
  left_inv := fun f y => a.right_inv f y
  right_inv := fun f x => a.left_inv f x

noncomputable def part1 (T₀ : S.Obj) :
    PresheafIso (isomPresheaf (trivialTorsor G T₀) (trivialTorsor G T₀)) (groupPresheaf G T₀) :=
  isoTrans (idPull _) (coreIso _ _ (S.id T₀) (G.one : G.Sect T₀) (G.one : G.Sect T₀))

theorem common (E₁ E₂ : GTorsor G T) :
    ∃ (T' : S.Obj) (u : S.Hom T' T), S.isFppfCover u ∧ Nonempty (E₁.presheaf.Sect u) ∧
      Nonempty (E₂.presheaf.Sect u) := by
  obtain ⟨T₁, u₁, hu₁, ⟨x₁⟩⟩ := E₁.fppf_nonempty
  obtain ⟨T₂, u₂, hu₂, ⟨x₂⟩⟩ := E₂.fppf_nonempty
  obtain ⟨W, p1, p2, hp, hp2⟩ := S.fppf_pullback u₁ u₂ hu₁
  exact ⟨W, S.comp p2 u₂, S.fppf_comp hp2 hu₂, ⟨E₁.presheaf.res p1 hp x₁⟩,
    ⟨E₂.presheaf.res p2 rfl x₂⟩⟩

theorem part2 (E₁ E₂ : GTorsor G T) :
    ∃ (T' : S.Obj) (u : S.Hom T' T), S.isFppfCover u ∧
      Nonempty (PresheafIso (pullbackPresheaf (isomPresheaf E₁ E₂) u) (groupPresheaf G T')) := by
  obtain ⟨T', u, hu, ⟨x₁⟩, ⟨x₂⟩⟩ := common E₁ E₂
  exact ⟨T', u, hu, ⟨coreIso E₁ E₂ u x₁ x₂⟩⟩

theorem locsec (E : GTorsor G T) {U : S.Obj} (f : S.Hom U T) :
    ∃ (W : S.Obj) (p : S.Hom W U), S.isFppfCover p ∧ Nonempty (E.presheaf.Sect (S.comp p f)) := by
  obtain ⟨T₁, u₁, hu₁, ⟨x₁⟩⟩ := E.fppf_nonempty
  obtain ⟨W, p1, p2, hp, hp2⟩ := S.fppf_pullback u₁ f hu₁
  exact ⟨W, p2, hp2, ⟨E.presheaf.res p1 hp x₁⟩⟩

theorem tsep (E : GTorsor G T) {U V : S.Obj} {f : S.Hom U T} {f' : S.Hom V T}
    (v : S.Hom V U) (hv : S.isFppfCover v) (p : S.comp v f = f') (e e' : E.presheaf.Sect f)
    (h : E.presheaf.res v p e = E.presheaf.res v p e') : e = e' := by
  obtain ⟨c, rfl⟩ := E.act_surj e e'
  rw [E.act_nat] at h
  have h2 : G.res v c = G.one := E.act_inj _ (h.symm.trans (E.act_one _).symm)
  have h3 : c = G.one := G.sheaf_sep v c G.one hv (h2.trans (G.res_one v).symm)
  rw [h3, E.act_one]

def actI (hc : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U : S.Obj} {f : S.Hom U T}
    (φ : LocalTorsorMor E₁ E₂ f) (a : G.Sect U) : LocalTorsorMor E₁ E₂ f where
  map := fun {_} k {_} hkf y => E₂.act (φ.map k hkf y) (G.res k a)
  map_nat := by
    intro W₁ W₂ k₁ k₂ kf₁ kf₂ m hmk hkf₁ hkf₂ x
    try dsimp only
    have hr : G.res k₁ a = G.res m (G.res k₂ a) := by rw [G.res_comp, hmk]
    rw [φ.map_nat m hmk hkf₁ hkf₂ x, E₂.act_nat, hr]
  map_act := by
    intro W k kf hkf x b
    try dsimp only
    rw [φ.map_act, E₂.act_mul, E₂.act_mul, hc W b (G.res k a)]

theorem transfer (hc : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U : S.Obj}
    {f : S.Hom U T} (φ ψ : LocalTorsorMor E₁ E₂ f) {W : S.Obj} (k : S.Hom W U) {kf : S.Hom W T}
    (hk : S.comp k f = kf) (z z' : E₁.presheaf.Sect kf) (c : G.Sect W)
    (h : E₂.act (φ.map k hk z) c = ψ.map k hk z) : E₂.act (φ.map k hk z') c = ψ.map k hk z' := by
  obtain ⟨d, rfl⟩ := E₁.act_surj z z'
  rw [φ.map_act, ψ.map_act, ← h, E₂.act_mul, E₂.act_mul, hc W d c]

theorem actI_one (hc : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U : S.Obj}
    {f : S.Hom U T} (φ : LocalTorsorMor E₁ E₂ f) : actI hc φ G.one = φ := by
  apply mor_ext
  intro W k kf hkf y
  show E₂.act (φ.map k hkf y) (G.res k G.one) = φ.map k hkf y
  rw [G.res_one, E₂.act_one]

theorem actI_mul (hc : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U : S.Obj}
    {f : S.Hom U T} (φ : LocalTorsorMor E₁ E₂ f) (g₁ g₂ : G.Sect U) :
    actI hc (actI hc φ g₁) g₂ = actI hc φ (G.mul g₁ g₂) := by
  apply mor_ext
  intro W k kf hkf y
  show E₂.act (E₂.act (φ.map k hkf y) (G.res k g₁)) (G.res k g₂) =
    E₂.act (φ.map k hkf y) (G.res k (G.mul g₁ g₂))
  rw [E₂.act_mul, G.res_mul]

theorem actI_nat (hc : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U V : S.Obj}
    {f : S.Hom U T} {g : S.Hom V T} (h : S.Hom U V) (hgf : S.comp h g = f)
    (φ : LocalTorsorMor E₁ E₂ g) (a : G.Sect V) :
    resLocalTorsorMor h hgf (actI hc φ a) = actI hc (resLocalTorsorMor h hgf φ) (G.res h a) := by
  apply mor_ext
  intro W k kf hkf y
  show E₂.act (φ.map (S.comp k h) _ y) (G.res (S.comp k h) a) =
    E₂.act (φ.map (S.comp k h) _ y) (G.res k (G.res h a))
  rw [G.res_comp]

theorem actI_inj (hc : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U : S.Obj}
    {f : S.Hom U T} (φ : LocalTorsorMor E₁ E₂ f) {a b : G.Sect U}
    (hab : actI hc φ a = actI hc φ b) : a = b := by
  obtain ⟨W, p, hp, ⟨y⟩⟩ := locsec E₁ f
  have h1 : E₂.act (φ.map p rfl y) (G.res p a) = E₂.act (φ.map p rfl y) (G.res p b) :=
    congrArg (fun ψ : LocalTorsorMor E₁ E₂ f => ψ.map p rfl y) hab
  exact G.sheaf_sep p a b hp (E₂.act_inj _ h1)

theorem actI_surj (hc : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U : S.Obj}
    {f : S.Hom U T} (φ ψ : LocalTorsorMor E₁ E₂ f) : ∃ a : G.Sect U, actI hc φ a = ψ := by
  obtain ⟨W, p, hp, ⟨y⟩⟩ := locsec E₁ f
  obtain ⟨g, hg⟩ := E₂.act_surj (φ.map p rfl y) (ψ.map p rfl y)
  have key : ∀ {V : S.Obj} (q : S.Hom V W) (k' : S.Hom V U) {kf' : S.Hom V T}
      (hq : S.comp q p = k') (hk : S.comp k' f = kf') (pq : S.comp q (S.comp p f) = kf'),
      E₂.act (φ.map k' hk (E₁.presheaf.res q pq y)) (G.res q g) =
        ψ.map k' hk (E₁.presheaf.res q pq y) := by
    intro V q k' kf' hq hk pq
    rw [φ.map_nat q hq hk rfl y, ψ.map_nat q hq hk rfl y, ← hg, E₂.act_nat]
  have hglue : ∀ {W' : S.Obj} (q₁ q₂ : S.Hom W' W), S.comp q₁ p = S.comp q₂ p →
      G.res q₁ g = G.res q₂ g := by
    intro W' q₁ q₂ hq
    have e1 := key q₁ (S.comp q₁ p) rfl rfl (S.comp_assoc q₁ p f).symm
    have e2 := key q₂ (S.comp q₁ p) hq.symm rfl (by rw [← S.comp_assoc, hq])
    have e3 := transfer hc φ ψ (S.comp q₁ p) rfl _
      (E₁.presheaf.res q₁ (S.comp_assoc q₁ p f).symm y) _ e2
    exact E₂.act_inj _ (e1.trans e3.symm)
  obtain ⟨a, ha⟩ := G.sheaf_glue p g hp hglue
  refine ⟨a, mor_ext _ _ ?_⟩
  intro V k kf hk z
  show E₂.act (φ.map k hk z) (G.res k a) = ψ.map k hk z
  obtain ⟨V', q1, q2, hq, hq2⟩ := S.fppf_pullback p k hp
  have h1 : S.comp (S.comp q2 k) f = S.comp q2 kf := by rw [S.comp_assoc, hk]
  apply tsep E₂ q2 hq2 rfl
  rw [E₂.act_nat, ← φ.map_nat (k₁ := S.comp q2 k) q2 rfl h1 hk z,
    ← ψ.map_nat (k₁ := S.comp q2 k) q2 rfl h1 hk z]
  have hga : G.res q2 (G.res k a) = G.res q1 g := by rw [← ha, G.res_comp, G.res_comp, hq]
  rw [hga]
  exact transfer hc φ ψ (S.comp q2 k) h1 _ _ _
    (key q1 (S.comp q2 k) hq h1 (by rw [← S.comp_assoc, hq, S.comp_assoc, hk]))

noncomputable def torI (hc : isCommutativeGroupSheaf G) (E₁ E₂ : GTorsor G T) : GTorsor G T where
  presheaf := isomPresheaf E₁ E₂
  act := fun φ a => actI hc φ a
  act_one := fun φ => actI_one hc φ
  act_mul := fun φ g₁ g₂ => actI_mul hc φ g₁ g₂
  act_nat := fun h hgf φ a => actI_nat hc h hgf φ a
  act_inj := fun {_} {_} φ {_} {_} hab => actI_inj hc φ hab
  act_surj := fun φ ψ => actI_surj hc φ ψ
  fppf_nonempty := by
    obtain ⟨T', u, hu, ⟨x₁⟩, ⟨x₂⟩⟩ := common E₁ E₂
    exact ⟨T', u, hu, ⟨mkMor x₁ x₂⟩⟩

theorem part4 (P : ProperNotion S) :
    isSeparatedBG P G ↔ P.isProper S.base (groupPresheaf G S.base) := by
  constructor
  · intro h
    exact P.proper_of_iso (isoSymm (part1 S.base)) (h S.base _ _)
  · intro hG T₀ E₁ E₂
    obtain ⟨T', u, hu, ⟨I⟩⟩ := part2 E₁ E₂
    have h1 : P.isProper T' (pullbackPresheaf (groupPresheaf G S.base) (S.toBase T')) :=
      P.proper_base_change _ _ hG
    have h2 : P.isProper T' (groupPresheaf G T') := h1
    exact P.proper_fppf_local u _ hu (P.proper_of_iso I h2)

end OMA.H472789

theorem OMA.solution : type_of% @OMA.S_mo_472789.main := by
  intro S P G
  refine ⟨fun T => ⟨OMA.H472789.part1 T⟩, fun T E₁ E₂ => OMA.H472789.part2 E₁ E₂,
    fun hc T E₁ E₂ => ⟨OMA.H472789.torI hc E₁ E₂, rfl⟩, OMA.H472789.part4 P,
    fun hA => ⟨(OMA.H472789.part4 P).mpr hA.2, fun T E₁ E₂ =>
      ⟨(OMA.H472789.part4 P).mpr hA.2 T E₁ E₂, ⟨OMA.H472789.torI hA.1 E₁ E₂, rfl⟩⟩⟩⟩
