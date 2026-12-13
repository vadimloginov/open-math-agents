import OMAStatements.S_mo_337943
import Mathlib

-- Problem: mo-337943
-- Upstream: https://mathoverflow.net/questions/337943
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)





namespace OMA.Aux_mo_337943
open OMA.S_mo_337943

theorem transfer {M N : SetModel} (e : TransSubmodel M N) {b n f}
    (h : IsLevy b n f) :
    (n = 0 ∨ n = 1 ∧ b = true → UpwardAbsolute e f) ∧
    (n = 0 ∨ n = 1 ∧ b = false → DownwardAbsolute e f) := by
  have E (x : M.Dom) (v : Nat → M.Dom) :
      (fun i => e.embed (consEnv x v i)) = consEnv (e.embed x) (fun i => e.embed (v i)) := by
    funext i
    cases i <;> rfl
  induction h with
  | eq => simp only [UpwardAbsolute, DownwardAbsolute, Sat]; exact ⟨fun _ _ => congrArg _, fun _ _ => e.injective⟩
  | mem => simp only [UpwardAbsolute, DownwardAbsolute, Sat]; exact ⟨fun _ _ => e.mem_iff.mp, fun _ _ => e.mem_iff.mpr⟩
  | bot | top => constructor <;> intro _ _ h <;> exact h
  | neg_flip _ ih =>
    constructor
    · intro h v
      simp only [Sat]
      exact mt (ih.2 (by simpa using h) v)
    · intro h v
      simp only [Sat]
      exact mt (ih.1 (by simpa using h) v)
  | and _ _ a c =>
    constructor <;> intro h v <;> simp only [Sat]
    · exact And.imp (a.1 h v) (c.1 h v)
    · exact And.imp (a.2 h v) (c.2 h v)
  | bEx k _ ih =>
    constructor <;> intro h v <;> simp only [Sat]
    · rintro ⟨x, hx, p⟩
      exact ⟨_, e.mem_iff.mp hx, by simpa only [E] using ih.1 h _ p⟩
    · rintro ⟨y, hy, p⟩
      obtain ⟨x, rfl⟩ := e.transitive hy
      exact ⟨x, e.mem_iff.mpr hy, ih.2 h _ (by rw [E]; exact p)⟩
  | bAll k _ ih =>
    constructor <;> intro h v <;> simp only [Sat]
    · intro p y hy
      obtain ⟨x, rfl⟩ := e.transitive hy
      simpa only [E] using ih.1 h _ (p x (e.mem_iff.mpr hy))
    · intro p x hx
      apply ih.2 h
      rw [E]
      exact p _ (e.mem_iff.mp hx)
  | lift _ ih => exact ⟨fun h => ih.1 (.inl (by omega)), fun h => ih.2 (.inl (by omega))⟩
  | ex _ ih =>
    constructor
    · intro h v
      simp only [Sat]
      rintro ⟨x, p⟩
      exact ⟨e.embed x, by simpa only [E] using ih.1 h _ p⟩
    · simp
  | all _ ih =>
    constructor
    · simp
    · intro h v
      simp only [Sat]
      intro p x
      apply ih.2 h
      rw [E]
      exact p _

def up (r : Nat → Nat) : Nat → Nat := consEnv 0 (fun i => r i + 1)

def ren (r : Nat → Nat) : SetForm → SetForm
  | .eq i j => .eq (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .bot => .bot
  | .top => .top
  | .neg f => .neg (ren r f)
  | .and f g => .and (ren r f) (ren r g)
  | .bEx k f => .bEx (r k) (ren (up r) f)
  | .bAll k f => .bAll (r k) (ren (up r) f)
  | .ex f => .ex (ren (up r) f)
  | .all f => .all (ren (up r) f)

theorem level {b n f} (h : IsLevy b n f) (r : Nat → Nat) : IsLevy b n (ren r f) := by
  induction h generalizing r with
  | eq => exact .eq ..
  | mem => exact .mem ..
  | bot => exact .bot ..
  | top => exact .top ..
  | neg_flip _ ih => exact .neg_flip (ih r)
  | and _ _ a c => exact .and (a r) (c r)
  | bEx k _ ih => exact .bEx (r k) (ih (up r))
  | bAll k _ ih => exact .bAll (r k) (ih (up r))
  | lift _ ih => exact .lift (ih r)
  | ex _ ih => exact .ex (ih (up r))
  | all _ ih => exact .all (ih (up r))

theorem satRen (M : SetModel) (r : Nat → Nat) (f : SetForm) (v : Nat → M.Dom) :
    Sat M (ren r f) v ↔ Sat M f (fun i => v (r i)) := by
  have E (x : M.Dom) (w : Nat → M.Dom) (s : Nat → Nat) :
      (fun i => consEnv x w (up s i)) = consEnv x (fun i => w (s i)) := by
    funext i
    cases i <;> rfl
  induction f generalizing r v <;> simp only [ren, Sat, *]

theorem raiseLevel {b f} (h : IsLevy b 1 f) (n : Nat) : IsLevy b (n+1) f := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .lift ih

end OMA.Aux_mo_337943

open OMA.S_mo_337943 OMA.Aux_mo_337943

theorem OMA.solution : type_of% @OMA.S_mo_337943.main := by
  constructor
  · intro M N e
    refine ⟨fun _ _ h v => ⟨(transfer e h).1 (.inl rfl) v, (transfer e h).2 (.inl rfl) v⟩,
      fun _ h => (transfer e h).1 (.inr ⟨rfl, rfl⟩),
      fun _ h => (transfer e h).2 (.inr ⟨rfl, rfl⟩), ?_⟩
    rintro T f m t ⟨⟨a, ha, ea⟩, c, hc, ec⟩ v
    constructor
    · exact fun p => (ea N t _).mpr ((transfer e ha).1 (.inr ⟨rfl, rfl⟩) v ((ea M m v).mp p))
    · exact fun p => (ec M m v).mpr ((transfer e hc).2 (.inr ⟨rfl, rfl⟩) v ((ec N t _).mp p))
  rintro T C n s M U ⟨⟨a, ha, ea⟩, c, hc, ec⟩ noS m yesS ⟨hu, univ⟩
  let d (i : Nat) := ren (fun _ => i) U
  let g := SetForm.and (d 0) (.neg (d 1))
  have hg (b : Bool) : IsLevy b (n+1) g :=
    .and (.lift (level hu _)) (.lift (IsLevy.neg_flip (b := false) (level hu _)))
  refine ⟨.and s g, ⟨⟨.and a g, .and (raiseLevel ha n) (hg true), ?_⟩,
    ⟨.and c g, .and (raiseLevel hc n) (hg false), ?_⟩⟩, ?_⟩
  · intro A t v
    simp only [Sat, ea A t v]
  · intro A t v
    simp only [Sat, ec A t v]
  have diag (x y : M.Dom) :
      Sat M (.and s g) (env2 x y) ↔ Sat M U (env2 x x) ∧ ¬ Sat M U (env2 y y) := by
    have same (z : M.Dom) : env2 z z = fun _ => z := by
      funext i
      cases i <;> rfl
    simp only [g, d, Sat, yesS, true_and, satRen, same x, same y]
    rfl
  obtain ⟨p⟩ := M.nonempty
  obtain ⟨t, ht⟩ := univ .top (.top ..) p
  obtain ⟨f, hf⟩ := univ .bot (.bot ..) p
  have pos : Sat M U (env2 t t) := (ht t).mpr (by simp [Sat])
  have neg : ¬ Sat M U (env2 f f) := by rw [hf]; simp [Sat]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, hq, eq⟩
    let r : Nat → Nat := consEnv 1 (fun _ => 0)
    obtain ⟨z, hz⟩ := univ _ (level hq r) t
    have swap : (fun i => env2 z t (r i)) = env2 t z := by
      funext i
      cases i <;> rfl
    specialize hz z
    rw [satRen, swap, ← eq M m, diag, and_iff_right pos] at hz
    exact iff_not_self hz
  · rintro ⟨q, hq, eq⟩
    obtain ⟨z, hz⟩ := univ (.neg q) (.neg_flip hq) f
    specialize hz z
    rw [Sat, ← eq M m, diag, and_iff_left neg] at hz
    exact iff_not_self hz
  · intro A B e ca cb ma mb v
    simp only [Sat, noS A ca ma v, noS B cb mb _, false_and]
