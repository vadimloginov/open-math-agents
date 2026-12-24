import OMAStatements.S_arxiv_2303_13454
import Mathlib
-- ID: arxiv-2303.13454
-- UTC: 2026-12-24T13:09:30Z
-- SHA: bba3672571dfb8ac572e557ff963dfd083f62415
-- Model: GPT-6

open OMA.S_arxiv_2303_13454 Multiplicative SemidirectProduct
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13454.main := by
  intro p f hp hf K _ _ _
  intro q hq
  constructor
  · intro m G hG
    let E : TameParamI hq G → ConjQ q G :=
      Quotient.map (evalAtSigma hq G) (by
        rintro a b ⟨x,hx⟩
        exact ⟨x,hx (sigma p)⟩)
    have inj : Function.Injective E := by
      intro a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          intro hab
          obtain ⟨x,hx⟩ := Quotient.exact (show Quotient.mk (conjQSetoid (q := q) G)
            (evalAtSigma hq G a) = Quotient.mk _ (evalAtSigma hq G b) from hab)
          apply Quotient.sound
          refine ⟨x, fun t => ?_⟩
          obtain ⟨n,hn⟩ := a.property.1
          obtain ⟨l,hl⟩ := b.property.1
          let d : PPrime p := ⟨n.val*l.val, Nat.mul_pos n.property.1 l.property.1,
            fun h => (hp.dvd_mul.mp h).elim n.property.2 l.property.2⟩
          let : NeZero d.val := ⟨d.property.1.ne'⟩
          let k := (t.val d).val
          have aux (r : TameWeil p q hq →* G) (u : PPrime p) (hu : u.val ∣ d.val)
              (hr : ∀ z : TameInertia p, z.val u = 0 → r (inl (ofAdd z)) = 1) :
              r (inl (ofAdd t)) = r (inl (ofAdd (sigma p))) ^ k := by
            rw [← map_pow, ← map_pow, ← div_eq_one, ← map_div, ← map_div]
            apply hr (t + -(k • sigma p))
            change t.val u + -(k • (1 : ZMod u.val)) = 0
            rw [nsmul_eq_mul, mul_one, ← t.compat u d hu, ← map_natCast (ZMod.castHom hu (ZMod u.val)) k,
              show (k : ZMod d.val) = t.val d from ZMod.natCast_zmod_val _, add_neg_cancel]
          rw [aux a.val n (dvd_mul_right _ _) hn, aux b.val l (dvd_mul_left _ _) hl,
            ← conj_pow]
          exact congrArg (· ^ k) hx
    refine ⟨Equiv.ofBijective E ⟨inj, ?_⟩, fun _ => rfl⟩
    intro b
    induction b using Quotient.inductionOn with
    | _ s =>
      obtain ⟨s, hs, g, hg⟩ := s
      let M := Matrix (Fin m) (Fin m) K
      let L := Matrix.GeneralLinearGroup (Fin m) K
      let R (a b : L) : Module.End K M :=
        LinearMap.mulRight K (b⁻¹).val * LinearMap.mulLeft K a.val
      have rm (a b c d : L) : R (a*c) (b*d) = R a b * R c d := by
        ext1 X
        change (a.val*c.val)*X*((b*d)⁻¹).val = a.val*(c.val*X*(d⁻¹).val)*(b⁻¹).val
        rw [mul_inv_rev, Units.val_mul]; simp only [mul_assoc]
      have rp (a b : L) (n : ℕ) : R (a^n) (b^n) = R a b ^ n := by
        induction n with
        | zero =>
          simp only [pow_zero]
          ext1 X
          change (1 : M)*X*((1 : L)⁻¹).val = X
          simp
        | succ n ih => rw [pow_succ, pow_succ, rm, ih, pow_succ]
      have fixed (a b : L) (X : M) : R a b X = X ↔ a.val * X = X * b.val := by
        change a.val * X * (b⁻¹).val = X ↔ _
        constructor
        · intro h
          have e := congrArg (fun Y : M => Y * b.val) h
          change a.val * X * (b⁻¹).val * b.val = _ at e
          rwa [mul_assoc _ (b⁻¹).val, Units.inv_mul, mul_one] at e
        · intro h
          rw [h, mul_assoc, Units.mul_inv, mul_one]
      -- For commuting semisimple S and unipotent T, S X = T^n X implies T X = X.
      -- Induct on the nilpotence index of T - 1 on X.
      have split (a b u v : L) (ha : IsSSMat a) (hb : IsSSMat b)
          (hu : IsUnipMat u) (hv : IsUnipMat v)
          (hau : Commute a u) (hbv : Commute b v)
          (n : ℕ) (hn : 0 < n) (X : M) (h : R a b X = (R u v ^ n) X) :
          R u v X = X := by
        let T := R u v
        let S := R a b
        have hc : Commute S T := by
          change R a b * R u v = R u v * R a b
          rw [← rm, ← rm, hau.eq, hbv.eq]
        have nil : IsNilpotent (T - 1) := by
          let D := LinearMap.mulLeft K (u.val - 1) - LinearMap.mulRight K (v.val - 1)
          have hd : IsNilpotent D :=
            (LinearMap.commute_mulLeft_right (R := K) _ _).isNilpotent_sub
              ((LinearMap.isNilpotent_mulLeft_iff K _).mpr hu)
              ((LinearMap.isNilpotent_mulRight_iff K _).mpr hv)
          let B := LinearMap.mulRight K (v⁻¹).val
          have e : T - 1 = D * B := by
            ext1 Y
            change u.val*Y*(v⁻¹).val - Y = (u.val-1)*(Y*(v⁻¹).val) - Y*(v⁻¹).val*(v.val-1)
            simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
            rw [Units.inv_mul, mul_one]
            abel
          have c : Commute D B := by
            change D * B = B * D
            ext1 Y
            change (u.val-1)*(Y*(v⁻¹).val) - Y*(v⁻¹).val*(v.val-1) =
              ((u.val-1)*Y - Y*(v.val-1))*(v⁻¹).val
            simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
            rw [Units.inv_mul, Units.mul_inv]
          rw [e]
          obtain ⟨k,hk⟩ := hd
          exact ⟨k, by rw [c.mul_pow, hk, zero_mul]⟩
        have sem (Y : M) (hy : S (S Y - Y) = S Y - Y) : S Y = Y := by
          obtain ⟨P,d,hP⟩ := ha
          obtain ⟨Q,e,hQ⟩ := hb
          let F (Z : M) := P.val * Z * (Q⁻¹).val
          have eq (Z : M) : Matrix.diagonal (fun i => (d i : K)) * F Z =
              F (S Z) * Matrix.diagonal (fun i => (e i : K)) := by
            rw [← hP, ← hQ]
            change _ = (P.val * (a.val*Z*(b⁻¹).val) * (Q⁻¹).val) * _
            simp only [F, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
            try rw [Units.inv_mul_cancel_left]
          have entry (Z : M) (i j : Fin m) :
              (d i : K) * F Z i j = F (S Z) i j * (e j : K) := by
            simpa using congrArg (fun A : M => A i j) (eq Z)
          have fe : F (S Y) = F Y := by
            ext i j
            have hh := entry (S Y - Y) i j
            rw [hy, show F (S Y - Y) = F (S Y) - F Y by simp [F, mul_sub, sub_mul],
              Matrix.sub_apply] at hh
            have h0 := entry Y i j
            by_cases hde : (d i : K) = e j
            · rw [hde, mul_comm] at h0
              exact (mul_right_cancel₀ (Units.ne_zero _) h0).symm
            · exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((d i : K) - e j) *
                (F (S Y) i j - F Y i j) = 0 by linear_combination hh)).resolve_left (sub_ne_zero.mpr hde))
          have := congrArg (fun Z : M => (P⁻¹).val * Z * Q.val) fe
          simp only [F, ← mul_assoc, Units.inv_mul, one_mul] at this
          simpa only [mul_assoc, Units.inv_mul, mul_one] using this
        obtain ⟨k,hk⟩ := nil
        have hz : ((T - 1)^k) X = 0 := by rw [hk]; rfl
        change S X = (T ^ n) X at h
        change T X = X
        clear hk
        induction k generalizing X with
        | zero =>
          rw [pow_zero, Module.End.one_apply] at hz
          rw [hz, map_zero]
        | succ k ih =>
          let Y := T X - X
          have hy : T Y = Y := by
            apply ih
            swap
            · change S (T X - X) = (T ^ n) (T X - X)
              rw [map_sub, map_sub, ← Module.End.mul_apply, hc.eq, Module.End.mul_apply, h,
                ← Module.End.mul_apply, (Commute.self_pow T n).eq, Module.End.mul_apply]
            · rw [pow_succ, Module.End.mul_apply] at hz
              exact hz
          have iter (l : ℕ) : (T ^ l) X = X + l • Y := by
            induction l with
            | zero => simp
            | succ l il =>
              rw [pow_succ', Module.End.mul_apply, il, map_add, map_nsmul, hy, succ_nsmul]
              dsimp [Y]
              abel
          have sy : S Y = Y := by
            change S (T X - X) = _
            rw [map_sub, ← Module.End.mul_apply, hc.eq, Module.End.mul_apply, h, iter,
              map_add, map_nsmul, hy]
            dsimp [Y]
            abel
          rw [iter] at h
          have hh := sem X (by rw [h, add_sub_cancel_left, map_nsmul, sy])
          rw [hh, eq_comm, add_eq_left] at h
          rw [← Nat.cast_smul_eq_nsmul K] at h
          exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
      have ssp (a : L) (ha : IsSSMat a) (z : ℤ) : IsSSMat (a ^ z) := by
        obtain ⟨P,d,hP⟩ := ha
        let D : (Fin m → K)ˣ := ⟨fun i => (d i : K), fun i => ((d i)⁻¹ : Kˣ),
          by ext i; exact Units.mul_inv _, by ext i; exact Units.inv_mul _⟩
        let j := Units.map (Matrix.diagonalRingHom (Fin m) K).toMonoidHom
        have hD : P * a * P⁻¹ = j D := Units.ext hP
        refine ⟨P, fun i => Units.map (Pi.evalMonoidHom (fun _ : Fin m => K) i) (D ^ z), ?_⟩
        rw [← conj_zpow, hD, ← map_zpow]
        rfl
      have ssn (a : L) (ha : IsSSMat a) (n : ℕ) : IsSSMat (a ^ n) := by
        simpa using ssp a ha n
      have rel (l : ℕ) : g ^ l * s * (g ^ l)⁻¹ = s ^ (q ^ l) := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc g s, ← mul_assoc (g*s) g⁻¹, hg,
            ← mul_assoc, ← conj_pow, ih, ← pow_mul, pow_succ]
      -- Each diagonal entry of a conjugate is an original eigenvalue.
      -- Two powers therefore have the same entire diagonal.
      have per : ∃ k : ℕ, 0 < k ∧ g ^ k * s * (g ^ k)⁻¹ = s := by
        obtain ⟨P,d,hP⟩ := hs
        let C (k : ℕ) : L := P * g.val ^ k * P⁻¹
        have row (k : ℕ) (i : Fin m) : ∃ j, (C k).val i j ≠ 0 := by
          by_contra! h
          have hh := congrArg (fun A : M => A i i) (C k).mul_inv
          simp [Matrix.mul_apply, h] at hh
        choose J hJ using row
        have ent (k : ℕ) (i : Fin m) : (d i : K) ^ (q ^ k) = d (J k i) := by
          have he : C k * (P*s.val*P⁻¹) = (P*s.val*P⁻¹)^(q^k) * C k := by
            rw [conj_pow, show s.val ^ (q^k) = g.val ^ k * s.val * (g.val ^ k)⁻¹ from
              (congrArg Subtype.val (rel k)).symm]
            unfold C
            group
          have he' := congrArg (fun A : L => A.val i (J k i)) he
          change ((C k).val * (P*s.val*P⁻¹).val) i (J k i) =
            (((P*s.val*P⁻¹)^(q^k)).val * (C k).val) i (J k i) at he'
          rw [Units.val_pow_eq_pow_val, hP, Matrix.diagonal_pow, Matrix.mul_diagonal, Matrix.diagonal_mul] at he'
          exact mul_right_cancel₀ (hJ k i) (he'.symm.trans (mul_comm _ _))
        obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite J
        wlog lt : i < j generalizing i j
        · exact this j i hij.symm he.symm (by omega)
        have eq : s ^ (q ^ i) = s ^ (q ^ j) := by
          apply Subtype.ext
          change s.val ^ _ = s.val ^ _
          apply mul_left_cancel (a := P)
          apply mul_right_cancel (b := P⁻¹)
          rw [← conj_pow, ← conj_pow]
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hP,
            Matrix.diagonal_pow, Matrix.diagonal_pow]
          congr 1
          funext l
          exact (ent i l).trans (by rw [he]; exact (ent j l).symm)
        rw [← rel, ← rel] at eq
        refine ⟨j-i, by omega, ?_⟩
        have ee : g ^ j = g ^ i * g ^ (j-i) := by rw [← pow_add, Nat.add_sub_of_le lt.le]
        rw [ee, mul_inv_rev] at eq
        apply mul_left_cancel (a := g ^ i)
        apply mul_right_cancel (b := (g ^ i)⁻¹)
        simpa only [mul_assoc] using eq.symm
      obtain ⟨k,hk,hper⟩ := per
      have hq1 : 1 < q := one_lt_pow₀ hp.one_lt (by omega)
      have hqk : 1 < q^k := one_lt_pow₀ hq1 hk.ne'
      rw [rel] at hper
      have ord : s ^ (q^k-1) = 1 := by rw [pow_sub s hqk.le, hper, pow_one, mul_inv_cancel]
      have hd : ¬ p ∣ q^k-1 := by
        intro h
        have h1 : p ∣ q^k := dvd_pow (dvd_pow_self p (by omega : f ≠ 0)) hk.ne'
        have h2 := Nat.dvd_sub h1 h
        rw [Nat.sub_sub_self hqk.le] at h2
        exact hp.not_dvd_one h2
      let d : PPrime p := ⟨orderOf s, (isOfFinOrder_iff_pow_eq_one.mpr ⟨q^k-1, by omega, ord⟩).orderOf_pos,
        fun h => hd (dvd_trans h (orderOf_dvd_of_pow_eq_one ord))⟩
      let : NeZero d.val := ⟨d.property.1.ne'⟩
      obtain ⟨a,u,ha,hu,hsa,hnu,hc,he⟩ := hG g.val g.property
      let A : G := ⟨a,ha⟩
      -- The unipotent part fixes s because a positive power of g fixes it.
      have ug : R u u s.val.val = s.val.val := by
        have ha' : IsSSMat (a^k)⁻¹ := by simpa using ssp a hsa (-(k : ℤ))
        apply split _ _ _ _ ha' ha' hnu hnu (hc.pow_left k).inv_left (hc.pow_left k).inv_left k hk
        have hh : R (g.val ^ k) (g.val ^ k) s.val.val = s.val.val := by
          exact congrArg (fun z : G => z.val.val) ((rel k).trans hper)
        rw [he, hc.mul_pow, rm, rp u u, Module.End.mul_apply] at hh
        have hh2 := congrArg (R (a^k)⁻¹ (a^k)⁻¹) hh
        rw [← Module.End.mul_apply, ← rm, inv_mul_cancel] at hh2
        rw [(fixed 1 1 _).mpr (by simp)] at hh2
        exact hh2.symm
      have ag : A * s * A⁻¹ = s ^ q := by
        rw [← hg]
        apply Subtype.ext
        change a * s.val * a⁻¹ = g.val * s.val * g.val⁻¹
        have uu : u * s.val * u⁻¹ = s.val := Units.ext ug
        rw [he, mul_inv_rev]
        rw [mul_assoc a u, mul_assoc a (u * s.val), ← mul_assoc (u * s.val), uu, ← mul_assoc]
      let N : Multiplicative (TameInertia p) →* G :=
        { toFun := fun x => s ^ (x.toAdd.val d).val
          map_one' := by change s ^ (0 : ZMod d.val).val = 1; simp
          map_mul' := by
            intro x y
            change s ^ (x.toAdd.val d + y.toAdd.val d).val = _
            rw [ZMod.val_add, ← pow_add]
            exact pow_mod_orderOf s _ }
      let F : Multiplicative ℤ →* G :=
        { toFun := fun z => A ^ (-z.toAdd)
          map_one' := by simp
          map_mul' := by intro x y; simp only [toAdd_mul, neg_add, zpow_add] }
      let U : Subgroup (Multiplicative ℤ) :=
        { carrier := {z | ∀ x, N (frobAction hq z x) = F z * N x * (F z)⁻¹}
          one_mem' := by intro x; simp
          mul_mem' := by
            intro i j hi hj x
            rw [map_mul, MulAut.mul_apply, hi, hj, map_mul]
            group
          inv_mem' := by
            intro i hi x
            have hh := hi (frobAction hq i⁻¹ x)
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at hh
            rw [map_inv F, hh]
            group }
      have gen : ofAdd (-1 : ℤ) ∈ U := by
        intro x
        have ac : frobAction hq (ofAdd (-1 : ℤ)) x = x ^ q := by
          simp only [frobAction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
            zpow_neg_one, inv_inv]
          change ofAdd (mulQEquiv hq x.toAdd) = ofAdd (q • x.toAdd)
          congr 1
          change TameInertia.mk _ _ = TameInertia.mk _ _
          congr 1; funext n
          simp [nsmul_eq_mul]
        rw [ac, map_pow, show F (ofAdd (-1 : ℤ)) = A by simp [F]]
        change (s ^ (x.toAdd.val d).val) ^ q = A * s ^ (x.toAdd.val d).val * A⁻¹
        rw [← conj_pow, ag, ← pow_mul, ← pow_mul, Nat.mul_comm]
      have compat (z : Multiplicative ℤ) :
          N.comp (frobAction hq z).toMonoidHom = (MulAut.conj (F z)).toMonoidHom.comp N := by
        have hz : z ∈ U := by
          have hh := U.zpow_mem gen (-z.toAdd)
          rw [← ofAdd_zsmul, zsmul_eq_mul] at hh
          change ofAdd ((-z.toAdd) * (-1 : ℤ)) ∈ U at hh
          rw [neg_mul_neg, mul_one, ofAdd_toAdd] at hh
          exact hh
        exact MonoidHom.ext (fun x => hz x)
      let r : TameWeil p q hq →* G := SemidirectProduct.lift N F compat
      have tame : IsTameParam hq G r := by
        constructor
        · refine ⟨d, fun x hx => ?_⟩
          unfold r
          rw [SemidirectProduct.lift_inl]
          change s ^ (x.val d).val = 1
          rw [hx, ZMod.val_zero, pow_zero]
        intro w
        -- Repeated inertia coordinates give a power in the Frobenius image.
        have existsPow : ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, r w ^ n = A ^ z := by
          let J (i : ℕ) := (w^i).left.toAdd.val d
          obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite J
          wlog lt : i < j generalizing i j
          · exact this j i hij.symm heq.symm (by omega)
          let z (i : ℕ) := -(w^i).right.toAdd
          have ee (l : ℕ) : r w ^ l = s ^ (J l).val * A ^ z l := by rw [← map_pow]; rfl
          refine ⟨j-i, by omega, z j - z i, ?_⟩
          apply mul_left_cancel (a := r w ^ i)
          rw [pow_mul_pow_sub _ lt.le, ee, ee, heq, mul_assoc, ← zpow_add]
          congr 2
          omega
        obtain ⟨n,hn,z,hz⟩ := existsPow
        obtain ⟨b,v,_,_,hb,hv,cb,eb⟩ := hG (r w).val (r w).property
        have hw : IsSSMat ((r w).val ^ n) := by
          have e : (r w).val ^ n = a ^ z := congrArg Subtype.val hz
          rw [e]
          exact ssp a hsa z
        have cv : Commute (r w).val v := by rw [eb]; exact cb.mul_left (Commute.refl _)
        have hv1 : IsUnipMat (1 : L) := by simp [IsUnipMat]
        have hvv : R v 1 1 = 1 := by
          apply split _ _ _ _ hw (ssn b hb n) hv hv1 (cv.pow_left n) (Commute.one_right _) n hn
          rw [← rp, eb, cb.mul_pow, cb.pow_pow n n |>.eq, one_pow]
          change (v^n*b^n).val * 1 * ((b^n)⁻¹).val = (v^n).val * 1 * ((1 : L)⁻¹).val
          rw [Units.val_mul, mul_one, mul_one, mul_assoc, Units.mul_inv, inv_one, Units.val_one]
        have ev : v = 1 := Units.ext (by simpa using (fixed v 1 1).mp hvv)
        rw [eb, ev, mul_one]
        exact hb
      refine ⟨Quotient.mk _ ⟨r,tame⟩, Quotient.sound ⟨1, ?_⟩⟩
      change 1 * r (inl (ofAdd (sigma p))) * 1⁻¹ = s
      unfold r
      rw [one_mul, inv_one, mul_one, SemidirectProduct.lift_inl]
      change s ^ (1 : ZMod d.val).val = s
      rw [← Nat.cast_one, ZMod.val_natCast, pow_mod_orderOf, pow_one]
  · intro m₁ m₂ H G eH eG hH hG ρ hρ r
    rw [hG, hH]
    rfl
