import OMAStatements.S_oeis_a135064

-- Problem: A135064: Numbers n such that the quintic polynomial x^5 - 10*n*x^2 - 24*n has Galois group A_5 over rationals.
-- Upstream: statements/oeis-a135064.lean (declaration OMA.S_oeis_a135064.main)
-- Credit: @queelius

namespace OMA.A135064

open Polynomial OMA.S_oeis_a135064

/-! ### Section 1: Pell / Odd-Indexed Lucas Classification -/

lemma fib_step (k : ℕ) :
    Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) ∧
    Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k) + 2 * Nat.fib (2 * k + 1) := by
  constructor
  · rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.fib_add_two]
  · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.fib_add_two,
        show 2 * k + 1 + 1 = 2 * k + 2 by omega, Nat.fib_add_two]
    omega

lemma fib_identity (k : ℕ) :
    Nat.fib (2 * k) ^ 2 + Nat.fib (2 * k) * Nat.fib (2 * k + 1) + 1 =
      Nat.fib (2 * k + 1) ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [(fib_step k).1, (fib_step k).2]
    nlinarith only [ih]

lemma pell_descend (a b : ℕ) (h : a ^ 2 + a * b + 1 = b ^ 2) :
    ∃ k, a = Nat.fib (2 * k) ∧ b = Nat.fib (2 * k + 1) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      have hsq : b * b = 1 := by simpa [pow_two] using h.symm
      have hb : b = 1 := Nat.eq_one_of_mul_eq_one_left hsq
      exact ⟨0, rfl, by simpa using hb⟩
    have hab : a < b := by
      by_contra! hba
      nlinarith [Nat.mul_self_le_mul_self hba]
    have hupper : b ≤ 2 * a := by
      by_contra! hba
      nlinarith [show 2 ≤ b by omega,
        Nat.mul_le_mul_right b (show 2 * a + 1 ≤ b by omega),
        Nat.mul_le_mul_left a (show a + 1 ≤ b by omega)]
    let c := 2 * a - b
    let d := b - a
    have hsmall : c < a := by dsimp [c]; omega
    have ha' : a = c + d := by dsimp [c, d]; omega
    have hb' : b = c + 2 * d := by dsimp [c, d]; omega
    have hprev : c ^ 2 + c * d + 1 = d ^ 2 := by
      rw [ha', hb'] at h
      nlinarith only [h]
    obtain ⟨k, hck, hdk⟩ := ih c hsmall d hprev
    exact ⟨k + 1, by rw [ha', hck, hdk, (fib_step k).1],
      by rw [hb', hck, hdk, (fib_step k).2]⟩

lemma pell_pair_iff {n m : ℕ} (hn : 0 < n) :
    n ^ 2 + 4 = 5 * m ^ 2 ↔
      ∃ k : ℕ, n = Nat.fib (2 * k) + Nat.fib (2 * k + 2) ∧
        m = Nat.fib (2 * k + 1) := by
  constructor
  · intro h
    have hmn : m ≤ n := by
      by_contra! hnm
      nlinarith [Nat.mul_self_le_mul_self hnm.le,
        Nat.mul_self_le_mul_self (show 2 ≤ m by omega)]
    have hpar : Even n ↔ Even m := by
      have hh := Iff.of_eq (congrArg (fun x : ℕ => Even x) h)
      simpa [parity_simps] using hh
    rw [Nat.even_iff, Nat.even_iff] at hpar
    let a := (n - m) / 2
    have hn' : n = 2 * a + m := by dsimp [a]; omega
    have haux : a ^ 2 + a * m + 1 = m ^ 2 := by
      rw [hn'] at h
      nlinarith only [h]
    obtain ⟨k, hak, hmk⟩ := pell_descend a m haux
    refine ⟨k, ?_, hmk⟩
    rw [hn', hak, hmk, Nat.fib_add_two]
    omega
  · rintro ⟨k, rfl, rfl⟩
    rw [Nat.fib_add_two]
    nlinarith only [fib_identity k]

lemma lucas_odd_eq_four_iff (k : ℕ) :
    Nat.fib (2 * k) + Nat.fib (2 * k + 2) = 4 ↔ k = 1 := by
  constructor
  · intro h
    match k with
    | 0 => norm_num [Nat.fib] at h
    | 1 => rfl
    | k + 2 =>
      have hge : 8 ≤ Nat.fib (2 * (k + 2) + 2) := by
        have hm := Nat.fib_mono (show 6 ≤ 2 * (k + 2) + 2 by omega)
        have h6 : Nat.fib 6 = 8 := by decide
        omega
      omega
  · rintro rfl; decide

/-! ### Section 2: Irreducibility of quintic n for odd Lucas numbers -/

noncomputable def quinticZ (n : ℕ) : ℤ[X] :=
  X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ))

noncomputable def quinticMod (p : ℕ) (a : ZMod p) : (ZMod p)[X] :=
  X ^ 5 - C (10 * a) * X ^ 2 - C (24 * a)

lemma quinticZ_monic (n : ℕ) : (quinticZ n).Monic := by
  unfold quinticZ
  have h1 : (X ^ 5 : ℤ[X]).Monic := monic_X_pow 5
  have hdeg : (C (10 * (n : ℤ)) * X ^ 2 + C (24 * (n : ℤ)) : ℤ[X]).degree < (X ^ 5 : ℤ[X]).degree := by
    rw [degree_X_pow]
    calc (C (10 * (n : ℤ)) * X ^ 2 + C (24 * (n : ℤ)) : ℤ[X]).degree
        ≤ max (C (10 * (n : ℤ)) * X ^ 2 : ℤ[X]).degree (C (24 * (n : ℤ)) : ℤ[X]).degree := degree_add_le _ _
      _ ≤ max 2 0 := max_le_max (le_trans (degree_C_mul_X_pow_le 2 _) le_rfl) degree_C_le
      _ < 5 := by decide
  simpa [sub_sub] using h1.sub_of_left hdeg

lemma quinticZ_map_rat (n : ℕ) :
    (quinticZ n).map (Int.castRingHom ℚ) = quintic n := by
  simp [quinticZ, quintic, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, C_mul, C_ofNat]

lemma quinticZ_map_zmod (n p : ℕ) :
    (quinticZ n).map (Int.castRingHom (ZMod p)) = quinticMod p (n : ZMod p) := by
  simp [quinticZ, quinticMod, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, C_mul, C_ofNat]

lemma quinticMod_natDegree (p : ℕ) [Fact p.Prime] (a : ZMod p) : (quinticMod p a).natDegree = 5 := by
  have _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · dsimp [quinticMod]; compute_degree
  · simp only [quinticMod, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
    norm_num

def irredNatCheck (p a : ℕ) : Bool :=
  let linOk := (List.range p).all fun x =>
    (x ^ 5 + (p - (10 * a) % p) * x ^ 2 + (p - (24 * a) % p)) % p != 0
  let quadOk := (List.range p).all fun c =>
    (List.range p).all fun d =>
      let r1 := (c ^ 4 + (p - (3 * c ^ 2 * d) % p) + d ^ 2 + 10 * a * c) % p
      let r0 := (c ^ 3 * d + (p - (2 * c * d ^ 2) % p) + 10 * a * d + (p - (24 * a) % p)) % p
      (r1 != 0) || (r0 != 0)
  linOk && quadOk

lemma zmod_eq_zero_of_nat_mod {p : ℕ} [Fact p.Prime] (m : ℕ) (h : (m : ZMod p) = 0) : m % p = 0 :=
  Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff m p).mp h)

lemma quinticMod_irreducible_of_natCheck {p a : ℕ} [Fact p.Prime]
    (hchk : irredNatCheck p a = true) : Irreducible (quinticMod p (a : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hdeg5 : (quinticMod p (a : ZMod p)).natDegree = 5 := quinticMod_natDegree p (a : ZMod p)
  have hne0 : quinticMod p (a : ZMod p) ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg5; omega
  have hnu : ¬ IsUnit (quinticMod p (a : ZMod p)) := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  simp only [irredNatCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne,
    Bool.or_eq_true] at hchk
  rcases hchk with ⟨hlin, hquad⟩
  refine ⟨hnu, fun g h hgh => ?_⟩
  by_contra! hboth
  rcases hboth with ⟨hgnu, hhnu⟩
  have hg0 : g ≠ 0 := by intro e; subst e; simp at hgh; exact hne0 hgh
  have hh0 : h ≠ 0 := by intro e; subst e; simp at hgh; exact hne0 hgh
  have hgpos : 1 ≤ g.natDegree := by
    by_contra! hle
    have h0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hgnu hg0
    exact hgnu (isUnit_C.mpr (Ne.isUnit (by simpa using hg0)))
  have hhpos : 1 ≤ h.natDegree := by
    by_contra! hle
    have h0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hhnu hh0
    exact hhnu (isUnit_C.mpr (Ne.isUnit (by simpa using hh0)))
  have hsum : g.natDegree + h.natDegree = 5 := by
    rw [← natDegree_mul hg0 hh0, ← hgh, hdeg5]
  have hex : ∃ q : (ZMod p)[X], q ∣ quinticMod p (a : ZMod p) ∧ (q.natDegree = 1 ∨ q.natDegree = 2) := by
    by_cases hle : g.natDegree ≤ 2
    · exact ⟨g, ⟨h, hgh⟩, by omega⟩
    · exact ⟨h, ⟨g, by rw [mul_comm, hgh]⟩, by omega⟩
  rcases hex with ⟨q, ⟨r, hr⟩, hqdeg⟩
  have hq0 : q ≠ 0 := by intro e; subst e; simp at hr; exact hne0 hr
  let lc := q.leadingCoeff
  have hlc0 : lc ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  let qm := C lc⁻¹ * q
  have hqm_monic : qm.Monic := by
    simp only [qm, Monic, leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ hlc0
  have hqm_deg : qm.natDegree = q.natDegree := natDegree_C_mul (inv_ne_zero hlc0)
  have hqm_dvd : qm ∣ quinticMod p (a : ZMod p) := by
    refine ⟨C lc * r, ?_⟩
    rw [hr]
    have : C lc⁻¹ * q * (C lc * r) = C (lc⁻¹ * lc) * (q * r) := by rw [map_mul]; ring
    rw [this, inv_mul_cancel₀ hlc0, map_one, one_mul]
  have hneg_cast : ∀ m : ℕ, ((p - m % p : ℕ) : ZMod p) = -(m : ZMod p) := by
    intro m
    have hle : m % p ≤ p := (Nat.mod_lt m hp_pos).le
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  rcases hqdeg with hq1 | hq2
  · rw [← hqm_deg] at hq1
    have hqm_c1 : qm.coeff 1 = 1 := by
      have := hqm_monic.leadingCoeff; rw [leadingCoeff, hq1] at this; exact this
    have hqm_form : qm = X + C (qm.coeff 0) := by
      ext i
      rcases i with _ | _ | i
      · simp
      · simp [hqm_c1]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : qm.natDegree < i + 2)]
        simp [coeff_X]
    let x := -qm.coeff 0
    have hroot : (quinticMod p (a : ZMod p)).eval x = 0 := by
      rcases hqm_dvd with ⟨s, hs⟩
      rw [hs, eval_mul, hqm_form, eval_add, eval_X, eval_C]
      simp [x]
    have hbad : x ^ 5 - 10 * (a : ZMod p) * x ^ 2 - 24 * (a : ZMod p) = 0 := by
      simpa [quinticMod, eval_sub, eval_mul, eval_pow, eval_X, eval_C] using hroot
    let xn := x.val
    have hxn_lt : xn < p := ZMod.val_lt x
    have hxn_cast : (xn : ZMod p) = x := ZMod.natCast_zmod_val x
    have hcast0 : ((xn ^ 5 + (p - (10 * a) % p) * xn ^ 2 + (p - (24 * a) % p) : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [hneg_cast (10 * a), hneg_cast (24 * a), hxn_cast]
      push_cast
      linear_combination hbad
    exact hlin xn hxn_lt (zmod_eq_zero_of_nat_mod _ hcast0)
  · rw [← hqm_deg] at hq2
    have hqm_c2 : qm.coeff 2 = 1 := by
      have := hqm_monic.leadingCoeff; rw [leadingCoeff, hq2] at this; exact this
    let c := qm.coeff 1
    let d := qm.coeff 0
    have hqm_form : qm = X ^ 2 + C c * X + C d := by
      ext i
      rcases i with _ | _ | _ | i
      · simp [d]
      · simp [c]
      · simp [hqm_c2]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : qm.natDegree < i + 3)]
        simp [coeff_X_pow]
    let r1 : ZMod p := c ^ 4 - 3 * c ^ 2 * d + d ^ 2 + 10 * (a : ZMod p) * c
    let r0 : ZMod p := c ^ 3 * d - 2 * c * d ^ 2 + 10 * (a : ZMod p) * d - 24 * (a : ZMod p)
    let rem : (ZMod p)[X] := C r1 * X + C r0
    let quo : (ZMod p)[X] :=
      X ^ 3 - C c * X ^ 2 + C (c ^ 2 - d) * X + C (-c ^ 3 + 2 * c * d - 10 * (a : ZMod p))
    have hdiv_id : quinticMod p (a : ZMod p) = qm * quo + rem := by
      rw [hqm_form]
      dsimp only [quinticMod, quo, rem, r1, r0]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
      ring
    have hqm_dvd_rem : qm ∣ rem := by
      rcases hqm_dvd with ⟨s, hs⟩
      refine ⟨s - quo, ?_⟩
      linear_combination -hdiv_id + hs
    have hrem0 : rem = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hqm_dvd_rem hne
      have hrem_deg : rem.natDegree ≤ 1 := by dsimp [rem]; compute_degree
      omega
    have hr1 : r1 = 0 := by
      have := congrArg (fun P : (ZMod p)[X] => P.coeff 1) hrem0
      simpa [rem] using this
    have hr0 : r0 = 0 := by
      have := congrArg (fun P : (ZMod p)[X] => P.coeff 0) hrem0
      simpa [rem] using this
    let cn := c.val
    let dn := d.val
    have hcn_lt : cn < p := ZMod.val_lt c
    have hdn_lt : dn < p := ZMod.val_lt d
    have hcn_cast : (cn : ZMod p) = c := ZMod.natCast_zmod_val c
    have hdn_cast : (dn : ZMod p) = d := ZMod.natCast_zmod_val d
    have hr1_cast : ((cn ^ 4 + (p - (3 * cn ^ 2 * dn) % p) + dn ^ 2 + 10 * a * cn : ℕ) : ZMod p) = 0 := by
      push_cast; rw [hneg_cast (3 * cn ^ 2 * dn)]; push_cast; rw [hcn_cast, hdn_cast]; linear_combination hr1
    have hr0_cast : ((cn ^ 3 * dn + (p - (2 * cn * dn ^ 2) % p) + 10 * a * dn + (p - (24 * a) % p) : ℕ) : ZMod p) = 0 := by
      push_cast; rw [hneg_cast (2 * cn * dn ^ 2), hneg_cast (24 * a)]; push_cast; rw [hcn_cast, hdn_cast]; linear_combination hr0
    rcases hquad cn hcn_lt dn hdn_lt with h1 | h2
    · exact h1 (zmod_eq_zero_of_nat_mod _ hr1_cast)
    · exact h2 (zmod_eq_zero_of_nat_mod _ hr0_cast)

lemma quintic_irreducible_of_mod {n p a : ℕ} [Fact p.Prime]
    (hmod : (n : ZMod p) = (a : ZMod p))
    (hchk : irredNatCheck p a = true) : Irreducible (quintic n) := by
  have hirr_mod : Irreducible ((quinticZ n).map (Int.castRingHom (ZMod p))) := by
    rw [quinticZ_map_zmod, hmod]
    exact quinticMod_irreducible_of_natCheck hchk
  have hmon : (quinticZ n).Monic := quinticZ_monic n
  have hirr_int : Irreducible (quinticZ n) := by
    refine ⟨fun hu => hirr_mod.not_isUnit (hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))), fun g h hgh => ?_⟩
    have hmap : (quinticZ n).map (Int.castRingHom (ZMod p)) =
        g.map (Int.castRingHom (ZMod p)) * h.map (Int.castRingHom (ZMod p)) := by
      rw [hgh, Polynomial.map_mul]
    have hg_mon_unit : IsUnit g.leadingCoeff := by
      have : g.leadingCoeff * h.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hgh]; exact hmon.leadingCoeff
      exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
    have hh_mon_unit : IsUnit h.leadingCoeff := by
      have : h.leadingCoeff * g.leadingCoeff = 1 := by
        rw [mul_comm, ← leadingCoeff_mul, ← hgh]; exact hmon.leadingCoeff
      exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
    have hg_deg : (g.map (Int.castRingHom (ZMod p))).natDegree = g.natDegree := by
      refine le_antisymm natDegree_map_le (le_natDegree_of_ne_zero ?_)
      rw [coeff_map]
      intro h0
      have hu : IsUnit ((Int.castRingHom (ZMod p)) g.leadingCoeff) := hg_mon_unit.map _
      rw [leadingCoeff, h0] at hu
      exact not_isUnit_zero hu
    have hh_deg : (h.map (Int.castRingHom (ZMod p))).natDegree = h.natDegree := by
      refine le_antisymm natDegree_map_le (le_natDegree_of_ne_zero ?_)
      rw [coeff_map]
      intro h0
      have hu : IsUnit ((Int.castRingHom (ZMod p)) h.leadingCoeff) := hh_mon_unit.map _
      rw [leadingCoeff, h0] at hu
      exact not_isUnit_zero hu
    rcases hirr_mod.isUnit_or_isUnit hmap with hgu | hhu
    · left
      have h0 : g.natDegree = 0 := by rw [← hg_deg]; exact natDegree_eq_zero_of_isUnit hgu
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (by simpa [leadingCoeff, h0] using hg_mon_unit)
    · right
      have h0 : h.natDegree = 0 := by rw [← hh_deg]; exact natDegree_eq_zero_of_isUnit hhu
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (by simpa [leadingCoeff, h0] using hh_mon_unit)
  rw [← quinticZ_map_rat]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hmon.isPrimitive).mp hirr_int

def lucasNatMod (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % p, 4 % p)
  | k + 1 => let (a, b) := lucasNatMod p k; (b, (3 * b + p - a % p) % p)

lemma lucas_odd_rec (k : ℕ) :
    (Nat.fib (2 * (k + 2)) + Nat.fib (2 * (k + 2) + 2)) +
      (Nat.fib (2 * k) + Nat.fib (2 * k + 2)) =
    3 * (Nat.fib (2 * (k + 1)) + Nat.fib (2 * (k + 1) + 2)) := by
  have h2 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := Nat.fib_add_two
  have h6 : Nat.fib (2 * k + 6) = Nat.fib (2 * k + 4) + Nat.fib (2 * k + 5) := Nat.fib_add_two
  have e1 : 2 * (k + 2) + 2 = 2 * k + 6 := by omega
  have e2 : 2 * (k + 2) = 2 * k + 4 := by omega
  have e3 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
  have e4 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [e1, e2, e3, e4]
  omega

lemma lucasNatMod_cast {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ((lucasNatMod p k).1 : ZMod p) = ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ZMod p) ∧
    ((lucasNatMod p k).2 : ZMod p) = ((Nat.fib (2 * (k + 1)) + Nat.fib (2 * (k + 1) + 2) : ℕ) : ZMod p) := by
  induction k with
  | zero =>
    simp only [lucasNatMod, Nat.mul_zero, Nat.zero_add, ZMod.natCast_mod]
    have h0 : Nat.fib 0 + Nat.fib 2 = 1 := by decide
    have h1 : Nat.fib 2 + Nat.fib 4 = 4 := by decide
    rw [h0, h1]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp only [lucasNatMod]
    refine ⟨ih.2, ?_⟩
    rw [ZMod.natCast_mod]
    have hle : (lucasNatMod p k).1 % p ≤ 3 * (lucasNatMod p k).2 + p := by
      have := Nat.mod_lt (lucasNatMod p k).1 hp; omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero, ZMod.natCast_mod,
        ih.1, ih.2]
    have hr := congrArg (fun x : ℕ => (x : ZMod p)) (lucas_odd_rec k)
    have hkk : k + 1 + 1 = k + 2 := by omega
    rw [hkk]
    push_cast at hr ⊢
    linear_combination -hr

lemma lucasNatMod_periodic {p per : ℕ} (hper : lucasNatMod p per = (1 % p, 4 % p)) (k : ℕ) :
    lucasNatMod p (k + per) = lucasNatMod p k := by
  induction k with
  | zero => simpa [lucasNatMod] using hper
  | succ k ih =>
    rw [show k + 1 + per = (k + per) + 1 by omega]
    simp only [lucasNatMod, ih]

lemma lucasNatMod_mod {p per : ℕ} (hpos : 0 < per) (hper : lucasNatMod p per = (1 % p, 4 % p)) (k : ℕ) :
    lucasNatMod p k = lucasNatMod p (k % per) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlt : k < per
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : k - per < k := by omega
      have h1 : k = (k - per) + per := by omega
      rw [h1, lucasNatMod_periodic hper, ih (k - per) hsub]
      congr 1; rw [Nat.add_mod_right]

lemma irred_cover_17 :
    (lucasNatMod 17 18 == (1, 4)) &&
    ((List.range 18).all fun i =>
      (i % 9 == 0) || (i % 9 == 4) || (i % 9 == 8) ||
      irredNatCheck 17 (lucasNatMod 17 i).1) = true := by decide

lemma irred_cover_19 :
    (lucasNatMod 19 9 == (1, 4)) &&
    ((List.range 9).all fun i =>
      !(i == 0 || i == 8) || irredNatCheck 19 (lucasNatMod 19 i).1) = true := by decide

lemma irred_cover_23 :
    (lucasNatMod 23 24 == (1, 4)) &&
    ((List.range 24).all fun i =>
      !(i % 3 == 1) || irredNatCheck 23 (lucasNatMod 23 i).1) = true := by decide

lemma quintic_irreducible_lucas (k : ℕ) :
    Irreducible (quintic (Nat.fib (2 * k) + Nat.fib (2 * k + 2))) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h17 := irred_cover_17
  have h19 := irred_cover_19
  have h23 := irred_cover_23
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h17 h19 h23
  by_cases h9 : k % 9 = 0 ∨ k % 9 = 8
  · apply quintic_irreducible_of_mod (p := 19) (a := (lucasNatMod 19 (k % 9)).1)
    · rw [← (lucasNatMod_cast (p := 19) (by decide) k).1,
          lucasNatMod_mod (p := 19) (per := 9) (by decide) h19.1 k]
    · rcases h19.2 (k % 9) (Nat.mod_lt k (by decide)) with hbad | hok
      · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbad; omega
      · exact hok
  · by_cases h94 : k % 9 = 4
    · apply quintic_irreducible_of_mod (p := 23) (a := (lucasNatMod 23 (k % 24)).1)
      · rw [← (lucasNatMod_cast (p := 23) (by decide) k).1,
            lucasNatMod_mod (p := 23) (per := 24) (by decide) h23.1 k]
      · rcases h23.2 (k % 24) (Nat.mod_lt k (by decide)) with hbad | hok
        · simp only [beq_eq_false_iff_ne] at hbad; omega
        · exact hok
    · apply quintic_irreducible_of_mod (p := 17) (a := (lucasNatMod 17 (k % 18)).1)
      · rw [← (lucasNatMod_cast (p := 17) (by decide) k).1,
            lucasNatMod_mod (p := 17) (per := 18) (by decide) h17.1 k]
      · rcases h17.2 (k % 18) (Nat.mod_lt k (by decide)) with ((h0 | h4) | h8) | hok
        · omega
        · omega
        · omega
        · exact hok

/-! ### Section 3: Kernel-Reflected Sextic Resolvent Identity -/

abbrev Mon := Nat × Nat × Nat × Nat × Nat
abbrev SPoly := List (Mon × Int)

def evalMon {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (m : Mon) : K :=
  w0 ^ m.1 * w1 ^ m.2.1 * w2 ^ m.2.2.1 * w3 ^ m.2.2.2.1 * n ^ m.2.2.2.2

def evalSPoly {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) : SPoly → K
  | [] => 0
  | (m, c) :: rest => (c : K) * evalMon w0 w1 w2 w3 n m + evalSPoly w0 w1 w2 w3 n rest

def monKey (m : Mon) : Nat :=
  m.1 + 16 * (m.2.1 + 16 * (m.2.2.1 + 16 * (m.2.2.2.1 + 16 * m.2.2.2.2)))

def spMergeFuel : Nat → SPoly → SPoly → SPoly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (m1, c1) :: p, (m2, c2) :: q =>
    let k1 := monKey m1
    let k2 := monKey m2
    if Nat.blt k1 k2 then (m1, c1) :: spMergeFuel fuel p ((m2, c2) :: q)
    else if Nat.blt k2 k1 then (m2, c2) :: spMergeFuel fuel ((m1, c1) :: p) q
    else if m1 == m2 then
      let s := c1 + c2
      if s == 0 then spMergeFuel fuel p q else (m1, s) :: spMergeFuel fuel p q
    else (m1, c1) :: (m2, c2) :: spMergeFuel fuel p q

def spMerge (p q : SPoly) : SPoly := spMergeFuel (p.length + q.length + 1) p q

lemma evalSPoly_append {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (p q : SPoly) :
    evalSPoly w0 w1 w2 w3 n (p ++ q) = evalSPoly w0 w1 w2 w3 n p + evalSPoly w0 w1 w2 w3 n q := by
  induction p with
  | nil => simp [evalSPoly]
  | cons hd tl ih => rcases hd with ⟨m, c⟩; simp only [List.cons_append, evalSPoly, ih, add_assoc]

lemma eval_spMergeFuel {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (fuel : Nat) (p q : SPoly) :
    evalSPoly w0 w1 w2 w3 n (spMergeFuel fuel p q) = evalSPoly w0 w1 w2 w3 n p + evalSPoly w0 w1 w2 w3 n q := by
  induction fuel generalizing p q with
  | zero => exact evalSPoly_append w0 w1 w2 w3 n p q
  | succ fuel ih =>
    cases p with
    | nil => simp [spMergeFuel, evalSPoly]
    | cons h1 t1 =>
      cases q with
      | nil => simp [spMergeFuel, evalSPoly]
      | cons h2 t2 =>
        rcases h1 with ⟨m1, c1⟩
        rcases h2 with ⟨m2, c2⟩
        unfold spMergeFuel
        dsimp only
        split_ifs with hlt1 hlt2 hm hs
        · simp only [evalSPoly, ih]; ring
        · simp only [evalSPoly, ih]; ring
        · have hme : m1 = m2 := by simpa using hm
          have hse : c1 + c2 = 0 := by simpa using hs
          subst hme
          have h1 : ((c1 + c2 : Int) : K) = 0 := by rw [hse]; simp
          push_cast at h1
          simp only [evalSPoly, ih]
          linear_combination -evalMon w0 w1 w2 w3 n m1 * h1
        · have hme : m1 = m2 := by simpa using hm
          subst hme
          simp only [evalSPoly, ih]; push_cast; ring
        · simp only [evalSPoly, ih]; ring

lemma eval_spMerge {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (p q : SPoly) :
    evalSPoly w0 w1 w2 w3 n (spMerge p q) = evalSPoly w0 w1 w2 w3 n p + evalSPoly w0 w1 w2 w3 n q :=
  eval_spMergeFuel w0 w1 w2 w3 n _ p q

def evalSPolyList {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) : List SPoly → K
  | [] => 0
  | p :: ps => evalSPoly w0 w1 w2 w3 n p + evalSPolyList w0 w1 w2 w3 n ps

def mergePairs : List SPoly → List SPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => spMerge p q :: mergePairs rest

lemma eval_mergePairs {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (ls : List SPoly) :
    evalSPolyList w0 w1 w2 w3 n (mergePairs ls) = evalSPolyList w0 w1 w2 w3 n ls := by
  match ls with
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest =>
    simp only [mergePairs, evalSPolyList, eval_spMerge, eval_mergePairs w0 w1 w2 w3 n rest]
    ring

def mergeAllLin : List SPoly → SPoly
  | [] => []
  | [p] => p
  | p :: ps => spMerge p (mergeAllLin ps)

lemma eval_mergeAllLin {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (ls : List SPoly) :
    evalSPoly w0 w1 w2 w3 n (mergeAllLin ls) = evalSPolyList w0 w1 w2 w3 n ls := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [mergeAllLin, evalSPolyList]
    | cons q rest => simp only [mergeAllLin, eval_spMerge, ih, evalSPolyList]

def mergeAllFuel : Nat → List SPoly → SPoly
  | 0, ls => mergeAllLin ls
  | fuel + 1, ls =>
    match ls with
    | [] => []
    | [p] => p
    | _ => mergeAllFuel fuel (mergePairs ls)

lemma eval_mergeAllFuel {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (fuel : Nat) (ls : List SPoly) :
    evalSPoly w0 w1 w2 w3 n (mergeAllFuel fuel ls) = evalSPolyList w0 w1 w2 w3 n ls := by
  induction fuel generalizing ls with
  | zero => exact eval_mergeAllLin w0 w1 w2 w3 n ls
  | succ fuel ih =>
    cases ls with
    | nil => rfl
    | cons p ps =>
      cases ps with
      | nil => simp [mergeAllFuel, evalSPolyList]
      | cons q rest =>
        simp only [mergeAllFuel, ih, eval_mergePairs]

def mergeAll (ls : List SPoly) : SPoly := mergeAllFuel 8 ls

lemma eval_mergeAll {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (ls : List SPoly) :
    evalSPoly w0 w1 w2 w3 n (mergeAll ls) = evalSPolyList w0 w1 w2 w3 n ls :=
  eval_mergeAllFuel w0 w1 w2 w3 n 8 ls

def spNeg (p : SPoly) : SPoly := p.map fun ⟨m, c⟩ => (m, -c)

lemma eval_spNeg {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (p : SPoly) :
    evalSPoly w0 w1 w2 w3 n (spNeg p) = -evalSPoly w0 w1 w2 w3 n p := by
  induction p with
  | nil => simp [spNeg, evalSPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [spNeg, List.map_cons, evalSPoly] at ih ⊢
    push_cast; linear_combination ih

def monMul (a b : Mon) : Mon :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

lemma eval_monMul {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (a b : Mon) :
    evalMon w0 w1 w2 w3 n (monMul a b) = evalMon w0 w1 w2 w3 n a * evalMon w0 w1 w2 w3 n b := by
  simp only [monMul, evalMon, pow_add]; ring

def spMulMon (m : Mon) (c : Int) (q : SPoly) : SPoly :=
  if c == 0 then [] else q.map fun ⟨m', c'⟩ => (monMul m m', c * c')

lemma eval_spMulMon {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (m : Mon) (c : Int) (q : SPoly) :
    evalSPoly w0 w1 w2 w3 n (spMulMon m c q) = (c : K) * evalMon w0 w1 w2 w3 n m * evalSPoly w0 w1 w2 w3 n q := by
  unfold spMulMon
  by_cases hc : c = 0
  · subst hc; simp [evalSPoly]
  · simp only [beq_iff_eq, hc, ↓reduceIte]
    induction q with
    | nil => simp [evalSPoly]
    | cons hd tl ih =>
      rcases hd with ⟨m', c'⟩
      simp only [List.map_cons, evalSPoly, eval_monMul, ih]
      push_cast; ring

def spMulRawList (q : SPoly) : SPoly → List SPoly
  | [] => []
  | (m, c) :: p => spMulMon m c q :: spMulRawList q p

lemma eval_spMulRawList {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (p q : SPoly) :
    evalSPolyList w0 w1 w2 w3 n (spMulRawList q p) = evalSPoly w0 w1 w2 w3 n p * evalSPoly w0 w1 w2 w3 n q := by
  induction p with
  | nil => simp [spMulRawList, evalSPolyList, evalSPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [spMulRawList, evalSPolyList, eval_spMulMon, ih, evalSPoly]
    ring

def spMulRaw (p q : SPoly) : SPoly := mergeAll (spMulRawList q p)

lemma eval_spMulRaw {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K) (p q : SPoly) :
    evalSPoly w0 w1 w2 w3 n (spMulRaw p q) = evalSPoly w0 w1 w2 w3 n p * evalSPoly w0 w1 w2 w3 n q := by
  rw [spMulRaw, eval_mergeAll, eval_spMulRawList]

def ruleR0 : SPoly := [((0,0,0,0,1), 24), ((2,0,0,0,1), 10)]
def ruleR1 : SPoly :=
  [((4,0,0,0,0), -1), ((3,1,0,0,0), -1), ((2,2,0,0,0), -1), ((1,3,0,0,0), -1),
   ((1,0,0,0,1), 10), ((0,1,0,0,1), 10)]
def ruleR2 : SPoly :=
  [((3,0,0,0,0), -1), ((2,1,0,0,0), -1), ((1,2,0,0,0), -1), ((0,3,0,0,0), -1),
   ((2,0,1,0,0), -1), ((1,1,1,0,0), -1), ((0,2,1,0,0), -1),
   ((1,0,2,0,0), -1), ((0,1,2,0,0), -1), ((0,0,0,0,1), 10)]
def ruleR3 : SPoly :=
  [((2,0,0,0,0), -1), ((1,1,0,0,0), -1), ((0,2,0,0,0), -1),
   ((1,0,1,0,0), -1), ((0,1,1,0,0), -1), ((0,0,2,0,0), -1),
   ((1,0,0,1,0), -1), ((0,1,0,1,0), -1), ((0,0,1,1,0), -1)]

def splitR3 : SPoly → SPoly × List SPoly
  | [] => ([], [])
  | (m, c) :: tl =>
    let (good, bads) := splitR3 tl
    if Nat.ble 2 m.2.2.2.1 then
      (good, spMulMon (m.1, m.2.1, m.2.2.1, m.2.2.2.1 - 2, m.2.2.2.2) c ruleR3 :: bads)
    else ((m, c) :: good, bads)

def splitR2 : SPoly → SPoly × List SPoly
  | [] => ([], [])
  | (m, c) :: tl =>
    let (good, bads) := splitR2 tl
    if Nat.ble 3 m.2.2.1 then
      (good, spMulMon (m.1, m.2.1, m.2.2.1 - 3, m.2.2.2.1, m.2.2.2.2) c ruleR2 :: bads)
    else ((m, c) :: good, bads)

def splitR1 : SPoly → SPoly × List SPoly
  | [] => ([], [])
  | (m, c) :: tl =>
    let (good, bads) := splitR1 tl
    if Nat.ble 4 m.2.1 then
      (good, spMulMon (m.1, m.2.1 - 4, m.2.2.1, m.2.2.2.1, m.2.2.2.2) c ruleR1 :: bads)
    else ((m, c) :: good, bads)

def splitR0 : SPoly → SPoly × List SPoly
  | [] => ([], [])
  | (m, c) :: tl =>
    let (good, bads) := splitR0 tl
    if Nat.ble 5 m.1 then
      (good, spMulMon (m.1 - 5, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) c ruleR0 :: bads)
    else ((m, c) :: good, bads)

lemma eval_splitR3 {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K)
    (h3 : w3 ^ 2 = -(w0 + w1 + w2) * w3 - (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w0 * w1 + w0 * w2 + w1 * w2))
    (p : SPoly) :
    evalSPoly w0 w1 w2 w3 n (splitR3 p).1 + evalSPolyList w0 w1 w2 w3 n (splitR3 p).2 =
      evalSPoly w0 w1 w2 w3 n p := by
  induction p with
  | nil => simp [splitR3, evalSPoly, evalSPolyList]
  | cons hd tl ih =>
    rcases hd with ⟨⟨a0, a1, a2, a3, an⟩, c⟩
    unfold splitR3; dsimp only
    split_ifs with h
    · have ha3 : 2 ≤ a3 := Nat.le_of_ble_eq_true h
      simp only [evalSPolyList, eval_spMulMon, evalSPoly, evalMon, ruleR3]
      have hp : w3 ^ a3 = w3 ^ (a3 - 2) * w3 ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [hp, h3]; push_cast; linear_combination ih
    · simp only [evalSPoly]; linear_combination ih

lemma eval_splitR2 {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K)
    (h2 : w2 ^ 3 = -(w0 + w1) * w2 ^ 2 - (w0 ^ 2 + w0 * w1 + w1 ^ 2) * w2 -
            (w0 ^ 3 + w0 ^ 2 * w1 + w0 * w1 ^ 2 + w1 ^ 3) + 10 * n)
    (p : SPoly) :
    evalSPoly w0 w1 w2 w3 n (splitR2 p).1 + evalSPolyList w0 w1 w2 w3 n (splitR2 p).2 =
      evalSPoly w0 w1 w2 w3 n p := by
  induction p with
  | nil => simp [splitR2, evalSPoly, evalSPolyList]
  | cons hd tl ih =>
    rcases hd with ⟨⟨a0, a1, a2, a3, an⟩, c⟩
    unfold splitR2; dsimp only
    split_ifs with h
    · have ha2 : 3 ≤ a2 := Nat.le_of_ble_eq_true h
      simp only [evalSPolyList, eval_spMulMon, evalSPoly, evalMon, ruleR2]
      have hp : w2 ^ a2 = w2 ^ (a2 - 3) * w2 ^ 3 := by rw [← pow_add]; congr 1; omega
      rw [hp, h2]; push_cast; linear_combination ih
    · simp only [evalSPoly]; linear_combination ih

lemma eval_splitR1 {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K)
    (h1 : w1 ^ 4 = -(w0 * w1 ^ 3 + w0 ^ 2 * w1 ^ 2 + w0 ^ 3 * w1 + w0 ^ 4) + 10 * n * (w1 + w0))
    (p : SPoly) :
    evalSPoly w0 w1 w2 w3 n (splitR1 p).1 + evalSPolyList w0 w1 w2 w3 n (splitR1 p).2 =
      evalSPoly w0 w1 w2 w3 n p := by
  induction p with
  | nil => simp [splitR1, evalSPoly, evalSPolyList]
  | cons hd tl ih =>
    rcases hd with ⟨⟨a0, a1, a2, a3, an⟩, c⟩
    unfold splitR1; dsimp only
    split_ifs with h
    · have ha1 : 4 ≤ a1 := Nat.le_of_ble_eq_true h
      simp only [evalSPolyList, eval_spMulMon, evalSPoly, evalMon, ruleR1]
      have hp : w1 ^ a1 = w1 ^ (a1 - 4) * w1 ^ 4 := by rw [← pow_add]; congr 1; omega
      rw [hp, h1]; push_cast; linear_combination ih
    · simp only [evalSPoly]; linear_combination ih

lemma eval_splitR0 {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K)
    (h0 : w0 ^ 5 = 10 * n * w0 ^ 2 + 24 * n)
    (p : SPoly) :
    evalSPoly w0 w1 w2 w3 n (splitR0 p).1 + evalSPolyList w0 w1 w2 w3 n (splitR0 p).2 =
      evalSPoly w0 w1 w2 w3 n p := by
  induction p with
  | nil => simp [splitR0, evalSPoly, evalSPolyList]
  | cons hd tl ih =>
    rcases hd with ⟨⟨a0, a1, a2, a3, an⟩, c⟩
    unfold splitR0; dsimp only
    split_ifs with h
    · have ha0 : 5 ≤ a0 := Nat.le_of_ble_eq_true h
      simp only [evalSPolyList, eval_spMulMon, evalSPoly, evalMon, ruleR0]
      have hp : w0 ^ a0 = w0 ^ (a0 - 5) * w0 ^ 5 := by rw [← pow_add]; congr 1; omega
      rw [hp, h0]; push_cast; linear_combination ih
    · simp only [evalSPoly]; linear_combination ih

def redLoop (split : SPoly → SPoly × List SPoly) : Nat → SPoly → SPoly
  | 0, p => p
  | k + 1, p =>
    let gb := split p
    match gb.2 with
    | [] => p
    | b :: bs => redLoop split k (spMerge gb.1 (mergeAll (b :: bs)))

lemma eval_redLoop {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K)
    (split : SPoly → SPoly × List SPoly)
    (hsplit : ∀ p, evalSPoly w0 w1 w2 w3 n (split p).1 + evalSPolyList w0 w1 w2 w3 n (split p).2 =
      evalSPoly w0 w1 w2 w3 n p)
    (k : Nat) (p : SPoly) :
    evalSPoly w0 w1 w2 w3 n (redLoop split k p) = evalSPoly w0 w1 w2 w3 n p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold redLoop; dsimp only
    cases h : (split p).2 with
    | nil => rfl
    | cons b bs =>
      rw [ih, eval_spMerge, eval_mergeAll, ← h, hsplit]

def spMul (p q : SPoly) : SPoly :=
  redLoop splitR0 4 (redLoop splitR1 4 (redLoop splitR2 4 (redLoop splitR3 4 (spMulRaw p q))))

lemma eval_spMul {K : Type*} [CommRing K] (w0 w1 w2 w3 n : K)
    (h0 : w0 ^ 5 = 10 * n * w0 ^ 2 + 24 * n)
    (h1 : w1 ^ 4 = -(w0 * w1 ^ 3 + w0 ^ 2 * w1 ^ 2 + w0 ^ 3 * w1 + w0 ^ 4) + 10 * n * (w1 + w0))
    (h2 : w2 ^ 3 = -(w0 + w1) * w2 ^ 2 - (w0 ^ 2 + w0 * w1 + w1 ^ 2) * w2 -
            (w0 ^ 3 + w0 ^ 2 * w1 + w0 * w1 ^ 2 + w1 ^ 3) + 10 * n)
    (h3 : w3 ^ 2 = -(w0 + w1 + w2) * w3 - (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w0 * w1 + w0 * w2 + w1 * w2))
    (p q : SPoly) :
    evalSPoly w0 w1 w2 w3 n (spMul p q) = evalSPoly w0 w1 w2 w3 n p * evalSPoly w0 w1 w2 w3 n q := by
  unfold spMul
  rw [eval_redLoop w0 w1 w2 w3 n splitR0 (eval_splitR0 w0 w1 w2 w3 n h0),
      eval_redLoop w0 w1 w2 w3 n splitR1 (eval_splitR1 w0 w1 w2 w3 n h1),
      eval_redLoop w0 w1 w2 w3 n splitR2 (eval_splitR2 w0 w1 w2 w3 n h2),
      eval_redLoop w0 w1 w2 w3 n splitR3 (eval_splitR3 w0 w1 w2 w3 n h3),
      eval_spMulRaw]

def spW0 : SPoly := [((1,0,0,0,0), 1)]
def spW1 : SPoly := [((0,1,0,0,0), 1)]
def spW2 : SPoly := [((0,0,1,0,0), 1)]
def spW3 : SPoly := [((0,0,0,1,0), 1)]
def spW4 : SPoly := [((1,0,0,0,0), -1), ((0,1,0,0,0), -1), ((0,0,1,0,0), -1), ((0,0,0,1,0), -1)]
def spN  : SPoly := [((0,0,0,0,1), 1)]
def spC (c : Int) : SPoly := [((0,0,0,0,0), c)]
def spSub (p q : SPoly) : SPoly := spMerge p (spNeg q)

def spT1 : SPoly :=
  spMerge (spMul spW0 spW1) (spMerge (spMul spW1 spW2)
    (spMerge (spMul spW2 spW3) (spMerge (spMul spW3 spW4) (spMul spW4 spW0))))

def spDelta : SPoly :=
  let d01 := spSub spW1 spW0
  let d02 := spSub spW2 spW0
  let d03 := spSub spW3 spW0
  let d04 := spSub spW4 spW0
  let d12 := spSub spW2 spW1
  let d13 := spSub spW3 spW1
  let d14 := spSub spW4 spW1
  let d23 := spSub spW3 spW2
  let d24 := spSub spW4 spW2
  let d34 := spSub spW4 spW3
  spMul d01 (spMul d02 (spMul d03 (spMul d04 (spMul d12
    (spMul d13 (spMul d14 (spMul d23 (spMul d24 d34))))))))

def spResolvent : SPoly :=
  let t2 := spMul spT1 spT1
  let t3 := spMul spT1 t2
  let t4 := spMul spT1 t3
  let t5 := spMul spT1 t4
  let t6 := spMul spT1 t5
  let n2 := spMul spN spN
  let n4 := spMul n2 n2
  spSub (spSub (spSub t6 (spMul (spC 6000) (spMul n2 t2))) (spMul spT1 spDelta))
        (spMul (spC 10000) n4)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 2000000 in
lemma spResolvent_eq_nil : spResolvent = [] := by decide

theorem pentagon_sextic {K : Type*} [CommRing K] (w0 w1 w2 w3 w4 n : K)
    (h0 : w0 ^ 5 = 10 * n * w0 ^ 2 + 24 * n)
    (h1 : w1 ^ 4 = -(w0 * w1 ^ 3 + w0 ^ 2 * w1 ^ 2 + w0 ^ 3 * w1 + w0 ^ 4) + 10 * n * (w1 + w0))
    (h2 : w2 ^ 3 = -(w0 + w1) * w2 ^ 2 - (w0 ^ 2 + w0 * w1 + w1 ^ 2) * w2 -
            (w0 ^ 3 + w0 ^ 2 * w1 + w0 * w1 ^ 2 + w1 ^ 3) + 10 * n)
    (h3 : w3 ^ 2 = -(w0 + w1 + w2) * w3 - (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w0 * w1 + w0 * w2 + w1 * w2))
    (h4 : w4 = -(w0 + w1 + w2 + w3)) :
    let t := w0*w1 + w1*w2 + w2*w3 + w3*w4 + w4*w0
    let D := (w1 - w0)*(w2 - w0)*(w3 - w0)*(w4 - w0)*(w2 - w1)*(w3 - w1)*(w4 - w1)*
             (w3 - w2)*(w4 - w2)*(w4 - w3)
    t ^ 6 = 6000 * n ^ 2 * t ^ 2 + 10000 * n ^ 4 + D * t := by
  have hev : evalSPoly w0 w1 w2 w3 n spResolvent = 0 := by rw [spResolvent_eq_nil]; rfl
  simp only [spResolvent, spSub, spDelta, spT1, spW0, spW1, spW2, spW3, spW4, spN, spC,
    eval_spMerge, eval_spNeg, eval_spMul w0 w1 w2 w3 n h0 h1 h2 h3] at hev
  simp only [evalSPoly, evalMon] at hev
  dsimp only
  rw [h4]
  linear_combination hev

/-! ### Section 4: Elementary Diophantine Obstruction -/

def polyP (x z : ℤ) : ℤ :=
  z ^ 2 + (2500 * x ^ 4 - 4050 * x ^ 2) * z - 5062500 * x ^ 6 + 3515625 * x ^ 4 - 253125

def polyR (x z : ℤ) : ℤ :=
  90000 * x ^ 4 * z * (z + 2500 * x ^ 4)

lemma polyP_mono {x z1 z2 : ℤ} (hx : 2 ≤ x) (hz1 : 0 ≤ z1) (hle : z1 ≤ z2) :
    polyP x z1 ≤ polyP x z2 := by
  unfold polyP
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have h1 : 0 ≤ 2500 * x ^ 4 - 4050 * x ^ 2 := by nlinarith
  have h2 : z1 ^ 2 ≤ z2 ^ 2 := by nlinarith
  nlinarith

lemma polyR_mono {x z1 z2 : ℤ} (hz1 : 0 ≤ z1) (hle : z1 ≤ z2) :
    polyR x z1 ≤ polyR x z2 := by
  unfold polyR
  have hx4 : 0 ≤ 90000 * x ^ 4 := by positivity
  have h1 : z1 * (z1 + 2500 * x ^ 4) ≤ z2 * (z2 + 2500 * x ^ 4) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hx4
  linarith

set_option maxHeartbeats 800000 in
lemma no_dioph_large {x z : ℤ} (hx : 64 ≤ x) (hz : 0 ≤ z) (h5 : 5 ∣ z)
    (heq : polyP x z ^ 2 = polyR x z) : False := by
  set t := x - 64 with ht_def
  have ht : 0 ≤ t := by omega
  have hx_eq : x = 64 + t := by omega
  set L1 := (45 * x - 3) ^ 2 + 241
  set L2 := (45 * x - 3) ^ 2 + 246
  set M  := (45 * x) ^ 2
  set M2 := (45 * x + 3) ^ 2
  set R1 := (45 * x + 3) ^ 2 + 241
  set R2 := (45 * x + 3) ^ 2 + 246
  have hL2_pos : 0 ≤ L2 := by positivity
  have hM_pos  : 0 ≤ M  := by positivity
  have hM2_pos : 0 ≤ M2 := by positivity
  have hnegPL1 : polyP x L1 < 0 := by
    have : -polyP x L1 =
      724104352792225 + 56581151763800 * t + 1768488887100 * t ^ 2 +
      27637760000 * t ^ 3 + 215960000 * t ^ 4 + 675000 * t ^ 5 := by
      dsimp only [polyP, L1]; rw [hx_eq]; ring
    linarith [show 0 < -polyP x L1 by rw [this]; positivity]
  have hQL1 : polyR x L1 < polyP x L1 ^ 2 := by
    have : polyP x L1 ^ 2 - polyR x L1 =
      2340972557952992484450625 + 2192370534849321048910000 * t +
      253476318746834876035000 * t ^ 2 + 13487165020734085960000 * t ^ 3 +
      415620268632679410000 * t ^ 4 + 8049022311557750000 * t ^ 5 +
      100041715996000000 * t ^ 6 + 778390400000000 * t ^ 7 +
      3464293750000 * t ^ 8 + 6750000000 * t ^ 9 := by
      dsimp only [polyP, polyR, L1]; rw [hx_eq]; ring
    linarith [show 0 < polyP x L1 ^ 2 - polyR x L1 by rw [this]; positivity]
  have hRL2_PL2 : polyP x L2 ^ 2 < polyR x L2 := by
    have : polyR x L2 - polyP x L2 ^ 2 =
      301642963120940353593750000 + 40555519136141774287500000 * t +
      2418275907918041906250000 * t ^ 2 + 83920795374788291700000 * t ^ 3 +
      1867386362727008340000 * t ^ 4 + 27623073063586500000 * t ^ 5 +
      271543816359000000 * t ^ 6 + 1709913600000000 * t ^ 7 +
      6255675000000 * t ^ 8 + 10125000000 * t ^ 9 := by
      dsimp only [polyP, polyR, L2]; rw [hx_eq]; ring
    linarith [show 0 < polyR x L2 - polyP x L2 ^ 2 by rw [this]; positivity]
  have hRL2_PM : polyP x M ^ 2 < polyR x L2 := by
    have : polyR x L2 - polyP x M ^ 2 =
      524228761765548549670327734375 + 81927122807886446592000000000 * t +
      5761657935099323744256000000 * t ^ 2 + 240117523519674802176000000 * t ^ 3 +
      6567044472053712576000000 * t ^ 4 + 123157158403321431000000 * t ^ 5 +
      1603936891023988500000 * t ^ 6 + 14323808263185000000 * t ^ 7 +
      83945892206250000 * t ^ 8 + 291539250000000 * t ^ 9 + 455625000000 * t ^ 10 := by
      dsimp only [polyP, polyR, L2, M]; rw [hx_eq]; ring
    linarith [show 0 < polyR x L2 - polyP x M ^ 2 by rw [this]; positivity]
  have hRM_PM : polyP x M ^ 2 < polyR x M := by
    have : polyR x M - polyP x M ^ 2 =
      525307412856994843788727734375 + 82079047249200355737600000000 * t +
      5771168259088275302400000000 * t ^ 2 + 240464806345313035200000000 * t ^ 3 +
      6575196944203479843750000 * t ^ 4 + 123284745761587200000000 * t ^ 5 +
      1605268075622400000000 * t ^ 6 + 14332736937600000000 * t ^ 7 +
      83980826831250000 * t ^ 8 + 291600000000000 * t ^ 9 + 455625000000 * t ^ 10 := by
      dsimp only [polyP, polyR, M]; rw [hx_eq]; ring
    linarith [show 0 < polyR x M - polyP x M ^ 2 by rw [this]; positivity]
  have hRM_PM2 : polyP x M2 ^ 2 < polyR x M := by
    have : polyR x M - polyP x M2 ^ 2 =
      13694076244707648739745891184 + 1925511174859674394911120480 * t +
      120330703522282120505139600 * t ^ 2 + 4386552062876731474452000 * t ^ 3 +
      102797894112121179090000 * t ^ 4 + 1606029467825412900000 * t ^ 5 +
      16727504708731500000 * t ^ 6 + 112001258385000000 * t ^ 7 +
      437452650000000 * t ^ 8 + 759375000000 * t ^ 9 := by
      dsimp only [polyP, polyR, M, M2]; rw [hx_eq]; ring
    linarith [show 0 < polyR x M - polyP x M2 ^ 2 by rw [this]; positivity]
  have hRM2_PM2 : polyP x M2 ^ 2 < polyR x M2 := by
    have : polyR x M2 - polyP x M2 ^ 2 =
      14789454451506415923372131184 + 2079526271360906642678160480 * t +
      129955349232572653840179600 * t ^ 2 + 4737407156139044764692000 * t ^ 3 +
      111020132640660514380000 * t ^ 4 + 1734488863871226300000 * t ^ 5 +
      18065501883693000000 * t ^ 6 + 120960345600000000 * t ^ 7 +
      472446675000000 * t ^ 8 + 820125000000 * t ^ 9 := by
      dsimp only [polyP, polyR, M2]; rw [hx_eq]; ring
    linarith [show 0 < polyR x M2 - polyP x M2 ^ 2 by rw [this]; positivity]
  have hRM2_PR1 : polyP x R1 ^ 2 < polyR x M2 := by
    have : polyR x M2 - polyP x R1 ^ 2 =
      225584932939571304581789375 + 30098443037807410583630000 * t +
      1779616722779967387005000 * t ^ 2 + 61179757327925758280000 * t ^ 3 +
      1347127221003590880000 * t ^ 4 + 19692962407429150000 * t ^ 5 +
      191010535359500000 * t ^ 6 + 1184502400000000 * t ^ 7 +
      4257481250000 * t ^ 8 + 6750000000 * t ^ 9 := by
      dsimp only [polyP, polyR, M2, R1]; rw [hx_eq]; ring
    linarith [show 0 < polyR x M2 - polyP x R1 ^ 2 by rw [this]; positivity]
  by_cases h1 : z ≤ L1
  · have hP : polyP x z ≤ polyP x L1 := polyP_mono (by omega) hz h1
    have hR : polyR x z ≤ polyR x L1 := polyR_mono hz h1
    nlinarith
  · by_cases h2 : z < L2
    · have : z = L1 + 1 ∨ z = L1 + 2 ∨ z = L1 + 3 ∨ z = L1 + 4 := by dsimp [L1, L2] at *; omega
      rcases h5 with ⟨q, hq⟩
      have hmod : (45 * x - 3) ^ 2 % 5 = 4 := by
        have : (45 * x - 3) ^ 2 = 5 * (405 * x ^ 2 - 54 * x + 1) + 4 := by ring
        omega
      dsimp only [L1] at this
      omega
    · by_cases h3 : z ≤ M
      · have hPa : polyP x L2 ≤ polyP x z := polyP_mono (by omega) hL2_pos (by omega)
        have hPb : polyP x z ≤ polyP x M := polyP_mono (by omega) hz h3
        have hR  : polyR x L2 ≤ polyR x z := polyR_mono hL2_pos (by omega)
        have hsq : polyP x z ^ 2 ≤ max (polyP x L2 ^ 2) (polyP x M ^ 2) := by
          rcases le_total (polyP x z) 0 with hle | hge
          · exact le_trans (by nlinarith) (le_max_left _ _)
          · exact le_trans (by nlinarith) (le_max_right _ _)
        have hlt : max (polyP x L2 ^ 2) (polyP x M ^ 2) < polyR x L2 := max_lt hRL2_PL2 hRL2_PM
        linarith
      · by_cases h4 : z ≤ M2
        · have hPa : polyP x M ≤ polyP x z := polyP_mono (by omega) hM_pos (by omega)
          have hPb : polyP x z ≤ polyP x M2 := polyP_mono (by omega) hz h4
          have hR  : polyR x M ≤ polyR x z := polyR_mono hM_pos (by omega)
          have hsq : polyP x z ^ 2 ≤ max (polyP x M ^ 2) (polyP x M2 ^ 2) := by
            rcases le_total (polyP x z) 0 with hle | hge
            · exact le_trans (by nlinarith) (le_max_left _ _)
            · exact le_trans (by nlinarith) (le_max_right _ _)
          have hlt : max (polyP x M ^ 2) (polyP x M2 ^ 2) < polyR x M := max_lt hRM_PM hRM_PM2
          linarith
        · by_cases h5' : z ≤ R1
          · have hPa : polyP x M2 ≤ polyP x z := polyP_mono (by omega) hM2_pos (by omega)
            have hPb : polyP x z ≤ polyP x R1 := polyP_mono (by omega) hz h5'
            have hR  : polyR x M2 ≤ polyR x z := polyR_mono hM2_pos (by omega)
            have hsq : polyP x z ^ 2 ≤ max (polyP x M2 ^ 2) (polyP x R1 ^ 2) := by
              rcases le_total (polyP x z) 0 with hle | hge
              · exact le_trans (by nlinarith) (le_max_left _ _)
              · exact le_trans (by nlinarith) (le_max_right _ _)
            have hlt : max (polyP x M2 ^ 2) (polyP x R1 ^ 2) < polyR x M2 := max_lt hRM2_PM2 hRM2_PR1
            linarith
          · by_cases h6 : z < R2
            · have : z = R1 + 1 ∨ z = R1 + 2 ∨ z = R1 + 3 ∨ z = R1 + 4 := by dsimp [R1, R2] at *; omega
              rcases h5 with ⟨q, hq⟩
              have hmod : (45 * x + 3) ^ 2 % 5 = 4 := by
                have : (45 * x + 3) ^ 2 = 5 * (405 * x ^ 2 + 54 * x + 1) + 4 := by ring
                omega
              dsimp only [R1] at this
              omega
            · set d := z - R2
              have hd : 0 ≤ d := by omega
              have hz_eq : z = R2 + d := by omega
              have hhi : polyP x z ^ 2 - polyR x z =
                63148065820956463637610000 + 60809201849237609249034000 * d +
                1759222996131390591100 * d ^ 2 + 83886150140 * d ^ 3 + d ^ 4 +
                10743253113178528983180000 * t + 8551126643299686611994000 * t * d +
                219902667983478253400 * t * d ^ 2 + 5242881080 * t * d ^ 3 +
                787898678162919371190000 * t ^ 2 + 534434993616611922018000 * t ^ 2 * d +
                12025919108669877400 * t ^ 2 * d ^ 2 + 122880000 * t ^ 2 * d ^ 3 +
                32971013920038421620000 * t ^ 3 + 19484230391040885132000 * t ^ 3 * d +
                375809804944640000 * t ^ 3 * d ^ 2 + 1280000 * t ^ 3 * d ^ 3 +
                872265740012511660000 * t ^ 4 + 456652796080059150000 * t ^ 4 * d +
                7340033298565000 * t ^ 4 * d ^ 2 + 5000 * t ^ 4 * d ^ 3 +
                15183993056674500000 * t ^ 5 + 7135061887721100000 * t ^ 5 * d +
                91750404050000 * t ^ 5 * d ^ 2 + 174363127641000000 * t ^ 6 +
                74322125529000000 * t ^ 6 * d + 716800000000 * t ^ 6 * d ^ 2 +
                1276070400000000 * t ^ 7 + 497683200000000 * t ^ 7 * d +
                3200000000 * t ^ 7 * d ^ 2 + 5408325000000 * t ^ 8 +
                1944037500000 * t ^ 8 * d + 6250000 * t ^ 8 * d ^ 2 +
                10125000000 * t ^ 9 + 3375000000 * t ^ 9 * d := by
                dsimp only [polyP, polyR, R2]; rw [hz_eq, hx_eq]; ring
              linarith [show 0 < polyP x z ^ 2 - polyR x z by rw [hhi]; positivity]

lemma dioph_small_check :
    ∀ A B : Fin 64, 0 < A.val → 0 < B.val → A.val * B.val < 64 →
      5 * (25 * (A.val : ℤ) ^ 8 - 15 * (A.val : ℤ) ^ 2 * (B.val : ℤ) ^ 2 - (B.val : ℤ) ^ 8) ^ 2 -
        324 * (A.val : ℤ) ^ 2 * (B.val : ℤ) ^ 10 = 81 →
      A.val = 1 ∧ B.val = 1 := by
  decide

lemma dioph_AB_eq_one {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (heq : 5 * (25 * (A : ℤ) ^ 8 - 15 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 8) ^ 2 -
      324 * (A : ℤ) ^ 2 * (B : ℤ) ^ 10 = 81) : A = 1 ∧ B = 1 := by
  by_cases hlt : A * B < 64
  · have hA64 : A < 64 := by nlinarith
    have hB64 : B < 64 := by nlinarith
    exact dioph_small_check ⟨A, hA64⟩ ⟨B, hB64⟩ hA hB hlt heq
  · exfalso
    set x : ℤ := (A : ℤ) * (B : ℤ)
    set w : ℤ := (B : ℤ) ^ 4 - 5 * (A : ℤ) ^ 4
    set s : ℤ := (B : ℤ) ^ 4 + 5 * (A : ℤ) ^ 4
    set z : ℤ := 125 * w ^ 2
    have hid1 : 5 * w ^ 4 + (100 * x ^ 4 - 162 * x ^ 2) * w ^ 2 - 1620 * x ^ 6 + 1125 * x ^ 4 - 81 =
        12 * x ^ 2 * w * s := by
      dsimp only [x, w, s]; linear_combination heq
    have hs2 : s ^ 2 = w ^ 2 + 20 * x ^ 4 := by dsimp only [x, w, s]; ring
    have hPz : polyP x z = 3125 * (5 * w ^ 4 + (100 * x ^ 4 - 162 * x ^ 2) * w ^ 2 -
        1620 * x ^ 6 + 1125 * x ^ 4 - 81) := by
      dsimp only [polyP, z]; ring
    have hPR : polyP x z ^ 2 = polyR x z := by
      rw [hPz, hid1]
      have : (3125 * (12 * x ^ 2 * w * s)) ^ 2 = 3125 ^ 2 * 144 * x ^ 4 * w ^ 2 * s ^ 2 := by ring
      rw [this, hs2]
      dsimp only [polyR, z]; ring
    have hx64 : 64 ≤ x := by
      have : (64 : ℤ) ≤ ((A * B : ℕ) : ℤ) := by exact_mod_cast (show 64 ≤ A * B by omega)
      simpa [x] using this
    exact no_dioph_large hx64 (by positivity) ⟨25 * w ^ 2, by dsimp only [z]; ring⟩ hPR

lemma padic_val_lemma {K M : ℕ} {v : ℤ} (hK : 0 < K) (hKM : 4 * K ^ 2 + 1 = 5 * M ^ 2)
    (heq : 25 * v ^ 6 = 15 * (K : ℤ) ^ 2 * v ^ 2 + (K : ℤ) ^ 4 + 9 * (K : ℤ) ^ 2 * (M : ℤ) * v)
    (p : ℕ) (hp : p.Prime) :
    let a := K.factorization p
    let b := v.natAbs.factorization p
    (a = 0 → b = 0) ∧ (0 < a → b = 2 * a ∨ 5 * b = 2 * a) := by
  have hv0 : v ≠ 0 := by
    intro h; subst h; simp at heq
    have : (K : ℤ) ^ 4 = 0 := by linarith
    have : K = 0 := by exact_mod_cast eq_zero_of_pow_eq_zero this
    omega
  have hva0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
  have hM0 : M ≠ 0 := by intro h; subst h; omega
  have hnot3 : ¬ (3 ∣ K) := by
    rintro ⟨q, rfl⟩
    have h1 : 4 * (3 * q) ^ 2 + 1 = 3 * (12 * q ^ 2) + 1 := by ring
    set qM := M / 3
    have h2 : M = 3 * qM + M % 3 := by dsimp [qM]; omega
    have hmod : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · rw [hm, add_zero] at h2
      have h3 : 5 * M ^ 2 = 3 * (15 * qM ^ 2) := by rw [h2]; ring
      omega
    · rw [hm] at h2
      have h3 : 5 * M ^ 2 = 3 * (15 * qM ^ 2 + 10 * qM + 1) + 2 := by rw [h2]; ring
      omega
    · rw [hm] at h2
      have h3 : 5 * M ^ 2 = 3 * (15 * qM ^ 2 + 20 * qM + 6) + 2 := by rw [h2]; ring
      omega
  have hnot5 : ¬ (5 ∣ K) := by
    rintro ⟨q, rfl⟩
    have h1 : 4 * (5 * q) ^ 2 + 1 = 5 * (20 * q ^ 2) + 1 := by ring
    omega
  have hcopKM : Nat.Coprime K M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd K M ∣ 4 * K ^ 2 := dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_left K M) (by decide)) 4
    have hd2 : Nat.gcd K M ∣ 5 * M ^ 2 := dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right K M) (by decide)) 5
    have hd3 : Nat.gcd K M ∣ 1 := (Nat.dvd_add_right hd1).mp (hKM ▸ hd2)
    exact Nat.dvd_one.mp hd3
  intro a b
  have hnd3 : p = 3 → a = 0 := fun e => by subst e; exact Nat.factorization_eq_zero_of_not_dvd hnot3
  have hnd5 : p = 5 → a = 0 := fun e => by subst e; exact Nat.factorization_eq_zero_of_not_dvd hnot5
  have hpow_dvd_int : ∀ (x : ℤ) (k : ℕ), x ≠ 0 → ((p : ℤ) ^ k ∣ x ↔ k ≤ x.natAbs.factorization p) := by
    intro x k hx
    rw [← Int.natCast_pow, Int.natCast_dvd]
    exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)
  constructor
  · intro ha0
    by_contra hb0
    have hpb : p ∣ v.natAbs := Nat.dvd_of_factorization_pos hb0
    have hpv : (p : ℤ) ∣ v := Int.natCast_dvd.mpr hpb
    have hpdK4 : (p : ℤ) ∣ (K : ℤ) ^ 4 := by
      have h1 : (p : ℤ) ∣ 25 * v ^ 6 := dvd_mul_of_dvd_right (dvd_pow hpv (by decide)) 25
      have h2 : (p : ℤ) ∣ 15 * (K : ℤ) ^ 2 * v ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpv (by decide)) _
      have h3 : (p : ℤ) ∣ 9 * (K : ℤ) ^ 2 * (M : ℤ) * v := dvd_mul_of_dvd_right hpv _
      have h4 : (K : ℤ) ^ 4 = 25 * v ^ 6 - 15 * (K : ℤ) ^ 2 * v ^ 2 - 9 * (K : ℤ) ^ 2 * (M : ℤ) * v := by
        linarith
      rw [h4]
      exact dvd_sub (dvd_sub h1 h2) h3
    have hpdK : p ∣ K := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using hpdK4))
    have : 1 ≤ a := (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hpdK)
    omega
  · intro hapos
    have hpne3 : p ≠ 3 := fun e => by have := hnd3 e; omega
    have hpne5 : p ≠ 5 := fun e => by have := hnd5 e; omega
    have hpK : p ∣ K := Nat.dvd_of_factorization_pos hapos.ne'
    have hpnotM : ¬ (p ∣ M) := fun hM => by
      have := Nat.dvd_gcd hpK hM
      rw [hcopKM] at this
      exact hp.not_dvd_one this
    have hKfact : (p : ℤ) ^ a ∣ (K : ℤ) := by
      rw [← Int.natCast_pow, Int.natCast_dvd_natCast]
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    have hvfact : (p : ℤ) ^ b ∣ v := (hpow_dvd_int v b hv0).mpr le_rfl
    have h25 : ¬ (p ∣ 25) := fun h => by
      have : p ∣ 5 := hp.dvd_of_dvd_pow (show p ∣ 5 ^ 2 by simpa using h)
      exact hpne5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp this)
    have h9 : ¬ (p ∣ 9) := fun h => by
      have : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 by simpa using h)
      exact hpne3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp this)
    have ht1_dvd : (p : ℤ) ^ (6 * b) ∣ 25 * v ^ 6 := by
      have : (p : ℤ) ^ (6 * b) = ((p : ℤ) ^ b) ^ 6 := by rw [← pow_mul]; ring_nf
      rw [this]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hvfact 6) 25
    have ht1_not : ¬ ((p : ℤ) ^ (6 * b + 1) ∣ 25 * v ^ 6) := by
      rw [hpow_dvd_int _ _ (by positivity)]
      have hna : (25 * v ^ 6).natAbs = 25 * v.natAbs ^ 6 := by simp [Int.natAbs_mul, Int.natAbs_pow]
      rw [hna, Nat.factorization_mul (by decide) (pow_ne_zero 6 hva0),
          Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd h25]
      omega
    have ht2_dvd : (p : ℤ) ^ (2 * a + 2 * b) ∣ 15 * (K : ℤ) ^ 2 * v ^ 2 := by
      have h1 : (p : ℤ) ^ (2 * a) ∣ (K : ℤ) ^ 2 := by
        rw [show 2 * a = a * 2 by ring, pow_mul]; exact pow_dvd_pow_of_dvd hKfact 2
      have h2 : (p : ℤ) ^ (2 * b) ∣ v ^ 2 := by
        rw [show 2 * b = b * 2 by ring, pow_mul]; exact pow_dvd_pow_of_dvd hvfact 2
      rw [pow_add, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul h1 h2) 15
    have ht3_dvd : (p : ℤ) ^ (4 * a) ∣ (K : ℤ) ^ 4 := by
      rw [show 4 * a = a * 4 by ring, pow_mul]; exact pow_dvd_pow_of_dvd hKfact 4
    have ht3_not : ¬ ((p : ℤ) ^ (4 * a + 1) ∣ (K : ℤ) ^ 4) := by
      rw [hpow_dvd_int _ _ (by positivity)]
      have hna : ((K : ℤ) ^ 4).natAbs = K ^ 4 := by simp [Int.natAbs_pow]
      rw [hna, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
    have ht4_dvd : (p : ℤ) ^ (2 * a + b) ∣ 9 * (K : ℤ) ^ 2 * (M : ℤ) * v := by
      have h1 : (p : ℤ) ^ (2 * a) ∣ (K : ℤ) ^ 2 := by
        rw [show 2 * a = a * 2 by ring, pow_mul]; exact pow_dvd_pow_of_dvd hKfact 2
      rw [pow_add]
      have : 9 * (K : ℤ) ^ 2 * (M : ℤ) * v = (9 * (M : ℤ)) * ((K : ℤ) ^ 2 * v) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (mul_dvd_mul h1 hvfact) _
    have ht4_not : ¬ ((p : ℤ) ^ (2 * a + b + 1) ∣ 9 * (K : ℤ) ^ 2 * (M : ℤ) * v) := by
      have hnz : 9 * (K : ℤ) ^ 2 * (M : ℤ) * v ≠ 0 := by
        have hK' : (K : ℤ) ≠ 0 := by omega
        have hM' : (M : ℤ) ≠ 0 := by omega
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hK')) hM') hv0
      rw [hpow_dvd_int _ _ hnz]
      have hna : (9 * (K : ℤ) ^ 2 * (M : ℤ) * v).natAbs = 9 * K ^ 2 * M * v.natAbs := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
      rw [hna,
          Nat.factorization_mul (by positivity) hva0,
          Nat.factorization_mul (by positivity) hM0,
          Nat.factorization_mul (by decide) (pow_ne_zero 2 (by omega)),
          Nat.factorization_pow]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd h9,
        Nat.factorization_eq_zero_of_not_dvd hpnotM]
      omega
    have hdvd_of_le : ∀ {x : ℤ} {r s : ℕ}, (p : ℤ) ^ s ∣ x → r ≤ s → (p : ℤ) ^ r ∣ x :=
      fun h hrs => dvd_trans (pow_dvd_pow (p : ℤ) hrs) h
    have hbpos : 0 < b := by
      by_contra hb0
      have hb0' : b = 0 := by omega
      have hm : (p : ℤ) ^ (6 * b + 1) ∣ 25 * v ^ 6 := by
        rw [heq]
        exact dvd_add (dvd_add (hdvd_of_le ht2_dvd (by omega)) (hdvd_of_le ht3_dvd (by omega)))
          (hdvd_of_le ht4_dvd (by omega))
      exact ht1_not hm
    by_cases hc1 : 6 * b < 2 * a + b
    · exfalso
      apply ht1_not
      rw [heq]
      exact dvd_add (dvd_add (hdvd_of_le ht2_dvd (by omega)) (hdvd_of_le ht3_dvd (by omega)))
        (hdvd_of_le ht4_dvd (by omega))
    · by_cases hc2 : 6 * b = 2 * a + b
      · right; omega
      · by_cases hc3 : b < 2 * a
        · exfalso
          apply ht4_not
          have h4eq : 9 * (K : ℤ) ^ 2 * (M : ℤ) * v = 25 * v ^ 6 - 15 * (K : ℤ) ^ 2 * v ^ 2 - (K : ℤ) ^ 4 := by
            linarith
          rw [h4eq]
          exact dvd_sub (dvd_sub (hdvd_of_le ht1_dvd (by omega)) (hdvd_of_le ht2_dvd (by omega)))
            (hdvd_of_le ht3_dvd (by omega))
        · by_cases hc4 : b = 2 * a
          · left; exact hc4
          · exfalso
            apply ht3_not
            have h3eq : (K : ℤ) ^ 4 = 25 * v ^ 6 - 15 * (K : ℤ) ^ 2 * v ^ 2 - 9 * (K : ℤ) ^ 2 * (M : ℤ) * v := by
              linarith
            rw [h3eq]
            exact dvd_sub (dvd_sub (hdvd_of_le ht1_dvd (by omega)) (hdvd_of_le ht2_dvd (by omega)))
              (hdvd_of_le ht4_dvd (by omega))

theorem diophantine_obstruction {n m : ℕ} {t : ℤ} (hn : 0 < n) (hpell : n ^ 2 + 4 = 5 * m ^ 2)
    (ht : t ^ 6 = 6000 * (n : ℤ) ^ 2 * t ^ 2 + 10000 * (n : ℤ) ^ 4 + 36000 * (n : ℤ) ^ 2 * (m : ℤ) * t) :
    n = 4 := by
  have hneven : Even n := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hteven : 2 ∣ t := by
      have h2t6 : (2 : ℤ) ∣ t ^ 6 := by
        refine ⟨3000 * (n : ℤ) ^ 2 * t ^ 2 + 5000 * (n : ℤ) ^ 4 + 18000 * (n : ℤ) ^ 2 * (m : ℤ) * t, ?_⟩
        linarith
      exact Int.prime_two.dvd_of_dvd_pow h2t6
    rcases hteven with ⟨u, rfl⟩
    have hdiv16 : 4 * u ^ 6 = 1500 * (n : ℤ) ^ 2 * u ^ 2 + 625 * (n : ℤ) ^ 4 +
        4500 * (n : ℤ) ^ 2 * (m : ℤ) * u := by linarith
    rcases hodd with ⟨r, rfl⟩
    have h4 : (625 * ((2 * r + 1 : ℕ) : ℤ) ^ 4) % 4 = 1 := by
      have : 625 * ((2 * r + 1 : ℕ) : ℤ) ^ 4 =
        4 * (156 * (2 * (r : ℤ) + 1) ^ 4 + 4 * (r : ℤ) ^ 4 + 8 * (r : ℤ) ^ 3 + 6 * (r : ℤ) ^ 2 + 2 * (r : ℤ)) + 1 := by
        push_cast; ring
      omega
    have h0 : (625 * ((2 * r + 1 : ℕ) : ℤ) ^ 4) % 4 = 0 := by
      have : 625 * ((2 * r + 1 : ℕ) : ℤ) ^ 4 =
        4 * (u ^ 6 - 375 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 * u ^ 2 -
          1125 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 * (m : ℤ) * u) := by linarith
      omega
    omega
  rcases hneven with ⟨N, hN⟩
  have hmeven : Even m := by
    have : Even (5 * m ^ 2) := by rw [← hpell, hN]; exact ⟨2 * N ^ 2 + 2, by ring⟩
    rcases Nat.even_mul.mp this with h5 | hm2
    · exact absurd h5 (by decide)
    · exact (Nat.even_pow.mp hm2).1
  rcases hmeven with ⟨M, hM⟩
  have hNM : N ^ 2 + 1 = 5 * M ^ 2 := by nlinarith
  have hNeven : Even N := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨r, rfl⟩
    have h1 : (2 * r + 1) ^ 2 + 1 = 4 * (r ^ 2 + r) + 2 := by ring
    set qM := M / 2
    have h2 : M = 2 * qM + M % 2 := by dsimp [qM]; omega
    rcases (show M % 2 = 0 ∨ M % 2 = 1 by omega) with hm | hm
    · rw [hm, add_zero] at h2
      have h3 : 5 * M ^ 2 = 4 * (5 * qM ^ 2) := by rw [h2]; ring
      omega
    · rw [hm] at h2
      have h3 : 5 * M ^ 2 = 4 * (5 * qM ^ 2 + 5 * qM + 1) + 1 := by rw [h2]; ring
      omega
  rcases hNeven with ⟨K, hK⟩
  have hKpos : 0 < K := by omega
  have hKM : 4 * K ^ 2 + 1 = 5 * M ^ 2 := by nlinarith
  have hn4K : n = 4 * K := by omega
  have hm2M : m = 2 * M := by omega
  have ht' : t ^ 6 = 96000 * (K : ℤ) ^ 2 * t ^ 2 + 2560000 * (K : ℤ) ^ 4 +
      1152000 * (K : ℤ) ^ 2 * (M : ℤ) * t := by
    rw [hn4K, hm2M] at ht; push_cast at ht; linarith
  have h2t : (2 : ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow (n := 6)
    ⟨48000 * (K : ℤ) ^ 2 * t ^ 2 + 1280000 * (K : ℤ) ^ 4 + 576000 * (K : ℤ) ^ 2 * (M : ℤ) * t, by linarith⟩
  rcases h2t with ⟨t1, rfl⟩
  have h2t1 : (2 : ℤ) ∣ t1 := Int.prime_two.dvd_of_dvd_pow (n := 6)
    ⟨3000 * (K : ℤ) ^ 2 * t1 ^ 2 + 20000 * (K : ℤ) ^ 4 + 18000 * (K : ℤ) ^ 2 * (M : ℤ) * t1, by
      have : (2 * t1) ^ 6 = 64 * t1 ^ 6 := by ring
      have : (2 * t1) ^ 2 = 4 * t1 ^ 2 := by ring
      linarith⟩
  rcases h2t1 with ⟨t2, rfl⟩
  have h5t2 : (5 : ℤ) ∣ t2 := by
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    apply hp5.dvd_of_dvd_pow (n := 6)
    refine ⟨75 * (K : ℤ) ^ 2 * t2 ^ 2 + 125 * (K : ℤ) ^ 4 + 225 * (K : ℤ) ^ 2 * (M : ℤ) * t2, ?_⟩
    have : (2 * (2 * t2)) ^ 6 = 4096 * t2 ^ 6 := by ring
    have : (2 * (2 * t2)) ^ 2 = 16 * t2 ^ 2 := by ring
    linarith
  rcases h5t2 with ⟨v, rfl⟩
  have hveq : 25 * v ^ 6 = 15 * (K : ℤ) ^ 2 * v ^ 2 + (K : ℤ) ^ 4 +
      9 * (K : ℤ) ^ 2 * (M : ℤ) * v := by linarith
  let S1 := K.primeFactors.filter fun p => v.natAbs.factorization p = 2 * K.factorization p
  let S2 := K.primeFactors.filter fun p => v.natAbs.factorization p ≠ 2 * K.factorization p
  let A := ∏ p ∈ S1, p ^ K.factorization p
  let B := ∏ p ∈ S2, p ^ (K.factorization p / 5)
  have hApos : 0 < A := Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _
  have hBpos : 0 < B := Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _
  have hv0 : v ≠ 0 := by
    intro h; subst h; simp at hveq
    have : (K : ℤ) ^ 4 = 0 := by linarith
    have : K = 0 := by exact_mod_cast eq_zero_of_pow_eq_zero this
    omega
  have hA_fact : ∀ p, A.factorization p = if p ∈ S1 then K.factorization p else 0 := by
    intro p
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)]
    simp only [Finset.sum_apply']
    by_cases hp : p ∈ S1
    · rw [if_pos hp, Finset.sum_eq_single p]
      · have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        simp [hpr.factorization_pow]
      · intro q hq hqp
        have hqr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd hp h
    · rw [if_neg hp]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun e => hp (e ▸ hq)
      have hqr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
  have hB_fact : ∀ p, B.factorization p = if p ∈ S2 then K.factorization p / 5 else 0 := by
    intro p
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)]
    simp only [Finset.sum_apply']
    by_cases hp : p ∈ S2
    · rw [if_pos hp, Finset.sum_eq_single p]
      · have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        simp [hpr.factorization_pow]
      · intro q hq hqp
        have hqr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd hp h
    · rw [if_neg hp]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun e => hp (e ▸ hq)
      have hqr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
  have hKAB : K = A * B ^ 5 := by
    apply Nat.eq_of_factorization_eq (by omega) (by positivity)
    intro p
    rw [Nat.factorization_mul (by omega) (by positivity), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hA_fact p, hB_fact p]
    by_cases hp : p ∈ K.primeFactors
    · have hpr := Nat.prime_of_mem_primeFactors hp
      have hapos : 0 < K.factorization p := hpr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have hval := (padic_val_lemma hKpos hKM hveq p hpr).2 hapos
      by_cases h1 : v.natAbs.factorization p = 2 * K.factorization p
      · have hS1 : p ∈ S1 := Finset.mem_filter.mpr ⟨hp, h1⟩
        have hS2 : p ∉ S2 := by simp [S2, h1]
        simp [hS1, hS2]
      · have hS1 : p ∉ S1 := by simp [S1, h1]
        have hS2 : p ∈ S2 := Finset.mem_filter.mpr ⟨hp, h1⟩
        simp only [hS1, hS2, ↓reduceIte, zero_add]
        rcases hval with h1' | h5b
        · exact absurd h1' h1
        · omega
    · have hS1 : p ∉ S1 := fun h => hp (Finset.mem_filter.mp h).1
      have hS2 : p ∉ S2 := fun h => hp (Finset.mem_filter.mp h).1
      simp only [hS1, hS2, ↓reduceIte, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
  have hvAB : v.natAbs = (A * B) ^ 2 := by
    apply Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr hv0) (by positivity)
    intro p
    rw [Nat.factorization_pow, Nat.factorization_mul (by omega) (by omega),
        Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, hA_fact p, hB_fact p]
    by_cases hp : p ∈ K.primeFactors
    · have hpr := Nat.prime_of_mem_primeFactors hp
      have hapos : 0 < K.factorization p := hpr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have hval := (padic_val_lemma hKpos hKM hveq p hpr).2 hapos
      by_cases h1 : v.natAbs.factorization p = 2 * K.factorization p
      · have hS1 : p ∈ S1 := Finset.mem_filter.mpr ⟨hp, h1⟩
        have hS2 : p ∉ S2 := by simp [S2, h1]
        simp [hS1, hS2, h1]
      · have hS1 : p ∉ S1 := by simp [S1, h1]
        have hS2 : p ∈ S2 := Finset.mem_filter.mpr ⟨hp, h1⟩
        simp only [hS1, hS2, ↓reduceIte, zero_add]
        rcases hval with h1' | h5b
        · exact absurd h1' h1
        · omega
    · have hS1 : p ∉ S1 := fun h => hp (Finset.mem_filter.mp h).1
      have hS2 : p ∉ S2 := fun h => hp (Finset.mem_filter.mp h).1
      simp only [hS1, hS2, ↓reduceIte, add_zero, mul_zero]
      by_cases hpr : p.Prime
      · have ha0 : K.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
        exact (padic_val_lemma hKpos hKM hveq p hpr).1 ha0
      · exact Nat.factorization_eq_zero_of_not_prime _ hpr
  have hv_pm : v = ((A : ℤ) * (B : ℤ)) ^ 2 ∨ v = -((A : ℤ) * (B : ℤ)) ^ 2 := by
    have h1 : (v.natAbs : ℤ) = ((A : ℤ) * (B : ℤ)) ^ 2 := by rw [hvAB]; push_cast; ring
    rcases Int.natAbs_eq v with h | h <;> [left; right] <;> linarith
  have hAB_pos : (0 : ℤ) < (A : ℤ) ^ 4 * (B : ℤ) ^ 12 := by positivity
  have hM_sq : (25 * (A : ℤ) ^ 8 - 15 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 8) ^ 2 =
      81 * (M : ℤ) ^ 2 := by
    have hK_z : (K : ℤ) = (A : ℤ) * (B : ℤ) ^ 5 := by exact_mod_cast hKAB
    rcases hv_pm with hv_eq | hv_eq
    · have hfac : (A : ℤ) ^ 4 * (B : ℤ) ^ 12 *
          (25 * (A : ℤ) ^ 8 - 15 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 8 - 9 * (M : ℤ)) = 0 := by
        rw [hK_z, hv_eq] at hveq; linear_combination hveq
      have h0 : 25 * (A : ℤ) ^ 8 - 15 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 8 = 9 * (M : ℤ) := by
        rcases mul_eq_zero.mp hfac with ha | hb <;> linarith
      rw [h0]; ring
    · have hfac : (A : ℤ) ^ 4 * (B : ℤ) ^ 12 *
          (25 * (A : ℤ) ^ 8 - 15 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 8 + 9 * (M : ℤ)) = 0 := by
        rw [hK_z, hv_eq] at hveq; linear_combination hveq
      have h0 : 25 * (A : ℤ) ^ 8 - 15 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 8 = -(9 * (M : ℤ)) := by
        rcases mul_eq_zero.mp hfac with ha | hb <;> linarith
      rw [h0]; ring
  have hKM_z : 5 * (M : ℤ) ^ 2 = 4 * ((A : ℤ) * (B : ℤ) ^ 5) ^ 2 + 1 := by
    have : (K : ℤ) = (A : ℤ) * (B : ℤ) ^ 5 := by exact_mod_cast hKAB
    have h1 : 4 * (K : ℤ) ^ 2 + 1 = 5 * (M : ℤ) ^ 2 := by exact_mod_cast hKM
    rw [this] at h1; linarith
  have hdioph : 5 * (25 * (A : ℤ) ^ 8 - 15 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 8) ^ 2 -
      324 * (A : ℤ) ^ 2 * (B : ℤ) ^ 10 = 81 := by
    linear_combination 5 * hM_sq + 81 * hKM_z
  obtain ⟨hA1, hB1⟩ := dioph_AB_eq_one hApos hBpos hdioph
  rw [hn4K, hKAB, hA1, hB1]
  norm_num

/-! ### Section 5: Separability, Discriminant, & Splitting Field Roots -/

lemma quintic_monic (n : ℕ) : (quintic n).Monic := by
  unfold quintic
  have h1 : (X ^ 5 : ℚ[X]).Monic := monic_X_pow 5
  have hdeg : (C (10 * (n : ℚ)) * X ^ 2 + C (24 * (n : ℚ)) : ℚ[X]).degree < (X ^ 5 : ℚ[X]).degree := by
    rw [degree_X_pow]
    calc (C (10 * (n : ℚ)) * X ^ 2 + C (24 * (n : ℚ)) : ℚ[X]).degree
        ≤ max (C (10 * (n : ℚ)) * X ^ 2 : ℚ[X]).degree (C (24 * (n : ℚ)) : ℚ[X]).degree := degree_add_le _ _
      _ ≤ max 2 0 := max_le_max (le_trans (degree_C_mul_X_pow_le 2 _) le_rfl) degree_C_le
      _ < 5 := by decide
  simpa [sub_sub] using h1.sub_of_left hdeg

lemma quintic_natDegree (n : ℕ) : (quintic n).natDegree = 5 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · dsimp [quintic]; compute_degree
  · simp only [quintic, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]; norm_num

lemma quintic_separable {n : ℕ} (hn : 0 < n) : (quintic n).Separable := by
  rw [Polynomial.Separable]
  let q : ℚ := n
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq2 : q ^ 2 + 4 ≠ 0 := by positivity
  have hf' : (quintic n).derivative = C 5 * X * (X ^ 3 - C (4 * q)) := by
    dsimp [quintic, q]
    simp only [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_C,
      zero_mul, sub_zero, mul_one, Nat.cast_ofNat]
    simp only [C_mul, C_ofNat]
    ring
  let u1 : ℚ[X] := -(C 5 * X * (C 4 - X * (X - C q)))
  let v1 : ℚ[X] := X ^ 2 * (C 4 - X * (X - C q)) + C (6 * q) * (X - C q)
  have hbez1 : u1 * quintic n + v1 * (quintic n).derivative = C (120 * q * (q ^ 2 + 4)) * X := by
    rw [hf']
    dsimp only [u1, v1, quintic, q]
    simp only [C_mul, C_add, C_pow, C_ofNat]
    ring
  have hbez0 : (X ^ 4 - C (10 * q) * X) * X - quintic n = C (24 * q) := by
    dsimp only [quintic, q]
    simp only [C_mul, C_ofNat]
    ring
  let d : ℚ := 24 * q * (120 * q * (q ^ 2 + 4))
  have hd0 : d ≠ 0 := by positivity
  refine ⟨C d⁻¹ * ((X ^ 4 - C (10 * q) * X) * u1 - C (120 * q * (q ^ 2 + 4))),
          C d⁻¹ * ((X ^ 4 - C (10 * q) * X) * v1), ?_⟩
  have hcomb : ((X ^ 4 - C (10 * q) * X) * u1 - C (120 * q * (q ^ 2 + 4))) * quintic n +
      ((X ^ 4 - C (10 * q) * X) * v1) * (quintic n).derivative = C d := by
    have h1 : ((X ^ 4 - C (10 * q) * X) * u1 - C (120 * q * (q ^ 2 + 4))) * quintic n +
        ((X ^ 4 - C (10 * q) * X) * v1) * (quintic n).derivative =
        (X ^ 4 - C (10 * q) * X) * (u1 * quintic n + v1 * (quintic n).derivative) -
        C (120 * q * (q ^ 2 + 4)) * quintic n := by ring
    rw [h1, hbez1]
    have h2 : (X ^ 4 - C (10 * q) * X) * (C (120 * q * (q ^ 2 + 4)) * X) -
        C (120 * q * (q ^ 2 + 4)) * quintic n =
        C (120 * q * (q ^ 2 + 4)) * ((X ^ 4 - C (10 * q) * X) * X - quintic n) := by ring
    rw [h2, hbez0, ← map_mul]
    congr 1; dsimp [d]; ring
  calc C d⁻¹ * ((X ^ 4 - C (10 * q) * X) * u1 - C (120 * q * (q ^ 2 + 4))) * quintic n +
        C d⁻¹ * ((X ^ 4 - C (10 * q) * X) * v1) * (quintic n).derivative
      = C d⁻¹ * (((X ^ 4 - C (10 * q) * X) * u1 - C (120 * q * (q ^ 2 + 4))) * quintic n +
          ((X ^ 4 - C (10 * q) * X) * v1) * (quintic n).derivative) := by ring
    _ = C d⁻¹ * C d := by rw [hcomb]
    _ = C (d⁻¹ * d) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hd0, map_one]

lemma deriv_at_root {K : Type*} [CommRing K] (n r a b c d : K)
    (hf : X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) =
      (X - C r) * (X - C a) * (X - C b) * (X - C c) * (X - C d)) :
    (r - a) * (r - b) * (r - c) * (r - d) = 5 * r ^ 4 - 20 * n * r := by
  have hd := congrArg (fun P : K[X] => P.derivative.eval r) hf
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_C,
    zero_mul, add_zero, sub_zero, mul_one, eval_sub, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, eval_zero, eval_one, Nat.cast_ofNat, sub_self] at hd
  linear_combination -hd

lemma disc_sq_field {K : Type*} [Field K] [CharZero K] (n : K) (hn : n ≠ 0) (w0 w1 w2 w3 w4 : K)
    (hf : X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) =
      (X - C w0) * (X - C w1) * (X - C w2) * (X - C w3) * (X - C w4)) :
    ((w1 - w0) * (w2 - w0) * (w3 - w0) * (w4 - w0) * (w2 - w1) * (w3 - w1) * (w4 - w1) *
      (w3 - w2) * (w4 - w2) * (w4 - w3)) ^ 2 = 259200000 * n ^ 4 * (n ^ 2 + 4) := by
  have P0 := deriv_at_root n w0 w1 w2 w3 w4 hf
  have P1 := deriv_at_root n w1 w0 w2 w3 w4 (by rw [hf]; ring)
  have P2 := deriv_at_root n w2 w0 w1 w3 w4 (by rw [hf]; ring)
  have P3 := deriv_at_root n w3 w0 w1 w2 w4 (by rw [hf]; ring)
  have P4 := deriv_at_root n w4 w0 w1 w2 w3 (by rw [hf]; ring)
  have hroot : ∀ r : K, r = w0 ∨ r = w1 ∨ r = w2 ∨ r = w3 ∨ r = w4 →
      r ^ 5 - 10 * n * r ^ 2 - 24 * n = 0 := by
    intro r hr
    have he := congrArg (eval r) hf
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at he
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at he <;> exact he
  have hrel : ∀ r : K, r ^ 5 - 10 * n * r ^ 2 - 24 * n = 0 →
      r * (5 * r ^ 4 - 20 * n * r) = 30 * n * (r ^ 2 + 4) := by
    intro r hr; linear_combination 5 * hr
  have q0 := hrel w0 (hroot w0 (by simp))
  have q1 := hrel w1 (hroot w1 (by simp))
  have q2 := hrel w2 (hroot w2 (by simp))
  have q3 := hrel w3 (hroot w3 (by simp))
  have q4 := hrel w4 (hroot w4 (by simp))
  have hprod0 : w0 * w1 * w2 * w3 * w4 = 24 * n := by
    have he := congrArg (eval 0) hf
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at he
    linear_combination he
  let G : K[X] := X ^ 5 - C (100 * n ^ 2) * X ^ 2 - C (480 * n ^ 2) * X - C (576 * n ^ 2)
  let H : K[X] := (X - C (w0 ^ 2)) * (X - C (w1 ^ 2)) * (X - C (w2 ^ 2)) * (X - C (w3 ^ 2)) * (X - C (w4 ^ 2))
  have hcomp : G.comp (X ^ 2) = H.comp (X ^ 2) := by
    have hG : G.comp (X ^ 2) = -((X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n)) *
        (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n)).comp (-X)) := by
      dsimp only [G]
      simp only [sub_comp, mul_comp, pow_comp, X_comp, C_comp]
      simp only [map_mul, map_pow, map_ofNat]
      ring
    have hH : H.comp (X ^ 2) = -(((X - C w0) * (X - C w1) * (X - C w2) * (X - C w3) * (X - C w4)) *
        ((X - C w0) * (X - C w1) * (X - C w2) * (X - C w3) * (X - C w4)).comp (-X)) := by
      dsimp only [H]
      simp only [sub_comp, mul_comp, pow_comp, X_comp, C_comp]
      simp only [map_pow]
      ring
    rw [hG, hH, hf]
  have hGH : G = H := by
    ext k
    have hc := congrArg (fun P : K[X] => P.coeff (2 * k)) hcomp
    have hcoeff_sq : ∀ P : K[X], (P.comp (X ^ 2)).coeff (2 * k) = P.coeff k := by
      intro P
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · rw [coeff_C_mul, ← pow_mul, coeff_X_pow, if_pos rfl, mul_one]
      · intro b _ hbk
        rw [coeff_C_mul, ← pow_mul, coeff_X_pow]
        have : 2 * k ≠ 2 * b := by omega
        simp [this]
      · intro hk
        rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul, coeff_zero]
    rw [hcoeff_sq G, hcoeff_sq H] at hc
    exact hc
  have hprod4 : (w0 ^ 2 + 4) * (w1 ^ 2 + 4) * (w2 ^ 2 + 4) * (w3 ^ 2 + 4) * (w4 ^ 2 + 4) =
      256 * (n ^ 2 + 4) := by
    have he := congrArg (eval (-4)) hGH
    simp only [G, H, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at he
    linear_combination he
  have hsign : ((w1 - w0) * (w2 - w0) * (w3 - w0) * (w4 - w0) * (w2 - w1) * (w3 - w1) * (w4 - w1) *
      (w3 - w2) * (w4 - w2) * (w4 - w3)) ^ 2 =
      ((w0 - w1) * (w0 - w2) * (w0 - w3) * (w0 - w4)) *
      ((w1 - w0) * (w1 - w2) * (w1 - w3) * (w1 - w4)) *
      ((w2 - w0) * (w2 - w1) * (w2 - w3) * (w2 - w4)) *
      ((w3 - w0) * (w3 - w1) * (w3 - w2) * (w3 - w4)) *
      ((w4 - w0) * (w4 - w1) * (w4 - w2) * (w4 - w3)) := by
    have hneg : ∀ a b : K, a - b = -(b - a) := fun a b => by ring
    rw [hneg w0 w1, hneg w0 w2, hneg w0 w3, hneg w0 w4,
        hneg w1 w2, hneg w1 w3, hneg w1 w4, hneg w2 w3, hneg w2 w4, hneg w3 w4]
    generalize w1 - w0 = a01; generalize w2 - w0 = a02; generalize w3 - w0 = a03
    generalize w4 - w0 = a04; generalize w2 - w1 = a12; generalize w3 - w1 = a13
    generalize w4 - w1 = a14; generalize w3 - w2 = a23; generalize w4 - w2 = a24
    generalize w4 - w3 = a34
    ring
  have h24 : 24 * n ≠ 0 := mul_ne_zero (by norm_num) hn
  apply mul_left_cancel₀ h24
  rw [hsign, P0, P1, P2, P3, P4]
  calc 24 * n * ((5 * w0 ^ 4 - 20 * n * w0) * (5 * w1 ^ 4 - 20 * n * w1) *
          (5 * w2 ^ 4 - 20 * n * w2) * (5 * w3 ^ 4 - 20 * n * w3) * (5 * w4 ^ 4 - 20 * n * w4))
      = (w0 * (5 * w0 ^ 4 - 20 * n * w0)) * (w1 * (5 * w1 ^ 4 - 20 * n * w1)) *
        (w2 * (5 * w2 ^ 4 - 20 * n * w2)) * (w3 * (5 * w3 ^ 4 - 20 * n * w3)) *
        (w4 * (5 * w4 ^ 4 - 20 * n * w4)) := by rw [← hprod0]; ring
    _ = (30 * n * (w0 ^ 2 + 4)) * (30 * n * (w1 ^ 2 + 4)) * (30 * n * (w2 ^ 2 + 4)) *
        (30 * n * (w3 ^ 2 + 4)) * (30 * n * (w4 ^ 2 + 4)) := by rw [q0, q1, q2, q3, q4]
    _ = (30 * n) ^ 5 * ((w0 ^ 2 + 4) * (w1 ^ 2 + 4) * (w2 ^ 2 + 4) * (w3 ^ 2 + 4) * (w4 ^ 2 + 4)) := by ring
    _ = (30 * n) ^ 5 * (256 * (n ^ 2 + 4)) := by rw [hprod4]
    _ = 24 * n * (259200000 * n ^ 4 * (n ^ 2 + 4)) := by ring

lemma divided_diffs {K : Type*} [Field K] (w0 w1 w2 w3 w4 n : K)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3) (h04 : w0 ≠ w4)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4)
    (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h34 : w3 ≠ w4)
    (r0 : w0 ^ 5 - 10 * n * w0 ^ 2 - 24 * n = 0)
    (r1 : w1 ^ 5 - 10 * n * w1 ^ 2 - 24 * n = 0)
    (r2 : w2 ^ 5 - 10 * n * w2 ^ 2 - 24 * n = 0)
    (r3 : w3 ^ 5 - 10 * n * w3 ^ 2 - 24 * n = 0)
    (r4 : w4 ^ 5 - 10 * n * w4 ^ 2 - 24 * n = 0) :
    w0 ^ 5 = 10 * n * w0 ^ 2 + 24 * n ∧
    w1 ^ 4 = -(w0 * w1 ^ 3 + w0 ^ 2 * w1 ^ 2 + w0 ^ 3 * w1 + w0 ^ 4) + 10 * n * (w1 + w0) ∧
    w2 ^ 3 = -(w0 + w1) * w2 ^ 2 - (w0 ^ 2 + w0 * w1 + w1 ^ 2) * w2 -
      (w0 ^ 3 + w0 ^ 2 * w1 + w0 * w1 ^ 2 + w1 ^ 3) + 10 * n ∧
    w3 ^ 2 = -(w0 + w1 + w2) * w3 - (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w0 * w1 + w0 * w2 + w1 * w2) ∧
    w4 = -(w0 + w1 + w2 + w3) := by
  have dd1 : ∀ a b : K, a ≠ b → a ^ 5 - 10 * n * a ^ 2 - 24 * n = 0 →
      b ^ 5 - 10 * n * b ^ 2 - 24 * n = 0 →
      b ^ 4 + a * b ^ 3 + a ^ 2 * b ^ 2 + a ^ 3 * b + a ^ 4 - 10 * n * (b + a) = 0 := by
    intro a b hab ha hb
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab.symm)
    rw [mul_zero]
    linear_combination hb - ha
  have d01 := dd1 w0 w1 h01 r0 r1
  have d02 := dd1 w0 w2 h02 r0 r2
  have d03 := dd1 w0 w3 h03 r0 r3
  have d04 := dd1 w0 w4 h04 r0 r4
  have dd2 : ∀ c d : K, c ≠ d →
      c ^ 4 + w0 * c ^ 3 + w0 ^ 2 * c ^ 2 + w0 ^ 3 * c + w0 ^ 4 - 10 * n * (c + w0) = 0 →
      d ^ 4 + w0 * d ^ 3 + w0 ^ 2 * d ^ 2 + w0 ^ 3 * d + w0 ^ 4 - 10 * n * (d + w0) = 0 →
      d ^ 3 + (w0 + c) * d ^ 2 + (w0 ^ 2 + w0 * c + c ^ 2) * d +
        (w0 ^ 3 + w0 ^ 2 * c + w0 * c ^ 2 + c ^ 3) - 10 * n = 0 := by
    intro c d hcd hc hd
    apply mul_left_cancel₀ (sub_ne_zero.mpr hcd.symm)
    rw [mul_zero]
    linear_combination hd - hc
  have d12 := dd2 w1 w2 h12 d01 d02
  have d13 := dd2 w1 w3 h13 d01 d03
  have d14 := dd2 w1 w4 h14 d01 d04
  have dd3 : ∀ c d : K, c ≠ d →
      c ^ 3 + (w0 + w1) * c ^ 2 + (w0 ^ 2 + w0 * w1 + w1 ^ 2) * c +
        (w0 ^ 3 + w0 ^ 2 * w1 + w0 * w1 ^ 2 + w1 ^ 3) - 10 * n = 0 →
      d ^ 3 + (w0 + w1) * d ^ 2 + (w0 ^ 2 + w0 * w1 + w1 ^ 2) * d +
        (w0 ^ 3 + w0 ^ 2 * w1 + w0 * w1 ^ 2 + w1 ^ 3) - 10 * n = 0 →
      d ^ 2 + (w0 + w1 + c) * d + (w0 ^ 2 + w1 ^ 2 + c ^ 2 + w0 * w1 + w0 * c + w1 * c) = 0 := by
    intro c d hcd hc hd
    apply mul_left_cancel₀ (sub_ne_zero.mpr hcd.symm)
    rw [mul_zero]
    linear_combination hd - hc
  have d23 := dd3 w2 w3 h23 d12 d13
  have d24 := dd3 w2 w4 h24 d12 d14
  have d34 : w4 + w0 + w1 + w2 + w3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h34.symm)
    rw [mul_zero]
    linear_combination d24 - d23
  refine ⟨by linear_combination r0, by linear_combination d01, by linear_combination d12,
    by linear_combination d23, by linear_combination d34⟩

def vanderProd {K : Type*} [CommRing K] (w : Fin 5 → K) : K :=
  (w 1 - w 0) * (w 2 - w 0) * (w 3 - w 0) * (w 4 - w 0) *
  (w 2 - w 1) * (w 3 - w 1) * (w 4 - w 1) *
  (w 3 - w 2) * (w 4 - w 2) * (w 4 - w 3)

lemma vanderProd_eq_det {K : Type*} [CommRing K] (w : Fin 5 → K) :
    vanderProd w = (Matrix.vandermonde w).det := by
  rw [Matrix.det_vandermonde]
  have hIoi : ∀ i : Fin 5, ∏ j ∈ Finset.Ioi i, (w j - w i) =
      ∏ j : Fin 5, if i.val < j.val then (w j - w i) else 1 := fun i => by
    rw [← Finset.prod_filter]
    congr 1; ext j
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  simp only [Fin.prod_univ_five, hIoi, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  dsimp only [vanderProd]
  ring

lemma vanderProd_comp_perm {K : Type*} [CommRing K] (w : Fin 5 → K) (π : Equiv.Perm (Fin 5)) :
    vanderProd (w ∘ π) = (Equiv.Perm.sign π : ℤ) * vanderProd w := by
  rw [vanderProd_eq_det, vanderProd_eq_det]
  have hsub : Matrix.vandermonde (w ∘ π) = (Matrix.vandermonde w).submatrix π id := by
    ext i j; simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute]

lemma rootSet_equiv_fin5 {n : ℕ} (hn : 0 < n) :
    let f := quintic n
    let K := f.SplittingField
    ∃ (e : Fin 5 ≃ f.rootSet K),
      f.map (algebraMap ℚ K) =
        (X - C (e 0 : K)) * (X - C (e 1 : K)) * (X - C (e 2 : K)) *
        (X - C (e 3 : K)) * (X - C (e 4 : K)) := by
  classical
  intro f K
  have hsep : f.Separable := quintic_separable hn
  have hmon : f.Monic := quintic_monic n
  have hdeg : f.natDegree = 5 := quintic_natDegree n
  have hsplits : (f.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits f
  have hnodup : (f.map (algebraMap ℚ K)).roots.Nodup :=
    Polynomial.nodup_roots (hsep.map)
  have hcard_roots : (f.map (algebraMap ℚ K)).roots.card = 5 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, natDegree_map, hdeg]
  have hcard_rootSet : Fintype.card (f.rootSet K) = 5 := by
    rw [← Nat.card_eq_fintype_card, Polynomial.rootSet_def, Nat.card_coe_set_eq,
        Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have e : Fin 5 ≃ f.rootSet K := (Fintype.equivFinOfCardEq hcard_rootSet).symm
  refine ⟨e, ?_⟩
  have hprod : f.map (algebraMap ℚ K) = ((f.map (algebraMap ℚ K)).roots.map fun a => X - C a).prod := by
    have hmonK : (f.map (algebraMap ℚ K)).Monic := hmon.map _
    simpa [hmonK.leadingCoeff] using Polynomial.Splits.eq_prod_roots hsplits
  have hfinset : (f.map (algebraMap ℚ K)).roots.toFinset = Finset.univ.image (fun i : Fin 5 => (e i : K)) := by
    ext x
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hmem : x ∈ f.rootSet K := by
        rw [Polynomial.rootSet_def]; exact Multiset.mem_toFinset.mpr hx
      exact ⟨e.symm ⟨x, hmem⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      let x : K := (e i : K)
      have hmem : x ∈ f.rootSet K := (e i).2
      rw [Polynomial.rootSet_def] at hmem
      exact Multiset.mem_toFinset.mp hmem
  have hprod_fin : ((f.map (algebraMap ℚ K)).roots.map fun a => X - C a).prod =
      ∏ i : Fin 5, (X - C (e i : K)) := by
    have h1 : (f.map (algebraMap ℚ K)).roots = (f.map (algebraMap ℚ K)).roots.toFinset.val :=
      (Multiset.dedup_eq_self.mpr hnodup).symm
    rw [h1, hfinset]
    change ∏ a ∈ Finset.univ.image (fun i : Fin 5 => (e i : K)), (X - C a) = _
    rw [Finset.prod_image]
    intro i _ j _ hij
    exact e.injective (Subtype.ext hij)
  rw [hprod, hprod_fin, Fin.prod_univ_five]

/-! ### Section 6: Group Theory on A_5 and D_5 -/

lemma eq_top_of_fifteen_dvd (H : Subgroup (alternatingGroup (Fin 5)))
    (hdiv : 15 ∣ Nat.card H) : H = ⊤ := by
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]
    norm_num [Nat.factorial]
  have hbalance := H.index_mul_card
  rw [hcard] at hbalance
  have hmin : 15 ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos hdiv
  have hidx : H.index ≤ 4 := by
    by_contra! hh
    have := Nat.mul_le_mul (show 5 ≤ H.index by omega) hmin
    omega
  have hcore : H.normalCore.index ∣ H.index.factorial := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card,
      ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom _ (_ ⧸ H)).range
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5)
      (N := H.normalCore) (by simp) with hbot | htop
  · rw [hbot, Subgroup.index_bot, hcard] at hcore
    have hlo := Nat.le_of_dvd (Nat.factorial_pos _) hcore
    have hhi := Nat.factorial_le hidx
    norm_num [Nat.factorial] at hhi
    omega
  · exact top_le_iff.mp (htop ▸ H.normalCore_le)

lemma card_ne_twenty_of_le_A5 (H : Subgroup (alternatingGroup (Fin 5))) :
    Nat.card H ≠ 20 := by
  intro h20
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have hbalance := H.index_mul_card
  rw [hcard, h20] at hbalance
  have hidx : H.index = 3 := by omega
  have hcore : H.normalCore.index ∣ H.index.factorial := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card,
      ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom _ (_ ⧸ H)).range
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5)
      (N := H.normalCore) (by simp) with hbot | htop
  · rw [hbot, Subgroup.index_bot, hcard, hidx] at hcore
    norm_num [Nat.factorial] at hcore
  · have htopH : H = ⊤ := top_le_iff.mp (htop ▸ H.normalCore_le)
    rw [htopH, Subgroup.index_top] at hidx
    omega

lemma order3_fixes_point (g : Equiv.Perm (Fin 5)) (hg : g ^ 3 = 1) : ∃ i : Fin 5, g i = i := by
  by_contra! hnofix
  have h3 : ∀ x : Fin 5, g (g (g x)) = x := fun x => by
    have := congrArg (fun p : Equiv.Perm (Fin 5) => p x) hg
    simpa [pow_succ, Equiv.Perm.mul_apply] using this
  have hdistinct : ∀ x : Fin 5, x ≠ g x ∧ g x ≠ g (g x) ∧ g (g x) ≠ x := by
    intro x
    refine ⟨Ne.symm (hnofix x), fun e => hnofix (g x) e.symm, fun e => ?_⟩
    have := congrArg g e
    rw [h3 x] at this
    exact hnofix x this.symm
  have hex : ∃ y : Fin 5, y ≠ 0 ∧ y ≠ g 0 ∧ y ≠ g (g 0) := by
    by_contra! hall
    have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {0, g 0, g (g 0)} := by
      intro y _
      by_cases h0 : y = 0
      · simp [h0]
      · by_cases h1 : y = g 0
        · simp [h1]
        · simp [hall y h0 h1]
    have hle := Finset.card_le_card hsub
    have hcard : ({0, g 0, g (g 0)} : Finset (Fin 5)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    simp at hle; omega
  rcases hex with ⟨y, hy0, hy1, hy2⟩
  have hdisj : ∀ a ∈ ({0, g 0, g (g 0)} : Finset (Fin 5)),
      a ≠ y ∧ a ≠ g y ∧ a ≠ g (g y) := by
    intro a ha
    have hgy0 : g y ≠ 0 := fun e => hy2 (by have := congrArg g (congrArg g e); rw [h3 y] at this; exact this)
    have hggy0 : g (g y) ≠ 0 := fun e => hy1 (by have := congrArg g e; rw [h3 y] at this; exact this)
    have hgy1 : g y ≠ g 0 := fun e => hy0 (g.injective e)
    have hggy1 : g (g y) ≠ g 0 := fun e => hy2 (by have := congrArg g e; rw [h3 y] at this; exact this)
    have hgy2 : g y ≠ g (g 0) := fun e => hy1 (g.injective e)
    have hggy2 : g (g y) ≠ g (g 0) := fun e => hy0 (g.injective (g.injective e))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨hy0.symm, hgy0.symm, hggy0.symm⟩
    · exact ⟨hy1.symm, hgy1.symm, hggy1.symm⟩
    · exact ⟨hy2.symm, hgy2.symm, hggy2.symm⟩
  let S : Finset (Fin 5) := {0, g 0, g (g 0), y, g y, g (g y)}
  have hcard6 : S.card = 6 := by
    have h0 := hdistinct 0
    have hy := hdistinct y
    have d0 := hdisj 0 (by simp)
    have d1 := hdisj (g 0) (by simp)
    have d2 := hdisj (g (g 0)) (by simp)
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp [h0.1, h0.2.2.symm, d0.1, d0.2.1, d0.2.2]),
        Finset.card_insert_of_notMem (by simp [h0.2.1, d1.1, d1.2.1, d1.2.2]),
        Finset.card_insert_of_notMem (by simp [d2.1, d2.2.1, d2.2.2]),
        Finset.card_insert_of_notMem (by simp [hy.1, hy.2.2.symm]),
        Finset.card_insert_of_notMem (by simp [hy.2.1]),
        Finset.card_singleton]
  have hle5 : S.card ≤ 5 := by simpa using Finset.card_le_univ S
  omega

def cycle5 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    invFun := fun i => ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
    left_inv := by decide
    right_inv := by decide }

def scale2Perm : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
    invFun := fun i => ⟨(3 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
    left_inv := by decide
    right_inv := by decide }

def scale3Perm : Equiv.Perm (Fin 5) := scale2Perm.symm

def revPerm : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ⟨(5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩
    invFun := fun i => ⟨(5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩
    left_inv := by decide
    right_inv := by decide }

lemma sign_cycle5 : Equiv.Perm.sign cycle5 = 1 := by decide
lemma sign_scale2 : Equiv.Perm.sign scale2Perm = -1 := by decide
lemma sign_scale3 : Equiv.Perm.sign scale3Perm = -1 := by decide

lemma cycle5_pow_apply (k : ℕ) (x : Fin 5) : ((cycle5 ^ k) x).val = (x.val + k) % 5 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((cycle5 ^ k) x).val + 1) % 5 = (x.val + (k + 1)) % 5
    rw [ih]
    omega

lemma even_normalizer_cycle5_form (g : Equiv.Perm (Fin 5)) (heven : Equiv.Perm.sign g = 1)
    (r : Fin 5) (hconj : g * cycle5 = cycle5 ^ r.val * g) :
    ∃ c : Fin 5, g = cycle5 ^ c.val ∨ g = cycle5 ^ c.val * revPerm := by
  have hstep : ∀ x : Fin 5, (g (cycle5 x)).val = ((g x).val + r.val) % 5 := by
    intro x
    have h := congrArg (fun p : Equiv.Perm (Fin 5) => (p x).val) hconj
    simpa [Equiv.Perm.mul_apply, cycle5_pow_apply] using h
  have hlin : ∀ i : Fin 5, (g i).val = ((g 0).val + r.val * i.val) % 5 := by
    intro i
    rcases i with ⟨v, hv⟩
    induction v with
    | zero => simp [Nat.mod_eq_of_lt (g 0).isLt]
    | succ v ih =>
      have hv' : v < 5 := by omega
      have h1 := hstep ⟨v, hv'⟩
      have hcyc : cycle5 ⟨v, hv'⟩ = ⟨v + 1, hv⟩ := by
        ext; simp [cycle5, Nat.mod_eq_of_lt hv]
      rw [hcyc, ih hv'] at h1
      rw [h1]
      have : (g 0).val + r.val * (v + 1) = (g 0).val + r.val * v + r.val := by ring
      rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  let c : Fin 5 := g 0
  fin_cases r
  · exfalso
    have h0 : g 0 = g 1 := Fin.ext (by rw [hlin 0, hlin 1]; simp)
    exact absurd (g.injective h0) (by decide)
  · refine ⟨c, Or.inl ?_⟩
    ext i; rw [hlin i, cycle5_pow_apply]; dsimp [c]; omega
  · exfalso
    have hg : g = cycle5 ^ c.val * scale2Perm := by
      ext i; rw [hlin i, Equiv.Perm.mul_apply, cycle5_pow_apply]
      simp only [scale2Perm, Equiv.coe_fn_mk, c]; omega
    rw [hg, map_mul, map_pow, sign_cycle5, one_pow, one_mul, sign_scale2] at heven
    exact absurd heven (by decide)
  · exfalso
    have hg : g = cycle5 ^ c.val * scale3Perm := by
      ext i; rw [hlin i, Equiv.Perm.mul_apply, cycle5_pow_apply]
      simp only [scale3Perm, scale2Perm, Equiv.symm, Equiv.coe_fn_mk, c]; omega
    rw [hg, map_mul, map_pow, sign_cycle5, one_pow, one_mul, sign_scale3] at heven
    exact absurd heven (by decide)
  · refine ⟨c, Or.inr ?_⟩
    ext i; rw [hlin i, Equiv.Perm.mul_apply, cycle5_pow_apply]
    simp only [revPerm, Equiv.coe_fn_mk, c]
    fin_cases i <;> omega

lemma d5_preserves_pentagon {K : Type*} [CommRing K] (w : Fin 5 → K) (c : Fin 5)
    (g : Equiv.Perm (Fin 5)) (hg : g = cycle5 ^ c.val ∨ g = cycle5 ^ c.val * revPerm) :
    w (g 0) * w (g 1) + w (g 1) * w (g 2) + w (g 2) * w (g 3) +
      w (g 3) * w (g 4) + w (g 4) * w (g 0) =
    w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0 := by
  have h1 : ∀ i : Fin 5, cycle5 i =
      match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0 := by decide
  have h2 : ∀ i : Fin 5, revPerm i =
      match i with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 := by decide
  rcases hg with rfl | rfl <;> fin_cases c <;>
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, h1, h2] <;> ring

lemma subgroup_A5_no_three_fixes_pentagon {H : Subgroup (alternatingGroup (Fin 5))}
    (h5 : 5 ∣ Nat.card H) (hnot3 : ¬ (3 ∣ Nat.card H)) :
    ∃ u : Equiv.Perm (Fin 5), ∀ g ∈ H,
      ∃ c : Fin 5, u⁻¹ * (g : Equiv.Perm (Fin 5)) * u = cycle5 ^ c.val ∨
        u⁻¹ * (g : Equiv.Perm (Fin 5)) * u = cycle5 ^ c.val * revPerm := by
  classical
  have hcard60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have hdvd60 : Nat.card H ∣ 60 := by
    rw [← hcard60]; exact Subgroup.card_subgroup_dvd_card H
  have hne20 : Nat.card H ≠ 20 := card_ne_twenty_of_le_A5 H
  have hHcard : Nat.card H = 5 ∨ Nat.card H = 10 := by
    have hle : Nat.card H ≤ 60 := Nat.le_of_dvd (by decide) hdvd60
    rcases h5 with ⟨k, hk⟩
    have hk_le : k ≤ 12 := by omega
    have hk_pos : 0 < k := by
      have := Nat.card_pos (α := H); omega
    rw [hk] at hdvd60 hnot3 hne20
    interval_cases k
    · left; omega
    · right; omega
    · exfalso; exact hnot3 (by decide)
    · exfalso; exact hne20 (by decide)
    · exfalso; norm_num at hdvd60
    · exfalso; exact hnot3 (by decide)
    · exfalso; norm_num at hdvd60
    · exfalso; norm_num at hdvd60
    · exfalso; exact hnot3 (by decide)
    · exfalso; norm_num at hdvd60
    · exfalso; norm_num at hdvd60
    · exfalso; exact hnot3 (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5fin : 5 ∣ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨τ, hτord⟩ := exists_prime_orderOf_dvd_card 5 h5fin
  let τp : Equiv.Perm (Fin 5) := τ.1
  have hτ_perm_ord : orderOf τp = 5 := by
    let hom : H →* Equiv.Perm (Fin 5) := (alternatingGroup (Fin 5)).subtype.comp H.subtype
    have hinj : Function.Injective hom := Subtype.val_injective.comp Subtype.val_injective
    have h1 : orderOf τp = orderOf τ := orderOf_injective hom hinj τ
    rw [h1, hτord]
  have hτne1 : τp ≠ 1 := by
    intro h; rw [h, orderOf_one] at hτ_perm_ord; omega
  have hex0 : ∃ x0 : Fin 5, τp x0 ≠ x0 := by
    by_contra! hfix
    exact hτne1 (Equiv.ext hfix)
  rcases hex0 with ⟨x0, hx0⟩
  have hτ5 : τp ^ 5 = 1 := by
    have h1 := pow_orderOf_eq_one τp
    rw [hτ_perm_ord] at h1
    exact h1
  have hinj_orb : Function.Injective (fun i : Fin 5 => (τp ^ i.val) x0) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    let d := j.val - i.val
    have hd1 : 0 < d := by omega
    have hd5 : d < 5 := by omega
    have hfix_d : (τp ^ d) x0 = x0 := by
      have h1 : (τp ^ i.val) ((τp ^ d) x0) = (τp ^ i.val) x0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + d = j.val by omega, hij]
      exact (τp ^ i.val).injective h1
    have hcop : ∃ m : ℕ, (m * d) % 5 = 1 := by
      interval_cases d
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨4, by decide⟩
    rcases hcop with ⟨m, hm⟩
    have hfix_md : (τp ^ (m * d)) x0 = x0 := by
      rw [mul_comm, pow_mul]
      clear hm
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix_d]
    have hmod : τp ^ (m * d) = τp := by
      rw [show m * d = 5 * (m * d / 5) + (m * d) % 5 by omega, hm, pow_add, pow_mul, hτ5, one_pow,
          one_mul, pow_one]
    rw [hmod] at hfix_md
    exact hx0 hfix_md
  let u : Equiv.Perm (Fin 5) := Equiv.ofBijective (fun i : Fin 5 => (τp ^ i.val) x0)
    (Finite.injective_iff_bijective.mp hinj_orb)
  have hu_conj : u⁻¹ * τp * u = cycle5 := by
    apply Equiv.ext; intro i
    apply u.injective
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    change τp ((τp ^ i.val) x0) = (τp ^ ((i.val + 1) % 5)) x0
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases h4 : i.val < 4
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < 5)]
    · have hi4 : i.val = 4 := by omega
      rw [hi4, hτ5]; simp
  let C : Subgroup H := Subgroup.zpowers τ
  have hCcard : Nat.card C = 5 := by rw [Nat.card_zpowers, hτord]
  have hCnorm : ∀ g : H, g * τ * g⁻¹ ∈ C := by
    intro g
    rcases hHcard with h5' | h10
    · have htop : C = ⊤ := Subgroup.eq_top_of_card_eq C (by rw [hCcard, h5'])
      rw [htop]; trivial
    · have hidx2 : C.index = 2 := by
        have hb := C.index_mul_card
        rw [hCcard, h10] at hb
        omega
      have _ : C.Normal := Subgroup.normal_of_index_eq_two hidx2
      exact Subgroup.Normal.conj_mem ‹C.Normal› τ (Subgroup.mem_zpowers τ) g
  refine ⟨u, fun g hg => ?_⟩
  have hmemC : ⟨g, hg⟩ * τ * ⟨g, hg⟩⁻¹ ∈ C := hCnorm ⟨g, hg⟩
  rw [Subgroup.mem_zpowers_iff] at hmemC
  rcases hmemC with ⟨k, hk⟩
  have hk_perm : (g : Equiv.Perm (Fin 5)) * τp * (g : Equiv.Perm (Fin 5))⁻¹ = τp ^ k := by
    have := congrArg (fun x : H => (x.1 : Equiv.Perm (Fin 5))) hk
    simpa [τp] using this.symm
  let r : Fin 5 := ⟨(k % 5).toNat, by omega⟩
  have hτk : τp ^ k = τp ^ r.val := by
    have hk_eq : k = 5 * (k / 5) + k % 5 := (Int.mul_ediv_add_emod k 5).symm
    have hnn : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
    rw [hk_eq, zpow_add, zpow_mul, show (τp : Equiv.Perm (Fin 5)) ^ (5 : ℤ) = 1 from by exact_mod_cast hτ5,
        one_zpow, one_mul]
    rw [show k % 5 = (r.val : ℤ) from by dsimp [r]; omega, zpow_natCast]
  rw [hτk] at hk_perm
  let g' : Equiv.Perm (Fin 5) := u⁻¹ * (g : Equiv.Perm (Fin 5)) * u
  have hg'_even : Equiv.Perm.sign g' = 1 := by
    dsimp [g']
    rw [map_mul, map_mul, Equiv.Perm.mem_alternatingGroup.mp g.2, mul_one, ← map_mul,
        inv_mul_cancel, map_one]
  have hconj' : g' * cycle5 = cycle5 ^ r.val * g' := by
    rw [← hu_conj]
    have hpow : (u⁻¹ * τp * u) ^ r.val = u⁻¹ * τp ^ r.val * u := by
      induction r.val with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, ih]; group
    have h1 : g' * (u⁻¹ * τp * u) = u⁻¹ * ((g : Equiv.Perm (Fin 5)) * τp) * u := by
      dsimp [g']; group
    have h2 : (u⁻¹ * τp * u) ^ r.val * g' = u⁻¹ * (τp ^ r.val * (g : Equiv.Perm (Fin 5))) * u := by
      rw [hpow]; dsimp [g']; group
    rw [h1, h2]
    have h3 : (g : Equiv.Perm (Fin 5)) * τp = τp ^ r.val * (g : Equiv.Perm (Fin 5)) := by
      calc (g : Equiv.Perm (Fin 5)) * τp
          = ((g : Equiv.Perm (Fin 5)) * τp * (g : Equiv.Perm (Fin 5))⁻¹) * (g : Equiv.Perm (Fin 5)) := by group
        _ = τp ^ r.val * (g : Equiv.Perm (Fin 5)) := by rw [hk_perm]
    rw [h3]
  exact even_normalizer_cycle5_form g' hg'_even r hconj'

/-! ### Section 7: Rational Root Theorem & Main Proof Assembly -/

lemma rat_root_is_int {q : ℚ} {a b c : ℤ}
    (h : q ^ 6 + (a : ℚ) * q ^ 2 + (b : ℚ) * q + (c : ℚ) = 0) :
    ∃ s : ℤ, q = (s : ℚ) := by
  have hden : q.den = 1 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hq] at h
    have hclr : (q.num : ℚ) ^ 6 + (a : ℚ) * (q.num : ℚ) ^ 2 * (q.den : ℚ) ^ 4 +
        (b : ℚ) * (q.num : ℚ) * (q.den : ℚ) ^ 5 + (c : ℚ) * (q.den : ℚ) ^ 6 = 0 := by
      have hm := congrArg (fun x : ℚ => x * (q.den : ℚ) ^ 6) h
      simp only [zero_mul] at hm
      rw [← hm]; field_simp [hd0]
    have hint : q.num ^ 6 + a * q.num ^ 2 * (q.den : ℤ) ^ 4 +
        b * q.num * (q.den : ℤ) ^ 5 + c * (q.den : ℤ) ^ 6 = 0 := by exact_mod_cast hclr
    have hdvd : (q.den : ℤ) ∣ q.num ^ 6 := by
      refine ⟨-(a * q.num ^ 2 * (q.den : ℤ) ^ 3 + b * q.num * (q.den : ℤ) ^ 4 + c * (q.den : ℤ) ^ 5), ?_⟩
      linarith
    have hdvd_nat : q.den ∣ q.num.natAbs ^ 6 := by
      rw [← Int.natAbs_pow]
      exact Int.natCast_dvd.mp hdvd
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 6) :=
      q.reduced.symm.pow_right 6
    exact Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  exact ⟨q.num, by rw [← Rat.num_div_den q, hden]; simp⟩

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { toEquiv := e.permCongr
    map_mul' := fun σ τ => by
      apply Equiv.ext; intro x
      simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }

noncomputable def galRootPerm (f : ℚ[X]) : f.Gal →* Equiv.Perm (f.rootSet f.SplittingField) :=
  { toFun := fun σ =>
      { toFun := fun x => ⟨σ x.1, Polynomial.rootSet_mapsTo σ.toAlgHom x.2⟩
        invFun := fun x => ⟨σ.symm x.1, Polynomial.rootSet_mapsTo σ.symm.toAlgHom x.2⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) }
    map_one' := by apply Equiv.ext; intro x; apply Subtype.ext; rfl
    map_mul' := fun σ τ => by apply Equiv.ext; intro x; apply Subtype.ext; rfl }

lemma galRootPerm_coe (f : ℚ[X]) (σ : f.Gal) (x : f.rootSet f.SplittingField) :
    (galRootPerm f σ x : f.SplittingField) = σ (x : f.SplittingField) := rfl

lemma galRootPerm_injective (f : ℚ[X]) : Function.Injective (galRootPerm f) := by
  intro σ τ h
  haveI : Polynomial.IsSplittingField ℚ f.SplittingField f :=
    Polynomial.IsSplittingField.splittingField f
  have htop : Algebra.adjoin ℚ (f.rootSet f.SplittingField) = ⊤ :=
    Polynomial.IsSplittingField.adjoin_rootSet f.SplittingField f
  have hhom : σ.toAlgHom = τ.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top htop
    intro x hx
    exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp h ⟨x, hx⟩)
  exact AlgEquiv.coe_toAlgHom_injective hhom

lemma not_A5_four : ¬ Nonempty ((quintic 4).Gal ≃* alternatingGroup (Fin 5)) := by
  rintro ⟨iso⟩
  let f := quintic 4
  let K := f.SplittingField
  have hsep : f.Separable := quintic_separable (by decide)
  haveI : Fact (f.map (algebraMap ℚ K)).Splits := ⟨Polynomial.SplittingField.splits f⟩
  obtain ⟨e, _⟩ := rootSet_equiv_fin5 (n := 4) (by decide)
  let φ : f.Gal →* Equiv.Perm (Fin 5) :=
    (permCongrMulEquiv e.symm).toMonoidHom.comp (galRootPerm f)
  let c3 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc3_even : c3 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have hc3_pow_raw : c3 ^ 3 = 1 := by decide
  have hc3_pow : (⟨c3, hc3_even⟩ : alternatingGroup (Fin 5)) ^ 3 = 1 :=
    Subtype.ext (by simpa using hc3_pow_raw)
  have hc3_ne1 : (⟨c3, hc3_even⟩ : alternatingGroup (Fin 5)) ≠ 1 := by
    intro h
    have h0 : c3 0 = 0 := congrArg (fun p : alternatingGroup (Fin 5) => (p.1 : Equiv.Perm (Fin 5)) 0) h
    have hbad : c3 0 ≠ 0 := by decide
    exact hbad h0
  let σ : f.Gal := iso.symm ⟨c3, hc3_even⟩
  have hσ3 : σ ^ 3 = 1 := by
    dsimp [σ]; rw [← map_pow, hc3_pow, map_one]
  have hσne1 : σ ≠ 1 := by
    intro h; apply hc3_ne1
    have := congrArg iso h
    simpa [σ] using this
  have hφσ3 : (φ σ) ^ 3 = 1 := by rw [← map_pow, hσ3, map_one]
  obtain ⟨i0, hi0⟩ := order3_fixes_point (φ σ) hφσ3
  -- σ fixes the root R = (e i0 : K)!
  let R : K := (e i0 : K)
  have hσR : σ R = R := by
    have hact : (galRootPerm f σ) (e i0) = e i0 := by
      have h1 : φ σ i0 = i0 := hi0
      dsimp [φ, permCongrMulEquiv] at h1
      simpa [Equiv.permCongr_apply] using congrArg e h1
    have h3 := congrArg Subtype.val hact
    rwa [galRootPerm_coe] at h3
  have hR_root : R ^ 5 - 40 * R ^ 2 - 96 = 0 := by
    have hmem : R ∈ f.rootSet K := (e i0).2
    rw [Polynomial.mem_rootSet] at hmem
    have he := hmem.2
    have he' : R ^ 5 - 10 * 4 * R ^ 2 - 24 * 4 = 0 := by
      simpa [f, quintic, aeval_def, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] using he
    linear_combination he'
  -- Explicit quadratic factorization over Q(R)!
  let S1 : K := 2 - 2 * R + R ^ 2 / 6 - R ^ 3 / 12 + R ^ 4 / 24
  let P1 : K := -8 - 6 * R - R ^ 2 / 3 + R ^ 3 / 6 + R ^ 4 / 6
  let S2 : K := -2 + R - R ^ 2 / 6 + R ^ 3 / 12 - R ^ 4 / 24
  let P2 : K := 4 + 2 * R
  have hσS1 : σ S1 = S1 := by
    dsimp [S1]; simp only [map_add, map_sub, map_div₀, map_pow, map_mul, map_ofNat, hσR]
  have hσP1 : σ P1 = P1 := by
    dsimp [P1]; simp only [map_add, map_sub, map_neg, map_div₀, map_pow, map_mul, map_ofNat, hσR]
  have hσS2 : σ S2 = S2 := by
    dsimp [S2]; simp only [map_add, map_sub, map_neg, map_div₀, map_pow, map_mul, map_ofNat, hσR]
  have hσP2 : σ P2 = P2 := by
    dsimp [P2]; simp only [map_add, map_mul, map_ofNat, hσR]
  have hquad_sq : ∀ (S P x : K), σ S = S → σ P = P → x ^ 2 - S * x + P = 0 → σ (σ x) = x := by
    intro S P x hS hP hx
    have hσx : (σ x) ^ 2 - S * (σ x) + P = 0 := by
      have := congrArg σ hx
      simpa [map_add, map_sub, map_mul, map_pow, hS, hP] using this
    have hfac2 : (σ x - x) * (σ x + x - S) = 0 := by linear_combination hσx - hx
    rcases mul_eq_zero.mp hfac2 with h1 | h2
    · have e1 : σ x = x := sub_eq_zero.mp h1
      rw [e1, e1]
    · have e2 : σ x = S - x := by linear_combination h2
      rw [e2, map_sub, hS, e2]; ring
  -- Therefore σ^2 fixes every root of f!
  have hσ2_root : ∀ x : f.rootSet K, (galRootPerm f (σ ^ 2)) x = x := by
    intro x
    apply Subtype.ext
    rw [galRootPerm_coe, sq]
    change σ (σ (x : K)) = (x : K)
    have hx_root : (x : K) ^ 5 - 40 * (x : K) ^ 2 - 96 = 0 := by
      have hmem := x.2
      rw [Polynomial.mem_rootSet] at hmem
      have he' : (x : K) ^ 5 - 10 * 4 * (x : K) ^ 2 - 24 * 4 = 0 := by
        simpa [f, quintic, aeval_def, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] using hmem.2
      linear_combination he'
    have hsplit : ((x : K) - R) * ((x : K) ^ 2 - S1 * (x : K) + P1) *
        ((x : K) ^ 2 - S2 * (x : K) + P2) = 0 := by
      dsimp only [S1, P1, S2, P2]
      linear_combination hx_root +
        ((-1 - R / 3) +
         (x : K) * (1 / 3 + R / 6 + R ^ 3 / 144 - R ^ 4 / 144) +
         (x : K) ^ 2 * (-1 / 6 - R / 12 + R ^ 2 / 72 + R ^ 4 / 576) +
         (x : K) ^ 3 * (1 / 12 - R / 48 + R ^ 2 / 144 - R ^ 3 / 576)) * hR_root
    rcases mul_eq_zero.mp hsplit with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have e1 : (x : K) = R := sub_eq_zero.mp h1
        rw [e1, hσR, hσR]
      · exact hquad_sq S1 P1 (x : K) hσS1 hσP1 h2
    · exact hquad_sq S2 P2 (x : K) hσS2 hσP2 h3
  have hσ2 : σ ^ 2 = 1 := by
    apply galRootPerm_injective f
    apply Equiv.ext; intro x
    rw [map_one, Equiv.Perm.one_apply]
    exact hσ2_root x
  have hσ1 : σ = 1 := by
    calc σ = σ ^ 3 * (σ ^ 2)⁻¹ := by group
      _ = 1 := by rw [hσ3, hσ2]; simp
  exact hσne1 hσ1

lemma gal_A5_imp_lucas {n : ℕ} (hn : 0 < n)
    (hiso : Nonempty ((quintic n).Gal ≃* alternatingGroup (Fin 5))) :
    ∃ k : ℕ, k ≠ 1 ∧ n = Nat.fib (2 * k) + Nat.fib (2 * k + 2) := by
  rcases hiso with ⟨iso⟩
  let f := quintic n
  let K := f.SplittingField
  have hsep : f.Separable := quintic_separable hn
  haveI : IsGalois ℚ K :=
    @IsGalois.of_separable_splitting_field ℚ _ K _ _ f (Polynomial.IsSplittingField.splittingField f) hsep
  haveI : Fact (f.map (algebraMap ℚ K)).Splits := ⟨Polynomial.SplittingField.splits f⟩
  obtain ⟨e, hfac⟩ := rootSet_equiv_fin5 hn
  let w : Fin 5 → K := fun i => (e i : K)
  let φ : f.Gal →* Equiv.Perm (Fin 5) :=
    (permCongrMulEquiv e.symm).toMonoidHom.comp (galRootPerm f)
  have hφ_inj : Function.Injective φ :=
    (permCongrMulEquiv e.symm).injective.comp (galRootPerm_injective f)
  have hcard_gal : Nat.card f.Gal = 60 := by
    rw [Nat.card_congr iso.toEquiv, nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have hcard_range : Nat.card φ.range = 60 := by
    rw [← hcard_gal]
    exact (Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv).symm
  have hidx2 : φ.range.index = 2 := by
    have hb := φ.range.index_mul_card
    have h120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_perm]; norm_num [Nat.factorial]
    rw [h120, hcard_range] at hb; omega
  have hrange_eq : φ.range = alternatingGroup (Fin 5) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx2
  have hΔ_fixed : ∀ σ : f.Gal, σ (vanderProd w) = vanderProd w := by
    intro σ
    have hcomp : ∀ i : Fin 5, σ (w i) = w (φ σ i) := fun i => by
      dsimp [φ, w, permCongrMulEquiv]
      simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply]
      exact (galRootPerm_coe f σ (e i)).symm
    have hmap : σ (vanderProd w) = vanderProd (w ∘ φ σ) := by
      dsimp only [vanderProd, Function.comp]
      simp only [map_mul, map_sub, hcomp]
    have hmem : φ σ ∈ alternatingGroup (Fin 5) := by rw [← hrange_eq]; exact ⟨σ, rfl⟩
    have hsign : Equiv.Perm.sign (φ σ) = 1 := Equiv.Perm.mem_alternatingGroup.mp hmem
    rw [hmap, vanderProd_comp_perm, hsign]; simp
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) (x := vanderProd w)).mpr hΔ_fixed
  have hfK : X ^ 5 - C (10 * (n : K)) * X ^ 2 - C (24 * (n : K)) =
      (X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) * (X - C (w 3)) * (X - C (w 4)) := by
    have hm : f.map (algebraMap ℚ K) = X ^ 5 - C (10 * (n : K)) * X ^ 2 - C (24 * (n : K)) := by
      dsimp only [f, quintic]
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
      simp only [map_mul, map_ofNat, map_natCast]
    rw [← hm]; exact hfac
  have hdisc := disc_sq_field (n : K) (by exact_mod_cast hn.ne') (w 0) (w 1) (w 2) (w 3) (w 4) hfK
  have hq_sq : q ^ 2 = 259200000 * (n : ℚ) ^ 4 * ((n : ℚ) ^ 2 + 4) := by
    apply (algebraMap ℚ K).injective
    have h1 : algebraMap ℚ K (q ^ 2) = vanderProd w ^ 2 := by rw [map_pow, hq]
    rw [h1]
    have h2 : vanderProd w ^ 2 = 259200000 * (n : K) ^ 4 * ((n : K) ^ 2 + 4) := hdisc
    rw [h2]; simp
  have h5sq_rat : IsSquare ((5 * (n ^ 2 + 4) : ℕ) : ℚ) := by
    refine ⟨q / (7200 * (n : ℚ) ^ 2), ?_⟩
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp [hn0]
    linear_combination -hq_sq
  have h5sq_nat : IsSquare (5 * (n ^ 2 + 4)) := Rat.isSquare_natCast_iff.mp h5sq_rat
  rcases h5sq_nat with ⟨s, hs⟩
  have h5s : 5 ∣ s := by
    have : 5 ∣ s ^ 2 := ⟨n ^ 2 + 4, by nlinarith⟩
    exact (Nat.Prime.dvd_of_dvd_pow (by decide) this)
  rcases h5s with ⟨m, rfl⟩
  have hpell : n ^ 2 + 4 = 5 * m ^ 2 := by nlinarith
  obtain ⟨k, hk, _⟩ := (pell_pair_iff hn).mp hpell
  refine ⟨k, ?_, hk⟩
  intro hk1
  subst hk1
  have hn4 : n = 4 := by rw [hk]; decide
  subst hn4
  exact not_A5_four ⟨iso⟩

lemma lucas_imp_gal_A5 {k : ℕ} (hk : k ≠ 1) :
    Nonempty ((quintic (Nat.fib (2 * k) + Nat.fib (2 * k + 2))).Gal ≃* alternatingGroup (Fin 5)) := by
  let n := Nat.fib (2 * k) + Nat.fib (2 * k + 2)
  let m := Nat.fib (2 * k + 1)
  have hn_pos : 0 < n := by
    have h1 : 1 ≤ Nat.fib (2 * k + 2) := by
      have hm := Nat.fib_mono (show 2 ≤ 2 * k + 2 by omega)
      have h2 : Nat.fib 2 = 1 := by decide
      omega
    omega
  have hn_ne4 : n ≠ 4 := fun h => hk ((lucas_odd_eq_four_iff k).mp h)
  have hpell : n ^ 2 + 4 = 5 * m ^ 2 := (pell_pair_iff hn_pos).mpr ⟨k, rfl, rfl⟩
  have hirr : Irreducible (quintic n) := quintic_irreducible_lucas k
  let f := quintic n
  let K := f.SplittingField
  have hsep : f.Separable := quintic_separable hn_pos
  haveI : IsGalois ℚ K :=
    @IsGalois.of_separable_splitting_field ℚ _ K _ _ f (Polynomial.IsSplittingField.splittingField f) hsep
  haveI : Fact (f.map (algebraMap ℚ K)).Splits := ⟨Polynomial.SplittingField.splits f⟩
  obtain ⟨e, hfac⟩ := rootSet_equiv_fin5 hn_pos
  let w : Fin 5 → K := fun i => (e i : K)
  let φ : f.Gal →* Equiv.Perm (Fin 5) :=
    (permCongrMulEquiv e.symm).toMonoidHom.comp (galRootPerm f)
  have hφ_inj : Function.Injective φ :=
    (permCongrMulEquiv e.symm).injective.comp (galRootPerm_injective f)
  have hfK : X ^ 5 - C (10 * (n : K)) * X ^ 2 - C (24 * (n : K)) =
      (X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) * (X - C (w 3)) * (X - C (w 4)) := by
    have hm : f.map (algebraMap ℚ K) = X ^ 5 - C (10 * (n : K)) * X ^ 2 - C (24 * (n : K)) := by
      dsimp only [f, quintic]
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
      simp only [map_mul, map_ofNat, map_natCast]
    rw [← hm]; exact hfac
  have hdisc := disc_sq_field (n : K) (by exact_mod_cast hn_pos.ne') (w 0) (w 1) (w 2) (w 3) (w 4) hfK
  have hΔ_sq : vanderProd w ^ 2 = (36000 * (n : K) ^ 2 * (m : K)) ^ 2 := by
    have hpK : (n : K) ^ 2 + 4 = 5 * (m : K) ^ 2 := by
      have h1 : (n : ℚ) ^ 2 + 4 = 5 * (m : ℚ) ^ 2 := by exact_mod_cast hpell
      have h2 := congrArg (algebraMap ℚ K) h1
      simpa only [map_add, map_mul, map_pow, map_ofNat, map_natCast] using h2
    have hdisc' : vanderProd w ^ 2 = 259200000 * (n : K) ^ 4 * ((n : K) ^ 2 + 4) := hdisc
    rw [hdisc', hpK]; ring
  have hΔ_pm : vanderProd w = algebraMap ℚ K (36000 * (n : ℚ) ^ 2 * (m : ℚ)) ∨
      vanderProd w = algebraMap ℚ K (-(36000 * (n : ℚ) ^ 2 * (m : ℚ))) := by
    have h0 : (vanderProd w - 36000 * (n : K) ^ 2 * (m : K)) *
        (vanderProd w + 36000 * (n : K) ^ 2 * (m : K)) = 0 := by linear_combination hΔ_sq
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; simp only [map_mul, map_pow, map_ofNat, map_natCast]; linear_combination h1
    · right; simp only [map_neg, map_mul, map_pow, map_ofNat, map_natCast]; linear_combination h2
  have hΔ_ne0 : vanderProd w ≠ 0 := by
    intro h0
    have hdisc' : vanderProd w ^ 2 = 259200000 * (n : K) ^ 4 * ((n : K) ^ 2 + 4) := hdisc
    rw [h0, zero_pow (by decide)] at hdisc'
    have hpos : (0 : ℚ) < 259200000 * (n : ℚ) ^ 4 * ((n : ℚ) ^ 2 + 4) := by
      have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
      positivity
    have hne : (259200000 * (n : K) ^ 4 * ((n : K) ^ 2 + 4)) ≠ 0 := by
      have : algebraMap ℚ K (259200000 * (n : ℚ) ^ 4 * ((n : ℚ) ^ 2 + 4)) ≠ 0 :=
        (map_ne_zero (algebraMap ℚ K)).mpr hpos.ne'
      simpa using this
    exact hne hdisc'.symm
  -- Every σ ∈ f.Gal induces an even permutation!
  have hφ_even : ∀ σ : f.Gal, φ σ ∈ alternatingGroup (Fin 5) := by
    intro σ
    rw [Equiv.Perm.mem_alternatingGroup]
    have hcomp : ∀ i : Fin 5, σ (w i) = w (φ σ i) := fun i => by
      dsimp [φ, w, permCongrMulEquiv]
      simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply]
      exact (galRootPerm_coe f σ (e i)).symm
    have hmap : σ (vanderProd w) = vanderProd (w ∘ φ σ) := by
      dsimp only [vanderProd, Function.comp]
      simp only [map_mul, map_sub, hcomp]
    have hfix : σ (vanderProd w) = vanderProd w := by
      rcases hΔ_pm with h | h <;> (rw [h]; exact σ.commutes _)
    rw [hmap, vanderProd_comp_perm] at hfix
    have h1 : ((Equiv.Perm.sign (φ σ) : ℤ) : K) * vanderProd w = 1 * vanderProd w := by
      simpa using hfix
    have h2 : ((Equiv.Perm.sign (φ σ) : ℤ) : K) = (1 : ℤ) := by
      simpa using mul_right_cancel₀ hΔ_ne0 h1
    have h3 : (Equiv.Perm.sign (φ σ) : ℤ) = 1 := by exact_mod_cast h2
    exact Units.ext h3
  let ψ : f.Gal →* alternatingGroup (Fin 5) :=
    { toFun := fun σ => ⟨φ σ, hφ_even σ⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hψ_inj : Function.Injective ψ := fun a b h => hφ_inj (congrArg Subtype.val h)
  have h5_gal : 5 ∣ Nat.card f.Gal := by
    have hdeg5 : f.natDegree = 5 := quintic_natDegree n
    have hprime : Nat.Prime f.natDegree := by rw [hdeg5]; decide
    have h5d := Polynomial.Gal.prime_degree_dvd_card hirr hprime
    rwa [hdeg5] at h5d
  have hcard_range : Nat.card ψ.range = Nat.card f.Gal :=
    (Nat.card_congr (MonoidHom.ofInjective hψ_inj).toEquiv).symm
  have h5_range : 5 ∣ Nat.card ψ.range := hcard_range ▸ h5_gal
  by_cases h3 : 3 ∣ Nat.card ψ.range
  · have h15 : 15 ∣ Nat.card ψ.range := by
      have : Nat.Coprime 3 5 := by decide
      exact this.mul_dvd_of_dvd_of_dvd h3 h5_range
    have htop : ψ.range = ⊤ := eq_top_of_fifteen_dvd ψ.range h15
    exact ⟨MulEquiv.ofBijective ψ ⟨hψ_inj, MonoidHom.range_eq_top.mp htop⟩⟩
  · -- Contradiction via pentagon sum + sextic resolvent + Diophantine obstruction!
    exfalso
    obtain ⟨u, hu⟩ := subgroup_A5_no_three_fixes_pentagon h5_range h3
    let w' : Fin 5 → K := fun i => w (u i)
    have hw'_inj : Function.Injective w' := fun i j hij =>
      u.injective (e.injective (Subtype.ext hij))
    have hw'_root : ∀ i : Fin 5, w' i ^ 5 - 10 * (n : K) * w' i ^ 2 - 24 * (n : K) = 0 := by
      intro i
      have he := congrArg (eval (w (u i))) hfK
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at he
      change w (u i) ^ 5 - 10 * (n : K) * w (u i) ^ 2 - 24 * (n : K) = 0
      rw [he]
      have hj : u i = 0 ∨ u i = 1 ∨ u i = 2 ∨ u i = 3 ∨ u i = 4 := by
        generalize u i = j; fin_cases j <;> decide
      rcases hj with h | h | h | h | h <;> rw [h] <;> ring
    have hdd := divided_diffs (w' 0) (w' 1) (w' 2) (w' 3) (w' 4) (n : K)
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (fun h => absurd (hw'_inj h) (by decide))
      (hw'_root 0) (hw'_root 1) (hw'_root 2) (hw'_root 3) (hw'_root 4)
    have hsex := pentagon_sextic (w' 0) (w' 1) (w' 2) (w' 3) (w' 4) (n : K)
      hdd.1 hdd.2.1 hdd.2.2.1 hdd.2.2.2.1 hdd.2.2.2.2
    let t : K := w' 0 * w' 1 + w' 1 * w' 2 + w' 2 * w' 3 + w' 3 * w' 4 + w' 4 * w' 0
    -- t is fixed by every σ ∈ f.Gal!
    have ht_fixed : ∀ σ : f.Gal, σ t = t := by
      intro σ
      obtain ⟨c, hc⟩ := hu (ψ σ) ⟨σ, rfl⟩
      let g' : Equiv.Perm (Fin 5) := u⁻¹ * φ σ * u
      have hact : ∀ i : Fin 5, σ (w' i) = w' (g' i) := fun i => by
        dsimp [w', g', φ, w, permCongrMulEquiv]
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.permCongr_apply,
          Equiv.apply_symm_apply]
        exact (galRootPerm_coe f σ (e (u i))).symm
      dsimp only [t]
      simp only [map_add, map_mul, hact]
      exact d5_preserves_pentagon w' c g' hc
    obtain ⟨qt, hqt⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) (x := t)).mpr ht_fixed
    -- Relate vanderProd w' to ±36000 * n^2 * m
    have hΔ'_eq : vanderProd w' = (Equiv.Perm.sign u : ℤ) * vanderProd w :=
      vanderProd_comp_perm w u
    have hΔ'_pm : vanderProd w' = algebraMap ℚ K (36000 * (n : ℚ) ^ 2 * (m : ℚ)) ∨
        vanderProd w' = algebraMap ℚ K (-(36000 * (n : ℚ) ^ 2 * (m : ℚ))) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign u) with hu1 | hu1 <;>
        rcases hΔ_pm with h | h <;> rw [hΔ'_eq, hu1, h]
      · left; simp
      · right; simp
      · right; simp [map_neg]; ring
      · left; simp [map_neg]; ring
    -- Choose sign q' = ±qt so q'^6 = 6000 n^2 q'^2 + 10000 n^4 + 36000 n^2 m q'
    have hq_ex : ∃ q' : ℚ, q' ^ 6 + (-6000 * (n : ℤ) ^ 2 : ℤ) * q' ^ 2 +
        (-36000 * (n : ℤ) ^ 2 * (m : ℤ) : ℤ) * q' + (-10000 * (n : ℤ) ^ 4 : ℤ) = 0 := by
      rcases hΔ'_pm with hD | hD
      · refine ⟨qt, ?_⟩
        apply (algebraMap ℚ K).injective
        simp only [map_add, map_mul, map_pow, map_intCast, map_zero]
        erw [hqt]
        have hD' : vanderProd w' = 36000 * (n : K) ^ 2 * (m : K) := by simpa using hD
        push_cast
        dsimp only [t, vanderProd] at hsex hD'
        linear_combination hsex + t * hD'
      · refine ⟨-qt, ?_⟩
        apply (algebraMap ℚ K).injective
        simp only [map_add, map_mul, map_pow, map_neg, map_intCast, map_zero]
        erw [hqt]
        have hD' : vanderProd w' = -(36000 * (n : K) ^ 2 * (m : K)) := by simpa using hD
        push_cast
        dsimp only [t, vanderProd] at hsex hD'
        linear_combination hsex + t * hD'
    rcases hq_ex with ⟨q', hq'⟩
    obtain ⟨s, rfl⟩ := rat_root_is_int hq'
    have hs : s ^ 6 = 6000 * (n : ℤ) ^ 2 * s ^ 2 + 10000 * (n : ℤ) ^ 4 +
        36000 * (n : ℤ) ^ 2 * (m : ℤ) * s := by
      have h0 : s ^ 6 + (-6000 * (n : ℤ) ^ 2) * s ^ 2 +
          (-36000 * (n : ℤ) ^ 2 * (m : ℤ)) * s + (-10000 * (n : ℤ) ^ 4) = 0 := by
        exact_mod_cast hq'
      linarith
    exact hn_ne4 (diophantine_obstruction hn_pos hpell hs)

end OMA.A135064

theorem OMA.solution : type_of% @OMA.S_oeis_a135064.main := by
  intro n hn
  constructor
  · exact OMA.A135064.gal_A5_imp_lucas hn
  · rintro ⟨k, hk, rfl⟩
    exact OMA.A135064.lucas_imp_gal_A5 hk
