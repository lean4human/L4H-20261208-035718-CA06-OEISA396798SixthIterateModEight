-- trureturing-ref: 2c59c13aa5f9f7bccf16b802de9a1d3fc22cc71f
import Target
import D5.S1.Recurrence.Residue.IterateProductFourFiveThirdModEight

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight (generatingSeries)
open private coeff_eq_of_dvd iterate_constant product_contract map_iterates from
  D5.S1.Recurrence.Invariants.ThreeFourIterateProductModSix

open D5.S1.Recurrence.Residue.IterateProductFourFiveThirdModEight (result)
open private iterate_add from D5.S1.Recurrence.Parity.DiagonalIterateEven

private theorem a396798_iterates_eq (A : PowerSeries ℤ) (k : ℕ) :
    A396798Sixth.iterate A k = iterate A k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [A396798Sixth.iterate, iterate, ih]

/- The stabilization argument is adapted from IterateProductFourFiveEighthModEight.lean
   in the pinned TrureTuring revision, under the Apache License 2.0. -/
private theorem a396798_source_spec :
    constantCoeff generatingSeries = 0 ∧
      generatingSeries = X + iterate generatingSeries 4 * iterate generatingSeries 5 := by
  let step : PowerSeries ℤ → PowerSeries ℤ := fun f => X + iterate f 4 * iterate f 5
  let approx (d : ℕ) : PowerSeries ℤ := step^[d] 0
  have approx_succ (d : ℕ) : approx (d + 1) = step (approx d) :=
    Function.iterate_succ_apply' step d 0
  have approx_zero (d : ℕ) : constantCoeff (approx d) = 0 := by
    induction d with
    | zero => simp [approx]
    | succ d ih =>
      rw [approx_succ]
      simp only [step, map_add, constantCoeff_X, map_mul,
        iterate_constant _ ih, mul_zero, zero_add]
  have stable {d e : ℕ} (h : d ≤ e) :
      (X : PowerSeries ℤ) ^ d ∣ approx d - approx e := by
    induction d generalizing e with
    | zero => simp
    | succ d ih =>
      cases e with
      | zero => omega
      | succ e =>
        rw [approx_succ, approx_succ]
        exact product_contract (approx_zero d) (approx_zero e) (ih (by omega)) 4 5
  have source_approx (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ generatingSeries - approx d := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    simp only [map_sub, sub_eq_zero, generatingSeries, coeff_mk]
    exact coeff_eq_of_dvd (stable (by omega : n + 1 ≤ d)) (Nat.lt_succ_self n)
  have source_zero : constantCoeff generatingSeries = 0 := by
    rw [← coeff_zero_eq_constantCoeff,
      coeff_eq_of_dvd (source_approx 1) (by decide : 0 < 1), coeff_zero_eq_constantCoeff]
    exact approx_zero 1
  refine ⟨source_zero, ?_⟩
  ext n
  have h := coeff_eq_of_dvd (source_approx (n + 2)) (by omega : n < n + 2)
  rw [approx_succ] at h
  exact h.trans (coeff_eq_of_dvd
    (product_contract source_zero (approx_zero (n + 1)) (source_approx (n + 1)) 4 5)
    (by omega : n < n + 1 + 1)).symm

private theorem a396798_eq_generatingSeries (A : PowerSeries ℤ)
    (hzero : constantCoeff A = 0) (heq : A = X + iterate A 4 * iterate A 5) :
    A = generatingSeries := by
  obtain ⟨source_zero, source_eq⟩ := a396798_source_spec
  have agree (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ A - generatingSeries := by
    induction d with
    | zero => simp
    | succ d ih =>
      simpa only [← heq, ← source_eq] using product_contract hzero source_zero ih 4 5
  ext n
  exact coeff_eq_of_dvd (agree (n + 1)) (Nat.lt_succ_self n)

/- The following coefficient argument follows the proof of the pinned third iterate theorem. -/
private theorem a396798_subst_coeff_one {R : Type} [CommRing R] (f g : PowerSeries R)
    (hg : constantCoeff g = 0) : coeff 1 (f.subst g) = coeff 1 f * coeff 1 g := by
  rw [coeff_subst' (.of_constantCoeff_zero hg)]
  simp only [smul_eq_mul]
  rw [finsum_eq_single (a := 1)]
  · simp
  · intro k hk
    rcases k with _ | _ | k
    · simp
    · exact (hk rfl).elim
    · have hp := X_pow_dvd_iff.mp
        (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) (k + 2)) 1 (by omega)
      rw [hp, mul_zero]

-- Clearing denominators compares ordinary ring polynomials of the indeterminate.
private theorem a396798_cleared_square {R : Type} [CommRing R] (h8 : (8 : R) = 0) (x : R) :
    let D := 1 - x ^ 4
    let N := x + 3 * x ^ 2 + x ^ 3 + 7 * x ^ 4 + 4 * x ^ 5
    let P := x + 6 * x ^ 2 + 4 * x ^ 3
    N * D ^ 4 + 3 * N ^ 2 * D ^ 3 + N ^ 3 * D ^ 2 + 7 * N ^ 4 * D + 4 * N ^ 5 =
      P * (D ^ 5 - N ^ 4 * D) := by
  dsimp
  linear_combination x ^ 3 * (2 + 7 * x + 23 * x ^ 2 + 89 * x ^ 3 + 245 * x ^ 4 +
    700 * x ^ 5 + 1794 * x ^ 6 + 3939 * x ^ 7 + 8079 * x ^ 8 + 14896 * x ^ 9 +
    24402 * x ^ 10 + 37799 * x ^ 11 + 51019 * x ^ 12 + 65056 * x ^ 13 +
    73690 * x ^ 14 + 74005 * x ^ 15 + 68751 * x ^ 16 + 53005 * x ^ 17 +
    33355 * x ^ 18 + 17480 * x ^ 19 + 4000 * x ^ 20 - 3488 * x ^ 21 -
    3344 * x ^ 22 - 1088 * x ^ 23 - 128 * x ^ 24) * h8

private theorem a396798_square_of_third (J : PowerSeries (ZMod 8))
    (hzero : constantCoeff J = 0)
    (hJ : J * (1 - X ^ 4) = X + 3 * X ^ 2 + X ^ 3 + 7 * X ^ 4 + 4 * X ^ 5) :
    J.subst J = X + 6 * X ^ 2 + 4 * X ^ 3 := by
  let x : PowerSeries (ZMod 8) := X
  let D := 1 - x ^ 4
  let N := x + 3 * x ^ 2 + x ^ 3 + 7 * x ^ 4 + 4 * x ^ 5
  let P := x + 6 * x ^ 2 + 4 * x ^ 3
  have hJD : J * D = N := hJ
  have h8 : (8 : PowerSeries (ZMod 8)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 8)) (show (8 : ZMod 8) = 0 by decide)
  have hD : IsUnit D := isUnit_iff_constantCoeff.mpr (by simp [D, x])
  have hE : IsUnit (1 - J ^ 4) := isUnit_iff_constantCoeff.mpr (by simp [hzero])
  let hs : HasSubst J := .of_constantCoeff_zero hzero
  let S := substAlgHom (R := ZMod 8) (S := ZMod 8) hs
  have hSX : S X = J := substAlgHom_X hs
  have hsub : J.subst J * (1 - J ^ 4) = J + 3 * J ^ 2 + J ^ 3 + 7 * J ^ 4 + 4 * J ^ 5 := by
    simpa only [map_mul, map_sub, map_one, map_pow, map_add, map_ofNat,
      hSX, S, coe_substAlgHom] using congrArg S hJ
  change J.subst J = P
  apply hE.mul_right_cancel
  rw [hsub]
  apply (hD.pow 5).mul_right_cancel
  calc
    _ = (J * D) * D ^ 4 + 3 * (J * D) ^ 2 * D ^ 3 + (J * D) ^ 3 * D ^ 2 +
          7 * (J * D) ^ 4 * D + 4 * (J * D) ^ 5 := by ring
    _ = P * (D ^ 5 - N ^ 4 * D) := by
      rw [hJD]
      exact a396798_cleared_square h8 x
    _ = P * (1 - J ^ 4) * D ^ 5 := by rw [← hJD]; ring

private theorem a396798_sixth_mod_eight :
    (iterate generatingSeries 6).map (Int.castRingHom (ZMod 8)) =
      X + 6 * X ^ 2 + 4 * X ^ 3 := by
  obtain ⟨source_zero, source_eq⟩ := a396798_source_spec
  have source_one : coeff 1 generatingSeries = 1 := by
    simpa only [map_add, coeff_one_X, coeff_one_mul, iterate_constant _ source_zero,
      mul_zero, zero_mul, add_zero] using congrArg (coeff 1) source_eq
  have iterate_one (k : ℕ) : coeff 1 (iterate generatingSeries k) = 1 := by
    induction k with
    | zero => simp [iterate]
    | succ k ih => rw [iterate, a396798_subst_coeff_one _ _ source_zero, ih, source_one, mul_one]
  let hom := Int.castRingHom (ZMod 8)
  let J := (iterate generatingSeries 3).map hom
  have hzero : constantCoeff J = 0 := by
    dsimp only [J]
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      iterate_constant _ source_zero, map_zero]
  have hone : coeff 1 J = 1 := by simp only [J, coeff_map, iterate_one, map_one]
  have period (n : ℕ) (hn : 1 < n) :
      coeff n J = if (n - 2) % 4 = 0 then 3 else if (n - 2) % 4 = 1 then 1
        else if (n - 2) % 4 = 2 then 7 else 5 := by
    simp only [J, hom, coeff_map, Int.coe_castRingHom]
    have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (coeff n (iterate generatingSeries 3))
      (if (n - 2) % 4 = 0 then (3 : ℤ) else if (n - 2) % 4 = 1 then 1
        else if (n - 2) % 4 = 2 then 7 else 5) 8).mpr
        (dvd_sub_comm.mp (result n hn))
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_one] using hc
  have hJ : J * (1 - X ^ 4) = X + 3 * X ^ 2 + X ^ 3 + 7 * X ^ 4 + 4 * X ^ 5 := by
    ext n
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
    simp only [map_add, ← map_ofNat (C (R := ZMod 8)), coeff_C_mul, coeff_X_pow, coeff_X]
    by_cases hn : n < 6
    · have h0 : coeff 0 J = 0 := by rw [coeff_zero_eq_constantCoeff, hzero]
      interval_cases n <;> norm_num [h0, hone, period]
    · have hp : coeff n J = coeff (n - 4) J := by
        rw [period n (by omega), period (n - 4) (by omega)]
        rw [show (n - 4 - 2) % 4 = (n - 2) % 4 by omega]
      rw [hp, ite_eq_left (by omega : 4 ≤ n), sub_self]
      simp only [ite_eq_right (by omega : n ≠ 1), ite_eq_right (by omega : n ≠ 2),
        ite_eq_right (by omega : n ≠ 3), ite_eq_right (by omega : n ≠ 4),
        ite_eq_right (by omega : n ≠ 5), mul_zero, add_zero]
  have hgroup : iterate generatingSeries 6 =
      (iterate generatingSeries 3).subst (iterate generatingSeries 3) :=
    iterate_add source_zero source_one 3 3
  rw [hgroup]
  have hm : ((iterate generatingSeries 3).subst (iterate generatingSeries 3)).map hom =
      J.subst J := map_subst (.of_constantCoeff_zero (iterate_constant _ source_zero 3)) _
  exact hm.trans (a396798_square_of_third J hzero hJ)

theorem wishpool_solution : wishpool_target_prop := by
  intro A hzero heq n hn
  simp only [a396798_iterates_eq] at heq ⊢
  rw [a396798_eq_generatingSeries A hzero heq]
  have h := congrArg (coeff n) a396798_sixth_mod_eight
  simp (disch := omega) only [coeff_map, Int.coe_castRingHom, map_add, ← map_ofNat (C (R := ZMod 8)),
    coeff_C_mul, coeff_X_pow, coeff_X, ite_eq_right, mul_zero, add_zero] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
