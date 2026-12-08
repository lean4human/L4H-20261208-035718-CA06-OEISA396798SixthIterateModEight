import Mathlib.RingTheory.PowerSeries.Substitution

/-- Compositional iteration of an ordinary formal power series with zero degree-zero coefficient. -/
noncomputable def A396798Sixth.iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => PowerSeries.X
  | k + 1 => (A396798Sixth.iterate A k).subst A

/-- Hanna's sixth conjecture in OEIS A396798. -/
def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 0 →
    A = PowerSeries.X + A396798Sixth.iterate A 4 * A396798Sixth.iterate A 5 →
    ∀ n : ℕ, 3 < n → (8 : ℤ) ∣ PowerSeries.coeff n (A396798Sixth.iterate A 6)
