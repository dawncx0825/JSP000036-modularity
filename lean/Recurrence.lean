import Bridge

/-! The prime-power recursion for all reduction types, including bad factors. -/
namespace JSP036
open Polynomial
noncomputable section

/-- The integer recursion gives the actual coefficients of the reciprocal polynomial. -/
theorem coeff_inv_quadratic (a b : ℤ) (k : ℕ) :
    (PowerSeries.invOfUnit (↑(1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff k =
      pp a b k := by
  let P := (↑(1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
  let G := P.invOfUnit 1
  have hP : P.constantCoeff = ↑(1 : ℤˣ) := by simp [P]
  have h : G * P = 1 := PowerSeries.invOfUnit_mul P 1 hP
  have heq : G - G * PowerSeries.C a * PowerSeries.X +
      G * PowerSeries.C b * PowerSeries.X ^ 2 = 1 := by
    simpa only [P, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow,
      mul_add, mul_sub, mul_one, ← mul_assoc] using h
  have h0 : G.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  change G.coeff k = _
  induction k using Nat.twoStepInduction with
  | zero => rw [pp, h0]
  | one =>
    have H := congrArg (PowerSeries.coeff 1) heq
    rw [map_add, map_sub, PowerSeries.coeff_succ_mul_X 0, PowerSeries.coeff_mul_C, h0,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one] at H
    simp at H
    rw [pp]
    exact sub_eq_zero.mp H
  | more k h₀ h₁ =>
    have H := congrArg (PowerSeries.coeff (k + 2)) heq
    rw [map_add, map_sub, PowerSeries.coeff_succ_mul_X (k + 1), PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero _), h₀, h₁, mul_comm _ a, mul_comm _ b] at H
    rw [pp]
    omega

section Local
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

theorem localPolynomial_shape :
    ∃ a b : ℤ, W.localPolynomial R = 1 - C a * X + C b * X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  split
  · exact ⟨_, _, rfl⟩
  split
  · exact ⟨1, 0, by simp⟩
  split
  · exact ⟨-1, 0, by simp⟩
  · exact ⟨0, 0, by simp⟩

theorem localPowerSeries_coeff (k : ℕ) :
    (W.localPowerSeries R).coeff k =
      pp (-(W.localPolynomial R).coeff 1) ((W.localPolynomial R).coeff 2) k := by
  obtain ⟨a, b, heq⟩ := localPolynomial_shape R W
  rw [WeierstrassCurve.localPowerSeries, heq, (recover a b).1, (recover a b).2]
  exact coeff_inv_quadratic a b k

end Local
#print axioms JSP036.coeff_inv_quadratic
#print axioms JSP036.localPowerSeries_coeff
end
end JSP036
