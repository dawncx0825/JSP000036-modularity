import Euler
import Recurrence

/-! Isolate the only local comparison required for the rational L-function statement. -/

namespace JSP036
open CongruenceSubgroup UpperHalfPlane IsDedekindDomain NumberField
open Rat.HeightOneSpectrum (primesEquiv)
noncomputable section

/-- Every coefficient, including n = 0. Only equality of the local polynomials is needed. -/
theorem LFunction_eq_coeff_of_local (E : WeierstrassCurve ℚ)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      localPoly E (primesEquiv v)) (n : ℕ) :
    E.LFunction n = coeff E n := by
  rw [LFunction_eq_finprod, coeff]
  split
  · rfl
  apply finprod_congr
  intro p
  dsimp only
  rw [localPowerSeries_coeff, h, Equiv.apply_symm_apply]

/-- The statement with mathlib's own full arithmetic function. -/
def LTarget : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2,
      ∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem target_iff_ltarget_of_local
    (h : ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      localPoly E (primesEquiv v)) :
    Target ↔ LTarget := by
  constructor
  · intro ht E hE
    obtain ⟨N, hN, f, hf⟩ := ht E hE
    exact ⟨N, hN, f, fun n => by rw [LFunction_eq_coeff_of_local E (h E hE), hf]⟩
  · intro ht E hE
    obtain ⟨N, hN, f, hf⟩ := ht E hE
    exact ⟨N, hN, f, fun n => by rw [← LFunction_eq_coeff_of_local E (h E hE), hf]⟩

theorem coeff_one (E : WeierstrassCurve ℚ) : coeff E 1 = 1 := by
  simp [coeff, pp]

#print axioms JSP036.LFunction_eq_coeff_of_local
#print axioms JSP036.target_iff_ltarget_of_local
#print axioms JSP036.coeff_one
end
end JSP036
