import Comparison
import Analytic

namespace JSP036
open CongruenceSubgroup UpperHalfPlane

/-- The all-coefficients correspondence together with normalization and the
prime Hecke relations at this very level. For p dividing N the second term
vanishes, giving the U_p relation. The level need not be the conductor
according to this statement. -/
def HeckeTarget : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2,
      let a := fun n : ℕ => (qExpansion 1 f).coeff n
      (∀ n, a n = (coeff E n : ℂ)) ∧ a 1 = 1 ∧
      ∀ q : Nat.Primes,
        a q.val = ((-(localPoly E q).coeff 1 : ℤ) : ℂ) ∧
        (localPoly E q).coeff 2 = (if q.val ∣ N then 0 else (q.val : ℤ)) ∧
        (q.val ∣ N → (a q.val ≠ 0 ↔ N.factorization q.val = 1)) ∧
        ∀ n : ℕ, a (q.val * n) + (if q.val ∣ n ∧ ¬ q.val ∣ N
          then (q.val : ℂ) * a (n / q.val) else 0) = a q.val * a n

end JSP036

namespace JSP036
open CongruenceSubgroup UpperHalfPlane

/-- Full correspondence in Mathlib coefficients, normalized at one.
The eigenvalue of every T_p (or U_p at a prime of the level) is read
directly from the curve's local polynomial. -/
def AnalyticTarget : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2,
      (∀ n, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
      (qExpansion 1 f).coeff 1 = 1 ∧
      ∀ p : Nat.Primes,
        (qExpansion 1 f).coeff p.val = ((-(localPoly E p).coeff 1 : ℤ) : ℂ) ∧
        (localPoly E p).coeff 2 = (if p.val ∣ N then 0 else (p.val : ℤ)) ∧
        (p.val ∣ N → ((qExpansion 1 f).coeff p.val ≠ 0 ↔ N.factorization p.val = 1)) ∧
        primeOperator N p f = ((-(localPoly E p).coeff 1 : ℤ) : ℂ) • (f : ℍ → ℂ)

theorem analytic_of_hecke (h : HeckeTarget) : AnalyticTarget := by
  intro E hE
  obtain ⟨N, hN, f, hall, h₁, hq⟩ := h E hE
  let : NeZero N := ⟨hN.ne'⟩
  let : E.IsElliptic := hE
  refine ⟨N, hN, f, ?_, h₁, ?_⟩
  · intro n
    rw [LFunction_eq_coeff]
    exact hall n
  intro p
  obtain ⟨ha, hd, hb, hr⟩ := hq p
  refine ⟨ha, hd, hb, ?_⟩
  rw [← ha]
  exact primeOperator_eigen p f _ hr

#print axioms JSP036.analytic_of_hecke
end JSP036
