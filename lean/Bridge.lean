import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.Nat.PrimeFin

/-! JSP 36. An interface independent of the upstream Atlas type.
The hypothesis of 'of_series' must be supplied by the upstream proof.
The conclusion matches every q-coefficient, without a claim about exact conductor.
-/
namespace JSP036
open CongruenceSubgroup UpperHalfPlane Polynomial
noncomputable section

def localPoly (E : WeierstrassCurve ℚ) (q : Nat.Primes) : ℤ[X] :=
  letI : Fact (Nat.Prime q.val) := ⟨q.property⟩
  (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val)

def pp (a b : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | k+2 => a * pp a b (k+1) - b * pp a b k

def coeff (E : WeierstrassCurve ℚ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ᶠ q : Nat.Primes,
    pp (-(localPoly E q).coeff 1) ((localPoly E q).coeff 2) (n.factorization q)

def Target : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2,
      ∀ n : ℕ, (qExpansion 1 f).coeff n = (coeff E n : ℂ)

theorem of_series
    (h : ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2,
        ∀ z : ℍ, HasSum (fun n : ℕ =>
          (coeff E n : ℂ) * (Function.Periodic.qParam 1 z) ^ n) (f z)) :
    Target := by
  intro E hE
  obtain ⟨N, hN, f, hf⟩ := h E hE
  let : NeZero N := ⟨hN.ne'⟩
  refine ⟨N, hN, f, fun n => ?_⟩
  exact (ModularFormClass.qExpansion_coeff_unique (f := f)
    (c := fun i => (coeff E i : ℂ)) one_pos (by simp) hf n).symm

theorem recover (a b : ℤ) :
    let P : ℤ[X] := 1 - C a * X + C b * X ^ 2;
    -P.coeff 1 = a ∧ P.coeff 2 = b := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  simp

#print axioms JSP036.of_series
#print axioms JSP036.recover
end
end JSP036
