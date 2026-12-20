import Transfer
import OAI.NumberTheory.RankCircuits.LT.Coda

namespace JSP036
open CongruenceSubgroup UpperHalfPlane

theorem from_openai : Target :=
  transfer OAI.NumberTheory.RankCircuits.LT.modularity

theorem all_coefficients : LTarget :=
  target_iff_ltarget.mp from_openai

theorem hecke : HeckeTarget :=
  transfer_hecke OAI.NumberTheory.RankCircuits.LT.modularity

theorem analytic : AnalyticTarget := analytic_of_hecke hecke

/-- Modularity over ℚ in the L-function formulation. The same normalized
weight-two cusp form works for every coefficient, every prime operator
and every argument in the half-plane of absolute convergence. -/
theorem modularity (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2,
      (qExpansion 1 f).coeff 1 = 1 ∧
      (∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
      (∀ p : Nat.Primes,
        primeOperator N p f = (qExpansion 1 f).coeff p.val • (f : ℍ → ℂ)) ∧
      (∀ s : ℂ, 3 / 2 < s.re →
        HasSum (LSeries.term (fun n => (qExpansion 1 f).coeff n) s) (E.LSeries s)) := by
  obtain ⟨N, hN, f, ha, h₁, hp⟩ := analytic E hE
  refine ⟨N, hN, f, h₁, ha, ?_, ?_⟩
  · intro p
    rw [(hp p).1]
    exact (hp p).2.2.2
  · intro s hs
    let : E.IsElliptic := hE
    rw [show (fun n => (qExpansion 1 f).coeff n) = (fun n => (E.LFunction n : ℂ))
      from funext ha]
    exact (summable_of_modularity OAI.NumberTheory.RankCircuits.LT.modularity E hs).hasSum

#check OAI.NumberTheory.RankCircuits.LT.modularity
#print OAI.NumberTheory.RankCircuits.XL.Modularity
#print axioms OAI.NumberTheory.RankCircuits.LT.modularity
#print axioms JSP036.from_openai
#print axioms JSP036.all_coefficients
#print axioms JSP036.hecke
#print axioms JSP036.analytic
#check JSP036.modularity
#print axioms JSP036.modularity
end JSP036
