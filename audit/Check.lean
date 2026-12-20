import JSP036

open CongruenceSubgroup UpperHalfPlane

/-- The model y² = x³ - x is in the domain of the result. -/
example : (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Read the conclusion without using a downstream predicate for the
Hecke operator or the comparison of L-functions. -/
example (E : WeierstrassCurve ℚ) (h : E.IsElliptic) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2,
      (qExpansion 1 f).coeff 1 = 1 ∧
      (∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
      (∀ (p : Nat.Primes) (z : ℍ),
        (∑ b ∈ Finset.range p.val, f (JSP036.shift p b z)) / (p.val : ℂ) +
          (if p.val ∣ N then 0 else (p.val : ℂ) * f (JSP036.dilate p z)) =
          (qExpansion 1 f).coeff p.val * f z) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        HasSum (LSeries.term (fun n => (qExpansion 1 f).coeff n) s) (E.LSeries s) := by
  obtain ⟨N, hN, f, hn, ha, he, hs⟩ := JSP036.modularity E h
  exact ⟨N, hN, f, hn, ha, fun p z => congrFun (he p) z, hs⟩
