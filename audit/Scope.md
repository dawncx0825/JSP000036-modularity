# JSP-000036 · Scope and attribution review

The [catalog entry][catalog] asks for a weight-two modular form corresponding to every rational elliptic curve. It does not specify a Lean predicate, an exact level, a new subspace, or a parametrization. The natural test is a normalized cusp form over Γ₀(N) with the correct Euler factors. A match for only a few curves, a few primes, or an unspecified meaning of “corresponding” would fail this test.

## Mathematical interpretation

The [BCDT paper][BCDT], Theorem A and §2.2, Theorem 2.2.2, establishes the mathematical solution for every elliptic curve over ℚ. Its introduction lists equivalent definitions, including equality of L-functions for an eigenform and the more precise weight-two version at the conductor. [Diamond and Im][DI], Remark 13.0.2 and Theorem 13.0.5, distinguish the weak and strong formulations and give the comparison with X₀. This uses theorems predating the full modularity theorem. It is therefore meaningful to interpret an independently proved weak formulation without assuming the theorem one wants to prove.

* **A. All Euler coefficients.** Quantify over `WeierstrassCurve ℚ` with `IsElliptic`. Such equations model elliptic curves with origin over ℚ. For every prime p, the minimal local equation gives a polynomial 1 − aₚ T + bₚ T². At good primes aₚ is p + 1 minus the point count and bₚ = p. At split multiplicative, nonsplit multiplicative and additive primes the respective polynomials are 1 − T, 1 + T and 1. The same reciprocal recurrence works in all cases. For n > 0, the product over primes has finite multiplicative support because valuations vanish outside the prime divisors of n and the zeroth local coefficient is one. The coefficient at zero is set to zero. The coefficient at one is one, ruling out the zero form.
* **B. Mathlib coefficients.** Equality for every n with the integer arithmetic function `E.LFunction`, cast to ℂ, gives the same statement by `JSP036.LFunction_eq_coeff`. This compares formal Dirichlet coefficients. The proposed final statement separately requires summability to the Mathlib L-series on Re(s) > 3/2. At infinity on Γ₀(N) the width is one, so the coefficient is taken in `qExpansion 1`. The level is positive.
* **C. Normalized newform at some level.** For a normalized weight-two newform of trivial character it suffices to match Frobenius traces at almost all good primes. The determinant is then p at unramified primes. This gives the weak condition L_w in [Diamond–Im][DI]. The newform is part of C's statement. The original witness in A or B need not be new **at the displayed level** since a form also occurs at higher levels.
* **D. At the conductor.** In the classical equivalence, L_w implies L_s, a newform at the conductor with all local factors correct. This gives C and implies A and B by expanding Euler products. Conversely, A or B gives a normalized eigenform at almost all primes by the recurrence below, hence L_w. This argument proves equivalence of the existence statements in ordinary mathematics. It does not identify every possible witness's level with the conductor.
* **E. Modular parametrization.** A nonconstant morphism from some X₀(N) over ℚ gives the weak analytic condition X_w by composition with X₁(N) → X₀(N). In the reverse direction Theorem 13.0.5 gives X_s, a surjection at the conductor. These geometric and newform implications are literature comparisons. They are not used as Lean premises.

For A, at any p of good reduction with p ∤ N the recurrence reads

    c(pn) + [p ∣ n] p c(n/p) = c(p)c(n).

The coefficient product gives this identity by separating the p-part of n. All but finitely many primes have good reduction. This suffices to reach L_w by q-expansion uniqueness and the prime Hecke formula. For the stronger target here the upstream level information identifies bₚ with p when p ∤ N and zero otherwise. Thus the same formula, with the second term suppressed for p ∣ N, works at **every** prime. The operator is explicitly

    f ↦ (1/p) ∑_{b=0}^{p−1} f((z+b)/p) + [p ∤ N] p f(pz).

`JSP036.primeOperator_eigen` proves the analytic identity from the coefficient identity. Summing the p translates annihilates precisely the Fourier frequencies not divisible by p, by the geometric sum over the roots of unity. Reindexing the remaining sum gives the first term c(pn). Dilation contributes at multiples of p only. These are actual equalities of functions on the upper half-plane. The additional information that aₚ ≠ 0 iff vₚ(N) = 1 at p ∣ N leaves the precise wild conductor exponents undetermined. None of this invokes a formal proof of membership in a new subspace.

## Prior Lean work and what can be credited

[OpenAI's declared project authorship][auth] covers the pinned release. Its [LT.Coda][coda] supplies the general modularity theorem in its Euler-data formulation. [XL.Modularity][mod] and [StrongAt][strong] already provide the all-prime polynomial equality, a weight-two cusp form, its convergent Fourier series, a Fricke sign and partial control of the level. [Classic.Notes][notes] supplies the prime recurrence and normalization for the abstract atlas. Even the identification of atlas coefficients with Mathlib coefficients occurs as a **private** theorem [atlas_coeff in BSD/WeakBSD.lean][weakbsd]. Private visibility affects imports, not intellectual priority. The [family description][family] concerns BSD and is not an independent certification of our target.

The downstream work supplies the stand-alone curve coefficient interface, its proofs comparing the local and global conventions independently of modularity, and the explicit passage to the analytic prime operator identities in a single statement. OpenAI also has general [Hecke operator calculations][series]. No claim of first discovery of those formulas, of the L-function correspondence, or of a first Lean proof of modularity is justified by these changes alone.

* [Formal Conjectures][fc] proposes a coefficient eigenform formulation, but the inspected theorem ends in `sorry`. Its definition uses `qExpansion N` on Γ₀(N). In width N coordinates the ordinary Fourier modes occur at multiples of N, so for N > 1 normalization at index 1 is problematic. It also reduces the supplied rational equation directly rather than taking a local minimal model. This is not the prize's mandated statement.
* [PaperLib][paperlib] supplies a stronger conductor-level statement, but its proof cites the [totally real Hilbert modularity megatheorem][mega]. Treating it as a proof with only standard axioms would require eliminating that dependency.
* [TauCeti][tau] attaches an already given newform to an elliptic curve and proves comparison and uniqueness results. No existence theorem follows just from these implications.

[catalog]: https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0001-0100.md#JSP-000036
[BCDT]: https://math.stanford.edu/~conrad/papers/tswfinal.pdf
[DI]: https://wstein.org/edu/Fall2003/252/references/diamond-im/Diamond-Im-Modular_forms_and_modular_curves.pdf#page=45
[fc]: https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/Wikipedia/ModularityConjecture.lean#L44-L94
[paperlib]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/ModularityLifting/EllipticModularityCorollaries.lean#L544-L563
[mega]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/ModularityLifting/HilbertEllipticModularity.lean#L205
[tau]: https://github.com/TauCetiProject/TauCeti/blob/9c8134debbbd9deaa4c9e0b0bf056a122a438d8a/TauCeti/AlgebraicGeometry/EllipticCurve/Modularity/Newform.lean#L69-L142
[auth]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/formalization.yaml
[coda]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/LT/Coda.lean#L9-L11
[mod]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/XL/Modularity.lean#L10-L19
[strong]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/XL/Classic/Stages.lean#L30-L37
[notes]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/XL/Classic/Notes.lean#L65-L117
[weakbsd]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean#L30-L48
[series]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MixedTate/Modular/Series.lean
[family]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md
