# Rational elliptic curves and weight-two eigenforms

[JSP-000036](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0001-0100.md#JSP-000036) · Lean 4.34.1 · Xiru An (@dawncx0825), with OpenAI Codex assistance

[Main theorem](lean/JSP036.lean) · [Operator](lean/Analytic.lean) · [Mathematical scope and prior work](audit/Scope.md) · [Axiom checks](verification/check.log)

For every elliptic Weierstrass equation E over ℚ, **JSP036.modularity** gives a positive level N and a single cusp form f of weight two on Γ₀(N). Its width-one Fourier coefficients satisfy a₁ = 1 and aₙ = E.LFunction(n) for every n, including all bad local factors. At every prime p the form satisfies

    (1/p) ∑_{b=0}^{p−1} f((z+b)/p) + [p ∤ N] p f(pz) = aₚ f(z).

For Re(s) > 3/2, the Dirichlet series of these coefficients has sum E.LSeries(s). The Lean conclusion uses HasSum, so formal equality of two possibly divergent sums would not suffice.

This is the L-function and eigenform formulation in the [introduction to Breuil, Conrad, Diamond and Taylor](https://math.stanford.edu/~conrad/papers/tswfinal.pdf#page=3), condition (1), with weight two and trivial character. The classical solution is their Theorem A, building on Wiles and Taylor–Wiles. Exact conductor, newness at the displayed level and a modular parametrization are outside the Lean conclusion.

## Attribution

[OpenAI](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/formalization.yaml) already supplies **the general modularity proof**. Its [LT.modularity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/LT/Coda.lean#L9-L11) produces strong Euler data. OpenAI also proves a related private [atlas_coeff](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean#L30-L48) in the BSD project. That file is outside our import closure. We claim no priority for general modularity or that comparison.

The contribution here is the explicit downstream formalization. Codex was used extensively to develop and check the Lean proofs. The first eight modules use only Mathlib and each other.

* [Bridge](lean/Bridge.lean) reads the coefficients from the curve over ℚₚ. [Local](lean/Local.lean) proves invariance under compatible isomorphisms of discrete valuation rings and their fraction fields. It compares independently chosen minimal models, including residue characteristics 2 and 3.
* [Euler](lean/Euler.lean) computes formal Euler product coefficients, with finite support proved via prime divisors. [Recurrence](lean/Recurrence.lean) proves the reciprocal-series recursion including multiplicative and additive factors. [LBridge](lean/LBridge.lean) and [Comparison](lean/Comparison.lean) identify the resulting sequence with Mathlib's arithmetic function for E independently of modularity.
* [Analytic](lean/Analytic.lean) derives the prime operator equation from a coefficient identity by summing over roots of unity. [Statement](lean/Statement.lean) packages the result with the level information.
* [Transfer](lean/Transfer.lean) uses the actual OpenAI definitions and coefficient estimates. [JSP036](lean/JSP036.lean) applies LT.modularity and checks the resulting declarations. No auxiliary conjecture appears among the arguments to the final theorem.

## Reproduction

From a clean checkout, use Git with partial clone support, Python 3.9+, Bash and elan. Run from the repository root.

```sh
bash scripts/verify.sh
```

This stages the [1,367 pinned source blobs](audit/OAI.blobs), fetches the Mathlib cache, builds the project, recompiles the ten local modules with warnings as errors, checks the axiom lists and runs leanchecker from imports. For an existing checkout of the pinned OpenAI commit, pass the **absolute path** of its lean directory to the script. No third-party proof is rewritten. The reduced [Lake manifest](lean/lake-manifest.json) pins Mathlib and its dependencies to the revisions in [the upstream lockfile](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/lake-manifest.json). No other external library is imported by this slice.

For direct Lean compilation with bounded parallelism, use the following alternative in a fresh checkout. The output directory must be new.

```sh
python3 scripts/stage.py
cd lean
lake exe cache get
lake env python3 ../scripts/build_slice.py .lake/direct 4
```

See [verification notes](verification/README.md) for the actual run, trust boundary and checks. The source manifest uses Git blob IDs, which include the Git header and differ from raw file digests.
