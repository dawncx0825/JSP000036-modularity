# Verification method

The local run used the official Darwin arm64 Lean 4.34.1 release at Lean commit `5045d0056413266e57c625dcd7c365b10e377c52`. Its tar.zst SHA-256 was `65f22a4f047738ec742667b3247e836a86ebf06eabc12655c3dee00637e37866`, matching the GitHub release digest. A separate installation and a freshly unpacked local Mathlib cache were used. All 8,908 cache archives were tagged with Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The cache and toolchain are trusted inputs.

## Upstream slice

The transitive import graph for `OAI.NumberTheory.RankCircuits.LT.Coda` contains 1,367 OAI files including the entry point. 1,321 came from the Family 386 increment and 46 were supplied by the rest of the tree. All were checked against Git blob identifiers from [this commit](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean). The [source list](../audit/OAI.blobs) and [module results](modules.log) use paths relative to lean/ and Lean module names respectively.

Compilation used a fresh output tree, seven simultaneous direct Lean processes at most, and the upstream `-DautoImplicit=false` option. The command for each module, from the staged source directory with output and dependency directories on LEAN_PATH, had the form

```sh
lean -j2 -DautoImplicit=false -o "$out/$module.olean" "$module.lean"
```

Here module is a slash-separated path without extension. The graph was scheduled in dependency order. [build_slice.py](../scripts/build_slice.py) provides the same direct compilation method for reviewers, with a simpler ready queue. The prebuilt input was Mathlib and its dependencies. No precompiled OAI proof, replacement interface or patched upstream module was used.

## Checks and limitations

The [Mathlib-only log](mathlib.log) covers eight modules. The [full check](check.log) uses direct Lean invocations with warnings treated as errors and a separate output directory. The checker script matches the axiom list of every requested declaration against the three standard axioms. The axiom check is transitive. In particular it checks the actual applied theorem, not just an implication with a modularity premise.

The [replay log](replay.log) covers the remaining two modules and LT.Coda. These are leanchecker kernel replays from imports. They use the same Lean kernel and do not constitute third-party verification or a replay of all dependencies from an empty environment. No Comparator result is claimed. The published Lake wrapper is a reproduction route. The recorded build used direct Lean commands and the verified local source slice, without re-downloading all dependencies via Lake.

[Check.lean](../audit/Check.lean) separately checks an elliptic model and restates the conclusion with the prime operator expanded pointwise. See the [scope note](../audit/Scope.md) for the interpretation of the statement and the limits of the conclusion.

The two replay runs returned exit code 0. All 27 axiom reports matched the whitelist. The pointwise check passed separately with warnings treated as errors. The check of LT.modularity traverses the proof of LT.might, including the scoped instance for Seed.Cottage in XL/CommonFinal.lean. No Artin hypothesis is required of the caller.
