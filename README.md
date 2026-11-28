# Counterexamples to Tokareva's conjectures on bent functions, in Lean 4

A machine-checked Lean 4 proof that both of Tokareva's conjectures on bent functions are false, following Feng, Jiang, Li, Li and Tang, [*A counterexample to Tokareva's conjecture on sums of two bent functions*](https://arxiv.org/abs/2610.32239) (arXiv:2610.32239, 2026).

**Registered on Palomar** as [PALOMAR-2026-11-28-000015](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000015) (release v1.0.0, commit `105292f`), after `lake comparator` with Lean's kernel, NanoDa and con-ron and Palomar's automated review of the statements. The statements are proposed for formal-conjectures in [google-deepmind/formal-conjectures#8517](https://github.com/google-deepmind/formal-conjectures/pull/8517).

A Boolean function f on 𝔽₂ⁿ (n even) is *bent* when every Walsh coefficient W_f(ω) = ∑ₓ (−1)^(f(x) + ⟨x, ω⟩) has absolute value 2^(n/2).

> **Bent-sum conjecture** (Tokareva 2011). Every Boolean function on 𝔽₂ⁿ of algebraic degree at most n/2 is a sum of two bent functions.
>
> **False:** x₁x₂(x₃x₄ + x₅x₆ + x₇x₈) on 𝔽₂⁸ has degree 4 but is not a sum of two bent functions, and the paper's family gives a counterexample in every even dimension n ≥ 8.

> **Derivative conjecture** (Tokareva 2016). Every balanced Boolean function on 𝔽₂ⁿ of degree at most n/2 − 1 with a nonzero period is a derivative g(x) + g(x + a) of a bent function g.
>
> **False:** x₂ + f₈(x₃, …, x₁₀) on 𝔽₂¹⁰, where f₈ is the function above, is balanced, has degree 4 and the period e₁, but is not a derivative of a bent function.

```lean
theorem Tokareva.not_tokarevaConjecture : ¬ TokarevaConjecture

theorem Tokareva.exists_not_isBentSum (n : ℕ) (hn : Even n) (h8 : 8 ≤ n) :
    ∃ f : BoolFun n, HasDegreeLE f (n / 2) ∧ ¬ IsBentSum f

theorem Tokareva.not_tokarevaDerivativeConjecture : ¬ TokarevaDerivativeConjecture
```

## What is new, and what is not

- **The mathematics is Feng, Jiang, Li, Li and Tang's.** They report that the counterexamples and proofs were found with LLM agents (MiniMax M3.1-Flash-Preview, NSUCRYPTO 2026) and that the authors checked every statement. Kepes, Kercsó-Molnár and Viczián ([arXiv:2611.06744](https://arxiv.org/abs/2611.06744)) independently gave a different family of counterexamples. Potapov (2023) had disproved the derivative conjecture for large n by counting.
- **This is an independent formal verification.** The paper mentions a Lean verification of its main theorems that is not public as of this release. We found no public Lean formalization of either counterexample on GitHub, on isitsolved.com or in formal-conjectures (28 November 2026, UTC). This proof was written from the paper alone.
- **Not formalized:** the derivative counterexamples for even n ≥ 12 (the paper's Theorem 4.7 beyond n = 10), and the exact algebraic degrees. The degree statements are upper bounds, which is what the counterexamples need.

## How the proof works

1. **Sign restriction** (the paper's Lemma 3.1). If f = g + h with g, h bent, then φ = ((−1)^g − (−1)^h)/2 equals (−1)^g on the support of f and 0 off it, and every Fourier coefficient of φ is 0 or ±2^(n/2).
2. **Divisibility** (Theorem 3.2, in the cylinder form of Corollary 3.4). If x₁⋯x_k · s is a sum of two bent functions and 2k < n, restrict φ to the coset x₁ = ⋯ = x_k = 1. Parseval and Fourier inversion on 𝔽₂^(n−k), with each coefficient ψ̂ in {0, ±N}, give 2N² ∣ ∑ (ψ̂² − Nψ̂), hence 2^(k+1) ∣ wt(s).
3. **The family** (Theorem 4.2). f_n = x₁⋯x_{m−2} · q₃(x_{m−1}, …, x_{m+4}) with n = 2m has wt = 7 · 2^(m−2), which 2^(m−1) does not divide. For n = 8 there is also a short direct proof: 512 would have to divide 64 · 28 = 1792.
4. **The derivative conjecture** (Lemma 4.6, one direction, and Theorem 4.7 for n = 10). If h₁₀ = D_a g with g bent, then a is a period of h₁₀. Its only nonzero period is e₁, because wt(f₈) = 28 and f₈ has no nonzero period. For a = e₁, Shaporenko's lemma splits f₈ into two bent functions, which step 2 rules out.

`Tokareva/Sanity.lean` proves that x₁x₂ + x₃x₄ + x₅x₆ + x₇x₈ is bent, so the main theorems do not hold merely because `IsBent` can never be satisfied.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: the definitions and the three theorems, Mathlib imports only |
| `Solution.lean` | Re-exports the proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `Tokareva/Defs.lean` | Boolean functions, the Walsh transform, bent functions, algebraic degree, both conjectures, and f₈ |
| `Tokareva/Fourier.lean` | Orthogonality of characters, Fourier inversion at 0 and Parseval on 𝔽₂ᵐ |
| `Tokareva/Eight.lean` | The n = 8 counterexample, with a direct proof |
| `Tokareva/Family.lean` | The divisibility theorem and the family for every even n ≥ 8 |
| `Tokareva/Derivative.lean` | Shaporenko's lemma (one direction) and the n = 10 derivative counterexample |
| `Tokareva/Sanity.lean` | x₁x₂ + x₃x₄ + x₅x₆ + x₇x₈ is bent |
| `formalization.yaml` | Sources, authorship and AI use, in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format |
| `scripts/`, `.github/` | The [Palomar](https://palomar-registry.org/) template's source, metadata and Comparator checks, run in CI |

## Building

Pinned to Lean v4.36.0 and Mathlib `fc4f59e`. Every Lean file is a module, as the Palomar registry requires.

```sh
lake exe cache get               # fetch prebuilt Mathlib
lake build                       # builds in under a minute once Mathlib is cached
./scripts/verify-comparator.sh   # Linux with bubblewrap: check Solution against Challenge
```

Comparator checks that the three theorems in `Solution` prove exactly the statements in `Challenge.lean`, using only `propext`, `Classical.choice` and `Quot.sound`, and replays the proof in Lean's kernel and in the independent NanoDa and con-ron kernels. The sources contain no `sorry` and no `native_decide`.

## How to cite

Goldstick, D. I. (2026). *Lean 4 Formalization of Counterexamples to Tokareva's Conjectures on Bent Functions*. Zenodo. https://doi.org/10.5281/zenodo.24615636 (all versions; v1.0.0 is https://doi.org/10.5281/zenodo.24615637). See also [`CITATION.cff`](CITATION.cff).

## Credits and AI use

- **Mathematics:** Yansong Feng, Hao Jiang, Guancheng Li, Tianyi Li and Lili Tang (arXiv:2610.32239), building on Shaporenko (2023) and Kolomeec and Pavlov (2009). The conjectures are Natalia Tokareva's.
- **Formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The formalization was produced with Claude (Anthropic) in Claude Code, using the model Claude Opus 5.5, under the direction of David I. Goldstick, who is responsible for this work. The Lean kernel checks the proof; whether the Lean statements match the intended theorems can be reviewed in `Challenge.lean`, whose definitions follow the paper.

## References

- Y. Feng, H. Jiang, G. Li, T. Li and L. Tang, *A counterexample to Tokareva's conjecture on sums of two bent functions*, arXiv:2610.32239 (2026). https://arxiv.org/abs/2610.32239
- M. R. Kepes, A. Kercsó-Molnár and A. Viczián, *A family of symmetric counterexamples to the bent sum decomposition conjecture*, arXiv:2611.06744 (2026). https://arxiv.org/abs/2611.06744
- N. Tokareva, *On the number of bent functions from iterative constructions: lower bounds and hypotheses*, Adv. Math. Commun. 5(4) (2011) 609–621. https://doi.org/10.3934/amc.2011.5.609
- N. N. Tokareva, *On the set of derivatives of a Boolean bent function*, Prikl. Diskr. Mat. Prilozh. 9 (2016) 35 (in Russian). https://doi.org/10.17223/2226308X/9/14
- A. Shaporenko, *Derivatives of bent functions in connection with the bent sum decomposition problem*, Des. Codes Cryptogr. 91(5) (2023) 1607–1625. https://doi.org/10.1007/s10623-022-01167-4
- V. N. Potapov, *Existence of balanced functions that are not derivative of bent functions*, REDUNDANCY 2023, IEEE, 51–53. https://doi.org/10.1109/Redundancy59964.2023.10330175
- N. A. Kolomeec and A. V. Pavlov, *Properties of bent functions with minimal distance*, Prikl. Diskr. Mat. 4(6) (2009) 5–20 (in Russian). https://www.mathnet.ru/eng/pdm155
- O. S. Rothaus, *On "bent" functions*, J. Combin. Theory Ser. A 20(3) (1976) 300–305. https://doi.org/10.1016/0097-3165(76)90024-8

## License

Apache-2.0. See [`LICENSE`](LICENSE).
