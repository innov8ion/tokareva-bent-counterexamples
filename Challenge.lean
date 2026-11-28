module

public import Mathlib

/-!
# Challenge: Tokareva's two conjectures on bent functions are false

Boolean functions on `𝔽₂ⁿ` are maps `(Fin n → ZMod 2) → ZMod 2`. The Walsh–Hadamard transform of
`f` is `W_f(ω) = ∑ₓ (-1)^(f(x) + ⟨x, ω⟩)`, and `f` is *bent* when `|W_f(ω)| = 2^(n/2)` for every
`ω`. The algebraic degree of `f` is at most `d` when `f` is the evaluation of a polynomial over
`𝔽₂` of total degree at most `d`.

Tokareva conjectured that, for even `n`, every Boolean function on `𝔽₂ⁿ` of algebraic degree at
most `n/2` is a sum of two bent functions. She also conjectured that every balanced Boolean
function of degree at most `n/2 - 1` with a nonzero period is a derivative `g(x) + g(x + a)` of a
bent function `g`.

*References:*
- N. Tokareva, *On the number of bent functions from iterative constructions: lower bounds and
  hypotheses*, Adv. Math. Commun. 5 (2011), 609–621.
- N. N. Tokareva, *On the set of derivatives of a Boolean bent function*, Prikl. Diskr. Mat.
  Prilozh. 9 (2016), 35 (in Russian), doi:10.17223/2226308X/9/14.
- Y. Feng, H. Jiang, G. Li, T. Li, L. Tang, *A counterexample to Tokareva's conjecture on sums of
  two bent functions*, [arXiv:2610.32239](https://arxiv.org/abs/2610.32239) (2026).
-/

@[expose] public section

namespace Tokareva

/-- Boolean functions on `𝔽₂ⁿ`. -/
abbrev BoolFun (n : ℕ) := (Fin n → ZMod 2) → ZMod 2

/-- The sign `(-1)^a` of `a ∈ 𝔽₂`, as an integer. -/
def sgn (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

/-- The standard inner product `⟨x, ω⟩ = ∑ᵢ xᵢ ωᵢ` on `𝔽₂ⁿ`. -/
def dot {n : ℕ} (x ω : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * ω i

/-- The Walsh–Hadamard transform `W_f(ω) = ∑ₓ (-1)^(f(x) + ⟨x, ω⟩)`. -/
def walsh {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) : ℤ := ∑ x, sgn (f x + dot x ω)

/-- `f` is bent: every Walsh coefficient has absolute value `2^(n/2)`. -/
def IsBent {n : ℕ} (f : BoolFun n) : Prop := ∀ ω, |walsh f ω| = 2 ^ (n / 2)

/-- `f` has algebraic degree at most `d`: it is the evaluation of a polynomial over `𝔽₂` in the
variables `x₀, …, xₙ₋₁` of total degree at most `d`. -/
def HasDegreeLE {n : ℕ} (f : BoolFun n) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin n) (ZMod 2), p.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x p = f x

/-- `f` is the sum of two bent functions. -/
def IsBentSum {n : ℕ} (f : BoolFun n) : Prop :=
  ∃ g h : BoolFun n, IsBent g ∧ IsBent h ∧ f = g + h

/-- **Tokareva's conjecture.** For even `n`, every Boolean function on `𝔽₂ⁿ` of algebraic degree at
most `n/2` is a sum of two bent functions. -/
def TokarevaConjecture : Prop :=
  ∀ n : ℕ, Even n → ∀ f : BoolFun n, HasDegreeLE f (n / 2) → IsBentSum f

/-- `f` is balanced: it takes the value `1` on exactly half of `𝔽₂ⁿ`. -/
def IsBalanced {n : ℕ} (f : BoolFun n) : Prop :=
  2 * (Finset.univ.filter fun x => f x = 1).card = 2 ^ n

/-- `a` is a period of `f`: `f(x + a) = f(x)` for every `x`. -/
def IsPeriod {n : ℕ} (f : BoolFun n) (a : Fin n → ZMod 2) : Prop := ∀ x, f (x + a) = f x

/-- `f` is a derivative `D_a g(x) = g(x) + g(x + a)` of a bent function `g`, in some direction
`a`. -/
def IsBentDerivative {n : ℕ} (f : BoolFun n) : Prop :=
  ∃ g : BoolFun n, IsBent g ∧ ∃ a : Fin n → ZMod 2, ∀ x, f x = g x + g (x + a)

/-- **Tokareva's derivative conjecture.** For even `n`, every balanced Boolean function on `𝔽₂ⁿ`
of algebraic degree at most `n/2 - 1` with a nonzero period is a derivative of a bent function. -/
def TokarevaDerivativeConjecture : Prop :=
  ∀ n : ℕ, Even n → ∀ f : BoolFun n, IsBalanced f → HasDegreeLE f (n / 2 - 1) →
    (∃ a, a ≠ 0 ∧ IsPeriod f a) → IsBentDerivative f

/-- **Tokareva's conjecture is false.** -/
theorem not_tokarevaConjecture : ¬ TokarevaConjecture := by
  sorry

/-- **Tokareva's conjecture fails in every even dimension `n ≥ 8`.** -/
theorem exists_not_isBentSum (n : ℕ) (hn : Even n) (h8 : 8 ≤ n) :
    ∃ f : BoolFun n, HasDegreeLE f (n / 2) ∧ ¬ IsBentSum f := by
  sorry

/-- **Tokareva's derivative conjecture is false.** -/
theorem not_tokarevaDerivativeConjecture : ¬ TokarevaDerivativeConjecture := by
  sorry

end Tokareva

end
