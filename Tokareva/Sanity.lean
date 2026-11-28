module

public import Tokareva.Eight

/-!
# The definitions are not vacuous

`x₁x₂ + x₃x₄ + x₅x₆ + x₇x₈` is bent on `𝔽₂⁸`, so bent functions exist and `0` is a sum of two of
them. The theorem `f8_not_isBentSum` therefore does not hold merely because `IsBent` is never
satisfied.

The proof uses the step `f ↦ x₁x₂ + f(x₃, …)`, which multiplies every Walsh coefficient by `±2`.
-/

@[expose] public section

namespace Tokareva

open Finset

/-- Add a new hyperbolic pair: `(pair f)(a, b, y) = ab + f(y)`. -/
def pair {m : ℕ} (f : BoolFun m) : BoolFun (m + 2) :=
  fun x => x 0 * x 1 + f (Fin.tail (Fin.tail x))

theorem sum_pair_sgn (c d : ZMod 2) :
    ∑ a : ZMod 2, ∑ b : ZMod 2, sgn (a * b + a * c + b * d) = 2 * sgn (c * d) := by
  fin_cases c <;> fin_cases d <;> rfl

theorem walsh_pair {m : ℕ} (f : BoolFun m) (c d : ZMod 2) (ω : Fin m → ZMod 2) :
    walsh (pair f) (Fin.cons c (Fin.cons d ω)) = 2 * sgn (c * d) * walsh f ω := by
  have key : ∀ (a b : ZMod 2) (y : Fin m → ZMod 2),
      sgn (pair f (Fin.cons a (Fin.cons b y)) + dot (Fin.cons a (Fin.cons b y) :
        Fin (m + 2) → ZMod 2) (Fin.cons c (Fin.cons d ω))) =
      sgn (a * b + a * c + b * d) * sgn (f y + dot y ω) := by
    intro a b y
    rw [dot_cons, dot_cons, ← sgn_add]
    congr 1
    simp only [pair, Fin.tail_cons, Fin.cons_zero]
    change a * b + f y + (a * c + (b * d + dot y ω)) = _
    ring
  rw [walsh, sum_cons]
  simp_rw [sum_cons (m := m) (fun x => sgn (pair f (Fin.cons _ x) + _)), key,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_pair_sgn, walsh]

theorem abs_walsh_pair {m : ℕ} (f : BoolFun m) (ω : Fin (m + 2) → ZMod 2) :
    |walsh (pair f) ω| = 2 * |walsh f (Fin.tail (Fin.tail ω))| := by
  have hω : ω = Fin.cons (ω 0) (Fin.cons (Fin.tail ω 0) (Fin.tail (Fin.tail ω))) := by
    simp only [Fin.cons_self_tail]
  rw [hω, walsh_pair, Fin.tail_cons, Fin.tail_cons, abs_mul, abs_mul]
  have : |sgn (ω 0 * Fin.tail ω 0)| = 1 := by
    generalize ω 0 * Fin.tail ω 0 = t
    fin_cases t <;> rfl
  rw [this]
  norm_num

/-- `x₁x₂ + x₃x₄ + x₅x₆ + x₇x₈` on `𝔽₂⁸`. -/
def q4 : BoolFun 8 := pair (pair (pair (pair (0 : BoolFun 0))))

theorem q4_apply (x : Fin 8 → ZMod 2) : q4 x = x 0 * x 1 + (x 2 * x 3 + (x 4 * x 5 +
    (x 6 * x 7 + 0))) := rfl

theorem isBent_q4 : IsBent q4 := by
  intro ω
  rw [q4, abs_walsh_pair, abs_walsh_pair, abs_walsh_pair, abs_walsh_pair]
  have : ∀ ω : Fin 0 → ZMod 2, walsh (0 : BoolFun 0) ω = 1 := fun ω => rfl
  rw [this]
  norm_num

/-- `0 = q₄ + q₄` is a sum of two bent functions on `𝔽₂⁸`. -/
theorem isBentSum_zero : IsBentSum (0 : BoolFun 8) :=
  ⟨q4, q4, isBent_q4, isBent_q4, by funext x; simp [← two_mul, show (2 : ZMod 2) = 0 from rfl]⟩

end Tokareva

end
