module

public import Tokareva.Eight

/-!
# A counterexample to Tokareva's derivative conjecture on `𝔽₂¹⁰`

Lemma 4.4 (one direction, due to Shaporenko) and Theorem 4.5 with `n = 10` of Feng, Jiang, Li, Li
and Tang (arXiv:2610.32239). The function `h₁₀(x) = x₂ + f₈(x₃, …, x₁₀)` is balanced, has
algebraic degree at most `4 = 10/2 - 1` and the nonzero period `e₁`, but it is not a derivative of a
bent function.

*Shaporenko.* If `x₂ + f(z) = D_{e₁} g` for a bent `g` on `𝔽₂^(m+2)`, then with
`v₀(z) = g(0, f(z), z)` every Walsh coefficient `W_g(0, d, β)` equals `2 W_{v₀ + d f}(β)`, so `v₀`
and `v₀ + f` are bent and `f = v₀ + (v₀ + f)`.

*Periods.* If `h₁₀ = D_a g` then `a` is a period of `h₁₀`. A period `(a₁, a₂, b)` of `h₁₀` has
`f₈(y + b) = f₈(y) + a₂`; `a₂ = 1` would make `f₈` balanced, but `wt(f₈) = 28`, so `a₂ = 0` and `b`
is a period of `f₈`, hence `b = 0`. So `a ∈ {0, e₁}`; `a = 0` is impossible since `h₁₀ ≠ 0`, and
`a = e₁` would make `f₈` a sum of two bent functions.
-/

@[expose] public section

namespace Tokareva

open Finset MvPolynomial

theorem sum_zmod2 (F : ZMod 2 → ℤ) : ∑ a, F a = F 0 + F 1 := Fin.sum_univ_two F

theorem cons_add_cons {m : ℕ} (a b : ZMod 2) (x y : Fin m → ZMod 2) :
    (Fin.cons a x : Fin (m + 1) → ZMod 2) + Fin.cons b y = Fin.cons (a + b) (x + y) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem cons_zero_zero {m : ℕ} : (Fin.cons 0 0 : Fin (m + 1) → ZMod 2) = 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem one_add_sgn (x c : ZMod 2) : 1 + sgn (x + c) = if x = c then 2 else 0 := by
  fin_cases x <;> fin_cases c <;> rfl

theorem sum_sgn_mul_one_add (F : ZMod 2 → ZMod 2) (c : ZMod 2) :
    ∑ x : ZMod 2, sgn (F x) * (1 + sgn (x + c)) = 2 * sgn (F c) := by
  simp_rw [one_add_sgn, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ c]
  simp [mul_comm]

/-- **Shaporenko (one direction).** If `x₂ + f(z) = g(x) + g(x + e₁)` for a bent function `g` on
`𝔽₂^(m+2)`, then `f` is a sum of two bent functions on `𝔽₂ᵐ`. -/
theorem isBentSum_of_derivative {m : ℕ} (f : BoolFun m) (g : BoolFun (m + 2)) (hg : IsBent g)
    (hD : ∀ x₂ z, x₂ + f z = g (Fin.cons 0 (Fin.cons x₂ z)) + g (Fin.cons 1 (Fin.cons x₂ z))) :
    IsBentSum f := by
  set v₀ : BoolFun m := fun z => g (Fin.cons 0 (Fin.cons (f z) z)) with hv₀
  have hW : ∀ d β, walsh g (Fin.cons 0 (Fin.cons d β)) = 2 * walsh (v₀ + fun z => d * f z) β := by
    intro d β
    have hg1 : ∀ x₂ z, g (Fin.cons 1 (Fin.cons x₂ z)) = g (Fin.cons 0 (Fin.cons x₂ z)) + x₂ + f z :=
      by
      intro x₂ z
      have := hD x₂ z
      have h2 : ∀ a b c : ZMod 2, a = b + c → c = b + a := by decide
      rw [h2 _ _ _ this]
      ring
    rw [walsh, sum_cons, sum_zmod2]
    simp_rw [sum_cons (m := m) (fun x => sgn (g (Fin.cons _ x) + _)), dot_cons, hg1]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm, walsh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have key : ∀ x₂ : ZMod 2,
        sgn (g (Fin.cons 0 (Fin.cons x₂ z)) + (0 * 0 + (x₂ * d + dot z β))) +
        sgn (g (Fin.cons 0 (Fin.cons x₂ z)) + x₂ + f z + (1 * 0 + (x₂ * d + dot z β))) =
        sgn (g (Fin.cons 0 (Fin.cons x₂ z)) + x₂ * d + dot z β) * (1 + sgn (x₂ + f z)) := by
      intro x₂
      have e1 : g (Fin.cons 0 (Fin.cons x₂ z)) + (0 * 0 + (x₂ * d + dot z β)) =
          g (Fin.cons 0 (Fin.cons x₂ z)) + x₂ * d + dot z β := by ring
      have e2 : g (Fin.cons 0 (Fin.cons x₂ z)) + x₂ + f z + (1 * 0 + (x₂ * d + dot z β)) =
          (g (Fin.cons 0 (Fin.cons x₂ z)) + x₂ * d + dot z β) + (x₂ + f z) := by ring
      rw [e1, e2, sgn_add (g (Fin.cons 0 (Fin.cons x₂ z)) + x₂ * d + dot z β)]
      ring
    simp_rw [key]
    rw [sum_sgn_mul_one_add (fun x₂ => g (Fin.cons 0 (Fin.cons x₂ z)) + x₂ * d + dot z β) (f z)]
    simp only [hv₀, Pi.add_apply]
    congr 2
    ring
  have hbent : ∀ d : ZMod 2, IsBent (v₀ + fun z => d * f z) := by
    intro d β
    have h := hg (Fin.cons 0 (Fin.cons d β))
    rw [hW, abs_mul, show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ] at h
    norm_num at h
    linarith
  have h0 : (v₀ + fun z => (0 : ZMod 2) * f z) = v₀ := by
    funext z
    simp
  refine ⟨v₀, v₀ + fun z => 1 * f z, h0 ▸ hbent 0, hbent 1, ?_⟩
  funext z
  simp only [Pi.add_apply, one_mul]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- `x₂ + f₈(x₃, …, x₁₀)` on `𝔽₂¹⁰`, with the variables indexed from `0`. -/
def h10 : BoolFun 10 := fun x => x 1 + f8 (Fin.tail (Fin.tail x))

theorem h10_cons (a b : ZMod 2) (y : Fin 8 → ZMod 2) :
    h10 (Fin.cons a (Fin.cons b y)) = b + f8 y := by
  simp [h10, Fin.tail_cons]

theorem sum_boole_add_one (c : ZMod 2) :
    ∑ b : ZMod 2, (if b + c = 1 then (1 : ℤ) else 0) = 1 := by
  fin_cases c <;> rfl

/-- `h₁₀` is balanced. -/
theorem h10_isBalanced : IsBalanced h10 := by
  have inner : ∀ a : ZMod 2,
      (∑ x : Fin 9 → ZMod 2, if h10 (Fin.cons a x) = 1 then (1 : ℤ) else 0) = 256 := by
    intro a
    rw [sum_cons]
    simp_rw [h10_cons]
    rw [Finset.sum_comm]
    simp_rw [sum_boole_add_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have : (∑ x, if h10 x = 1 then (1 : ℤ) else 0) = 512 := by
    rw [sum_cons, sum_zmod2, inner, inner]
    norm_num
  rw [Finset.sum_boole] at this
  unfold IsBalanced
  norm_num
  omega

/-- `h₁₀` has algebraic degree at most `4 = 10 / 2 - 1`. -/
theorem h10_hasDegreeLE : HasDegreeLE h10 (10 / 2 - 1) := by
  refine ⟨X 1 + X 2 * X 3 * (X 4 * X 5 + X 6 * X 7 + X 8 * X 9), ?_, fun x => ?_⟩
  · have hX : ∀ i j : Fin 10, (X i * X j : MvPolynomial (Fin 10) (ZMod 2)).totalDegree ≤ 2 :=
      fun i j => (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
    refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]; norm_num) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (hX 4 5) (hX 6 7))) (hX 8 9))
    have := hX 2 3
    omega
  · simp only [map_add, map_mul, eval_X]
    rfl

/-- `e₁` is a nonzero period of `h₁₀`. -/
theorem h10_isPeriod : IsPeriod h10 (Pi.single 0 1) := by
  intro x
  have : Fin.tail (Fin.tail (x + Pi.single 0 1)) = Fin.tail (Fin.tail x) := by
    funext i
    simp [Fin.tail, Fin.succ_ne_zero]
  simp [h10, this]

/-- `f₈` has weight `28`. -/
theorem wt_f8 : (∑ y, if f8 y = 1 then (1 : ℤ) else 0) = 28 := by
  rw [sum_restrict]
  · simp_rw [f8_embed]
    rw [Finset.sum_boole, card_q3]
    rfl
  · intro x hx
    simp [hx]

theorem q3_period : ∀ c : Fin 6 → ZMod 2, (∀ z, q3 (z + c) = q3 z) → c = 0 := by
  decide

/-- `f₈` has no nonzero period. -/
theorem f8_period_eq_zero (b : Fin 8 → ZMod 2) (hb : IsPeriod f8 b) : b = 0 := by
  obtain ⟨b₀, b₁, c, rfl⟩ : ∃ b₀ b₁ c, b = Fin.cons b₀ (Fin.cons b₁ c) :=
    ⟨b 0, Fin.tail b 0, Fin.tail (Fin.tail b), by simp only [Fin.cons_self_tail]⟩
  set w : Fin 6 → ZMod 2 := Pi.single 0 1 + Pi.single 1 1 with hw
  have hqw : q3 w = 1 := by decide
  have hwb : embed w + Fin.cons b₀ (Fin.cons b₁ c) = Fin.cons (1 + b₀) (Fin.cons (1 + b₁) (w + c)) :=
    by rw [embed, cons_add_cons, cons_add_cons]
  have hb₀ : b₀ = 0 := by
    by_contra h
    have h1 := hb (embed w)
    rw [hwb, eq_one_of_ne_zero _ h, f8_embed, hqw] at h1
    rw [show (1 : ZMod 2) + 1 = 0 from rfl, f8_cons_zero] at h1
    exact absurd h1 (by decide)
  have hb₁ : b₁ = 0 := by
    by_contra h
    have h1 := hb (embed w)
    rw [hwb, hb₀, eq_one_of_ne_zero _ h, f8_embed, hqw] at h1
    rw [show (1 : ZMod 2) + 0 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl,
      f8_cons_one_cons_zero] at h1
    exact absurd h1 (by decide)
  subst hb₀ hb₁
  have hc : c = 0 := by
    refine q3_period c fun z => ?_
    have h1 := hb (embed z)
    simp only [embed, cons_add_cons, add_zero] at h1
    exact (f8_embed (z + c)).symm.trans (h1.trans (f8_embed z))
  rw [hc, cons_zero_zero, cons_zero_zero]

/-- **Theorem 4.5 for `n = 10`.** `h₁₀` is not a derivative of a bent function. -/
theorem h10_not_isBentDerivative : ¬ IsBentDerivative h10 := by
  rintro ⟨g, hg, a, hD⟩
  -- `a` is a period of `h₁₀`.
  have hper : IsPeriod h10 a := by
    intro x
    rw [hD, hD, add_assoc, (add_eq_zero_iff_eq a a).2 rfl, add_zero, add_comm]
  obtain ⟨a₀, a₁, b, rfl⟩ : ∃ a₀ a₁ b, a = Fin.cons a₀ (Fin.cons a₁ b) :=
    ⟨a 0, Fin.tail a 0, Fin.tail (Fin.tail a), by simp only [Fin.cons_self_tail]⟩
  have hshift : ∀ y, f8 (y + b) = f8 y + a₁ := by
    intro y
    have := hper (Fin.cons 0 (Fin.cons 0 y))
    rw [cons_add_cons, cons_add_cons, h10_cons, h10_cons] at this
    have h2 : ∀ p q r : ZMod 2, 0 + p + q = 0 + r → q = r + p := by decide
    exact h2 _ _ _ this
  -- `a₁ = 0`, since otherwise `f₈` would be balanced.
  have ha₁ : a₁ = 0 := by
    by_contra h
    rw [eq_one_of_ne_zero _ h] at hshift
    have e1 : (∑ y, if f8 y = 1 then (1 : ℤ) else 0) =
        ∑ y, if f8 (y + b) = 1 then (1 : ℤ) else 0 :=
      (Equiv.sum_comp (Equiv.addRight b) (fun y => if f8 y = 1 then (1 : ℤ) else 0)).symm
    have e2 : ∀ y, (if f8 (y + b) = 1 then (1 : ℤ) else 0) = 1 - if f8 y = 1 then 1 else 0 := by
      intro y
      rw [hshift]
      generalize f8 y = c
      fin_cases c <;> rfl
    simp_rw [e2] at e1
    rw [Finset.sum_sub_distrib, wt_f8] at e1
    simp [Finset.card_univ, ZMod.card] at e1
  subst ha₁
  have hb : b = 0 := f8_period_eq_zero b fun y => by rw [hshift, add_zero]
  subst hb
  rw [cons_zero_zero] at hD hper
  -- `a = 0` is impossible.
  have ha₀ : a₀ = 1 := by
    by_contra h
    rw [eq_zero_of_ne_one _ h, cons_zero_zero] at hD
    have := hD (Fin.cons 0 (Fin.cons 1 0))
    rw [h10_cons, add_zero, CharTwo.add_self_eq_zero] at this
    have hf : f8 0 = 0 := by decide
    rw [hf] at this
    exact absurd this (by decide)
  subst ha₀
  -- `a = e₁`: Shaporenko's lemma makes `f₈` a sum of two bent functions.
  refine f8_not_isBentSum (isBentSum_of_derivative f8 g hg fun x₂ z => ?_)
  have := hD (Fin.cons 0 (Fin.cons x₂ z))
  have e : (Fin.cons 0 (Fin.cons x₂ z) : Fin 10 → ZMod 2) + Fin.cons 1 0 =
      Fin.cons 1 (Fin.cons x₂ z) := by
    rw [cons_add_cons, zero_add, add_zero]
  rwa [h10_cons, e] at this

/-- **Tokareva's derivative conjecture is false**: `h₁₀` on `𝔽₂¹⁰` is balanced, has algebraic
degree at most `10/2 - 1` and a nonzero period, but is not a derivative of a bent function. -/
theorem not_tokarevaDerivativeConjecture : ¬ TokarevaDerivativeConjecture := fun h =>
  h10_not_isBentDerivative (h 10 ⟨5, rfl⟩ h10 h10_isBalanced h10_hasDegreeLE
    ⟨Pi.single 0 1, fun h0 => by simpa using congrFun h0 0, h10_isPeriod⟩)

end Tokareva

end
