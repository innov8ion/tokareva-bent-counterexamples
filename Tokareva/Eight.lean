module

public import Tokareva.Fourier

/-!
# The counterexample `x₁x₂(x₃x₄ + x₅x₆ + x₇x₈)` on `𝔽₂⁸`

Following Feng, Jiang, Li, Li and Tang (arXiv:2610.32239, Lemma 3.1 and Theorem 3.2 with
`n = 8`, `k = 2`): if `f₈ = g + h` with `g, h` bent, put `φ = ((-1)^g - (-1)^h) / 2`. Then
`φ` vanishes off the support of `f₈`, which lies in the coset `x₁ = x₂ = 1`, and every Fourier
coefficient of `φ` is `0` or `±16`. Restricting `φ` to that coset gives a function `ψ` on `𝔽₂⁶`
with `ψ̂(β) ∈ {0, ±16}`, `∑ ψ² = wt(f₈) = 28`, and `ψ(0) = 0`. Parseval gives `∑ ψ̂² = 64 · 28`
and Fourier inversion gives `∑ ψ̂ = 0`. But `512 ∣ ψ̂² - 16 ψ̂` for each of the three possible
values, while `64 · 28 - 16 · 0 = 1792` is not divisible by `512`.

Since `f₈` has algebraic degree `4 = 8 / 2`, this disproves Tokareva's conjecture.
-/

@[expose] public section

namespace Tokareva

open Finset MvPolynomial

/-- Split a sum over `𝔽₂^(m+1)` along the first coordinate. -/
theorem sum_cons {m : ℕ} (F : (Fin (m + 1) → ZMod 2) → ℤ) :
    ∑ x, F x = ∑ a : ZMod 2, ∑ x : Fin m → ZMod 2, F (Fin.cons a x) := by
  rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp, Fintype.sum_prod_type]
  rfl

theorem eq_zero_of_ne_one (a : ZMod 2) (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl h

/-- The quadratic bent function `z₁z₂ + z₃z₄ + z₅z₆` on `𝔽₂⁶`, with variables indexed from `0`. -/
def q3 (z : Fin 6 → ZMod 2) : ZMod 2 := z 0 * z 1 + z 2 * z 3 + z 4 * z 5

/-- The coset `x₁ = x₂ = 1` of `𝔽₂⁸`, parametrised by `𝔽₂⁶`. -/
def embed (z : Fin 6 → ZMod 2) : Fin 8 → ZMod 2 := Fin.cons 1 (Fin.cons 1 z)

/-- Frequencies with `ω₁ = ω₂ = 0`, parametrised by `𝔽₂⁶`. -/
def lift (β : Fin 6 → ZMod 2) : Fin 8 → ZMod 2 := Fin.cons 0 (Fin.cons 0 β)

theorem f8_embed (z : Fin 6 → ZMod 2) : f8 (embed z) = q3 z := by
  change (1 : ZMod 2) * 1 * (z 0 * z 1 + z 2 * z 3 + z 4 * z 5) = q3 z
  simp [q3]

theorem f8_cons_zero (x : Fin 7 → ZMod 2) : f8 (Fin.cons 0 x) = 0 := by
  change (0 : ZMod 2) * x 0 * (x 1 * x 2 + x 3 * x 4 + x 5 * x 6) = 0
  simp

theorem f8_cons_one_cons_zero (z : Fin 6 → ZMod 2) : f8 (Fin.cons 1 (Fin.cons 0 z)) = 0 := by
  change (1 : ZMod 2) * 0 * (z 0 * z 1 + z 2 * z 3 + z 4 * z 5) = 0
  simp

theorem dot_embed_lift (z β : Fin 6 → ZMod 2) : dot (embed z) (lift β) = dot z β := by
  simp [embed, lift, dot_cons]

/-- A sum over `𝔽₂⁸` of a function vanishing off the support of `f₈` is a sum over the coset
`x₁ = x₂ = 1`. -/
theorem sum_restrict (F : (Fin 8 → ZMod 2) → ℤ) (hF : ∀ x, f8 x ≠ 1 → F x = 0) :
    ∑ x, F x = ∑ z, F (embed z) := by
  rw [sum_cons, Finset.sum_eq_single (1 : ZMod 2)]
  · rw [sum_cons, Finset.sum_eq_single (1 : ZMod 2)]
    · rfl
    · intro b _ hb
      refine Finset.sum_eq_zero fun z _ => hF _ ?_
      rw [eq_zero_of_ne_one b hb, f8_cons_one_cons_zero]
      decide
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ => hF _ ?_
    rw [eq_zero_of_ne_one a ha, f8_cons_zero]
    decide
  · simp

/-- `q₃` has weight `28`. -/
theorem card_q3 : (Finset.univ.filter fun z : Fin 6 → ZMod 2 => q3 z = 1).card = 28 := by
  decide

/-- The key identity behind Lemma 3.1: with `c = a + b`, `2 · [c = 1] (-1)^a = (-1)^a - (-1)^b`. -/
theorem two_mul_ite (a b : ZMod 2) :
    2 * (if a + b = 1 then sgn a else 0) = sgn a - sgn b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem walsh_eq {n : ℕ} (k : BoolFun n) (ω : Fin n → ZMod 2) :
    walsh k ω = ∑ x, sgn (k x) * sgn (dot x ω) := by
  simp [walsh, sgn_add]

theorem walsh_cases (k : BoolFun 8) (hk : IsBent k) (ω : Fin 8 → ZMod 2) :
    walsh k ω = 16 ∨ walsh k ω = -16 :=
  (abs_eq (by norm_num)).1 (by simpa using hk ω)

/-- **Feng–Jiang–Li–Li–Tang.** `x₁x₂(x₃x₄ + x₅x₆ + x₇x₈)` is not a sum of two bent functions on
`𝔽₂⁸`. -/
theorem f8_not_isBentSum : ¬ IsBentSum f8 := by
  rintro ⟨g, h, hg, hh, hf⟩
  -- `φ = ((-1)^g - (-1)^h) / 2`, which is `(-1)^g` on the support of `f₈` and `0` off it.
  set φ : (Fin 8 → ZMod 2) → ℤ := fun x => if f8 x = 1 then sgn (g x) else 0 with hφ
  have two_φ : ∀ x, 2 * φ x = sgn (g x) - sgn (h x) := by
    intro x
    simp only [hφ, show f8 x = g x + h x from congrFun hf x]
    exact two_mul_ite (g x) (h x)
  -- Lemma 3.1: every Fourier coefficient of `φ` is `0` or `±16`.
  have hΦ : ∀ ω, (∑ x, φ x * sgn (dot x ω)) = 0 ∨ (∑ x, φ x * sgn (dot x ω)) = 16 ∨
      (∑ x, φ x * sgn (dot x ω)) = -16 := by
    intro ω
    have h2 : 2 * ∑ x, φ x * sgn (dot x ω) = walsh g ω - walsh h ω := by
      rw [walsh_eq, walsh_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, two_φ]
      ring
    rcases walsh_cases g hg ω with h1 | h1 <;> rcases walsh_cases h hh ω with h3 | h3 <;>
      rw [h1, h3] at h2 <;> omega
  -- Restrict to the coset `x₁ = x₂ = 1`.
  set ψ : (Fin 6 → ZMod 2) → ℤ := fun z => φ (embed z) with hψ
  have hft : ∀ β, ft ψ β = ∑ x, φ x * sgn (dot x (lift β)) := by
    intro β
    rw [sum_restrict]
    · simp only [ft, hψ, dot_embed_lift]
    · intro x hx
      simp [hφ, hx]
  have hW : ∀ β, ft ψ β = 0 ∨ ft ψ β = 16 ∨ ft ψ β = -16 := fun β => hft β ▸ hΦ (lift β)
  -- `∑ ψ² = wt(f₈) = 28` and `ψ(0) = 0`.
  have hsq : ∑ z, ψ z ^ 2 = 28 := by
    have : ∀ z, ψ z ^ 2 = if q3 z = 1 then 1 else 0 := by
      intro z
      simp only [hψ, hφ, f8_embed]
      split_ifs
      · rw [sq, sgn_mul_self]
      · simp
    simp_rw [this]
    rw [Finset.sum_boole, card_q3]
    rfl
  have h0 : ψ 0 = 0 := by
    simp only [hψ, hφ, f8_embed]
    simp [q3]
  -- Parseval and Fourier inversion on `𝔽₂⁶`.
  have hP : ∑ β, ft ψ β ^ 2 = 1792 := by rw [sum_ft_sq, hsq]; norm_num
  have hI : ∑ β, ft ψ β = 0 := by rw [sum_ft, h0]; ring
  -- The contradiction modulo `512`.
  have hdvd : (512 : ℤ) ∣ ∑ β, (ft ψ β ^ 2 - 16 * ft ψ β) := by
    refine Finset.dvd_sum fun β _ => ?_
    rcases hW β with hb | hb | hb <;> rw [hb] <;> norm_num
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hP, hI] at hdvd
  norm_num at hdvd

/-- `f₈` has algebraic degree at most `4`. -/
theorem f8_hasDegreeLE : HasDegreeLE f8 4 := by
  refine ⟨X 0 * X 1 * (X 2 * X 3 + X 4 * X 5 + X 6 * X 7), ?_, fun x => by simp [f8]⟩
  have hX : ∀ i j : Fin 8, (X i * X j : MvPolynomial (Fin 8) (ZMod 2)).totalDegree ≤ 2 :=
    fun i j => (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  calc _ ≤ (X 0 * X 1 : MvPolynomial (Fin 8) (ZMod 2)).totalDegree +
          (X 2 * X 3 + X 4 * X 5 + X 6 * X 7 : MvPolynomial (Fin 8) (ZMod 2)).totalDegree :=
        totalDegree_mul _ _
    _ ≤ 2 + 2 := add_le_add (hX 0 1) ((totalDegree_add _ _).trans
        (max_le ((totalDegree_add _ _).trans (max_le (hX 2 3) (hX 4 5))) (hX 6 7)))

/-- **Tokareva's conjecture is false**: `x₁x₂(x₃x₄ + x₅x₆ + x₇x₈)` on `𝔽₂⁸` has algebraic degree
at most `8 / 2` but is not a sum of two bent functions. -/
theorem not_tokarevaConjecture : ¬ TokarevaConjecture :=
  fun h => f8_not_isBentSum (h 8 ⟨4, rfl⟩ f8 f8_hasDegreeLE)

end Tokareva

end
