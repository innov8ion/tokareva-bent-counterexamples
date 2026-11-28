module

public import Tokareva.Eight

/-!
# Counterexamples in every even dimension `n ≥ 8`

Theorem 3.2 and Corollary 3.4 of Feng, Jiang, Li, Li and Tang (arXiv:2610.32239), and their
Theorem 4.2.

*Divisibility.* Let `n = k + r` be even with `2k < n`, and let `s` be a Boolean function on `𝔽₂ʳ`.
If the cylinder `x₁ ⋯ x_k · s(x_{k+1}, …, x_n)` is a sum of two bent functions, then
`2^(k+1) ∣ wt(s)`.

*The family.* For `n = 2m ≥ 8`, `f_n = x₁ ⋯ x_{m-2} · q₃(x_{m-1}, …, x_{m+4})` has algebraic degree
at most `m` and `wt = 7 · 2^(m-2)`, which `2^(m-1)` does not divide. We write `m = t + 4`, so that
`k = t + 2` and `r = 6 + t`.
-/

@[expose] public section

namespace Tokareva

open Finset MvPolynomial

/-- The cylinder `x₁ ⋯ x_k · s(x_{k+1}, …, x_{k+r})` on `𝔽₂^(k+r)`. -/
def cyl (k : ℕ) {r : ℕ} (s : BoolFun r) : BoolFun (k + r) :=
  fun x => (∏ i : Fin k, x (Fin.castAdd r i)) * s (fun j => x (Fin.natAdd k j))

/-- The Hamming weight of a Boolean function, as an integer. -/
def wt {r : ℕ} (s : BoolFun r) : ℤ := ∑ z, if s z = 1 then 1 else 0

theorem sum_append {k r : ℕ} (F : (Fin (k + r) → ZMod 2) → ℤ) :
    ∑ x, F x = ∑ u : Fin k → ZMod 2, ∑ z : Fin r → ZMod 2, F (Fin.append u z) := by
  rw [← (Fin.appendEquiv k r).sum_comp, Fintype.sum_prod_type]
  rfl

theorem dot_append {k r : ℕ} (u v : Fin k → ZMod 2) (z β : Fin r → ZMod 2) :
    dot (Fin.append u z) (Fin.append v β) = dot u v + dot z β := by
  simp [dot, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem cyl_append {k r : ℕ} (s : BoolFun r) (u : Fin k → ZMod 2) (z : Fin r → ZMod 2) :
    cyl k s (Fin.append u z) = (∏ i, u i) * s z := by
  simp [cyl, Fin.append_left, Fin.append_right]

theorem prod_eq_zero_of_ne_one {k : ℕ} (u : Fin k → ZMod 2) (hu : u ≠ 1) : ∏ i, u i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  exact Finset.prod_eq_zero (Finset.mem_univ i) (eq_zero_of_ne_one _ hi)

theorem walsh_cases_of_isBent {n : ℕ} (b : BoolFun n) (hb : IsBent b) (ω : Fin n → ZMod 2) :
    walsh b ω = 2 ^ (n / 2) ∨ walsh b ω = -2 ^ (n / 2) :=
  (abs_eq (by positivity)).1 (hb ω)

/-- **Theorem 3.2 (cylinder form, Corollary 3.4).** If `x₁ ⋯ x_k · s` is a sum of two bent
functions on `𝔽₂^(k+r)`, with `k + r` even and `2k < k + r`, then `2^(k+1)` divides `wt(s)`. -/
theorem dvd_wt_of_isBentSum {k r : ℕ} (hn : Even (k + r)) (hk : 2 * k < k + r) (s : BoolFun r)
    (hs : IsBentSum (cyl k s)) : (2 : ℤ) ^ (k + 1) ∣ wt s := by
  obtain ⟨g, h, hg, hh, hf⟩ := hs
  set N : ℤ := 2 ^ ((k + r) / 2) with hN
  set φ : (Fin (k + r) → ZMod 2) → ℤ := fun x => if cyl k s x = 1 then sgn (g x) else 0 with hφ
  have two_φ : ∀ x, 2 * φ x = sgn (g x) - sgn (h x) := by
    intro x
    simp only [hφ, show cyl k s x = g x + h x from congrFun hf x]
    exact two_mul_ite (g x) (h x)
  -- Lemma 3.1: every Fourier coefficient of `φ` is `0` or `±N`.
  have hΦ : ∀ ω, (∑ x, φ x * sgn (dot x ω)) = 0 ∨ (∑ x, φ x * sgn (dot x ω)) = N ∨
      (∑ x, φ x * sgn (dot x ω)) = -N := by
    intro ω
    have h2 : 2 * ∑ x, φ x * sgn (dot x ω) = walsh g ω - walsh h ω := by
      rw [walsh_eq, walsh_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, two_φ]
      ring
    rcases walsh_cases_of_isBent g hg ω with h1 | h1 <;>
      rcases walsh_cases_of_isBent h hh ω with h3 | h3 <;>
      rw [h1, h3] at h2 <;> omega
  -- Restrict to the coset `x₁ = ⋯ = x_k = 1`.
  set ψ : (Fin r → ZMod 2) → ℤ := fun z => φ (Fin.append 1 z) with hψ
  have hft : ∀ β, ft ψ β = ∑ x, φ x * sgn (dot x (Fin.append 0 β)) := by
    intro β
    rw [sum_append, Finset.sum_eq_single (1 : Fin k → ZMod 2)]
    · simp only [ft, hψ, dot_append, dot_zero_right, zero_add]
    · intro u _ hu
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [hφ, cyl_append, prod_eq_zero_of_ne_one u hu]
    · simp
  have hW : ∀ β, ft ψ β = 0 ∨ ft ψ β = N ∨ ft ψ β = -N :=
    fun β => hft β ▸ hΦ (Fin.append 0 β)
  have hsq : ∑ z, ψ z ^ 2 = wt s := by
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hψ, hφ, cyl_append, Pi.one_apply, Finset.prod_const_one, one_mul]
    split_ifs
    · rw [sq, sgn_mul_self]
    · simp
  -- Parseval and inversion, then the congruence modulo `2N² = 2^(k+r+1)`.
  have hN2 : N ^ 2 = 2 ^ (k + r) := by
    rw [hN, ← pow_mul, mul_comm, Nat.two_mul_div_two_of_even hn]
  have hdvd : 2 * N ^ 2 ∣ ∑ β, (ft ψ β ^ 2 - N * ft ψ β) := by
    refine Finset.dvd_sum fun β _ => ?_
    rcases hW β with hb | hb | hb <;> rw [hb]
    · exact ⟨0, by ring⟩
    · exact ⟨0, by ring⟩
    · exact ⟨1, by ring⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ft_sq, sum_ft, hsq, hN2] at hdvd
  have h3 : (2 : ℤ) ^ r * 2 ^ (k + 1) ∣ 2 ^ r * (wt s - N * ψ 0) := by
    have : (2 : ℤ) * 2 ^ (k + r) = 2 ^ r * 2 ^ (k + 1) := by ring
    rw [← this]
    convert hdvd using 1
    ring
  have h4 : (2 : ℤ) ^ (k + 1) ∣ wt s - N * ψ 0 :=
    (mul_dvd_mul_iff_left (by positivity)).1 h3
  have h5 : (2 : ℤ) ^ (k + 1) ∣ N := by
    rw [hN]
    exact pow_dvd_pow 2 (by obtain ⟨c, hc⟩ := hn; omega)
  have := dvd_add h4 (dvd_mul_of_dvd_left h5 (ψ 0))
  simpa using this

/-- `q₃(x₁, …, x₆)` viewed as a function on `𝔽₂^(6+t)` that ignores the last `t` coordinates. -/
def sB (t : ℕ) : BoolFun (6 + t) := fun y => q3 (fun i => y (Fin.castAdd t i))

/-- **The family of Theorem 4.2.** For `n = 2m = (t + 2) + (6 + t)`,
`f_n = x₁ ⋯ x_{m-2} · q₃(x_{m-1}, …, x_{m+4})`. -/
def fB (t : ℕ) : BoolFun ((t + 2) + (6 + t)) := cyl (t + 2) (sB t)

theorem wt_q3 : wt q3 = 28 := by
  rw [wt, Finset.sum_boole, card_q3]
  rfl

theorem wt_sB (t : ℕ) : wt (sB t) = 2 ^ t * 28 := by
  rw [wt, sum_append]
  simp only [sB, Fin.append_left]
  rw [← wt_q3, wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  simp

/-- **Theorem 4.2.** `f_n` is not a sum of two bent functions. -/
theorem fB_not_isBentSum (t : ℕ) : ¬ IsBentSum (fB t) := by
  intro hs
  have h := dvd_wt_of_isBentSum (k := t + 2) (r := 6 + t) ⟨t + 4, by ring⟩ (by omega) (sB t) hs
  rw [wt_sB, show t + 2 + 1 = t + 3 by ring, pow_add, mul_dvd_mul_iff_left (by positivity)] at h
  norm_num at h

theorem totalDegree_X_mul_X {σ : Type*} (i j : σ) :
    (X i * X j : MvPolynomial σ (ZMod 2)).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

/-- `f_n` has algebraic degree at most `n / 2`. -/
theorem fB_hasDegreeLE (t : ℕ) : HasDegreeLE (fB t) (((t + 2) + (6 + t)) / 2) := by
  let a : Fin 6 → Fin ((t + 2) + (6 + t)) := fun i => Fin.natAdd (t + 2) (Fin.castAdd t i)
  refine ⟨(∏ i : Fin (t + 2), X (Fin.castAdd (6 + t) i)) *
      (X (a 0) * X (a 1) + X (a 2) * X (a 3) + X (a 4) * X (a 5)), ?_, ?_⟩
  · have hP : (∏ i : Fin (t + 2), X (Fin.castAdd (6 + t) i) :
        MvPolynomial (Fin ((t + 2) + (6 + t))) (ZMod 2)).totalDegree ≤ t + 2 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
    refine (totalDegree_mul _ _).trans ?_
    have hQ := (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (totalDegree_X_mul_X (a 0) (a 1)) (totalDegree_X_mul_X (a 2) (a 3))))
      (totalDegree_X_mul_X (a 4) (a 5)))
    omega
  · intro x
    simp [fB, cyl, sB, q3, a]

/-- **Tokareva's conjecture fails in every even dimension `n ≥ 8`.** -/
theorem exists_not_isBentSum (n : ℕ) (hn : Even n) (h8 : 8 ≤ n) :
    ∃ f : BoolFun n, HasDegreeLE f (n / 2) ∧ ¬ IsBentSum f := by
  obtain ⟨t, rfl⟩ : ∃ t, n = (t + 2) + (6 + t) := by
    obtain ⟨c, hc⟩ := hn
    exact ⟨c - 4, by omega⟩
  exact ⟨fB t, fB_hasDegreeLE t, fB_not_isBentSum t⟩

end Tokareva

end
