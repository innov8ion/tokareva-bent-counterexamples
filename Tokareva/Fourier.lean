module

public import Tokareva.Defs

/-!
# Fourier analysis on `𝔽₂ᵐ`

Orthogonality of the characters `β ↦ (-1)^⟨z, β⟩`, the Fourier inversion formula at `0`, and
Parseval's identity, for integer-valued functions on `𝔽₂ᵐ`.
-/

@[expose] public section

namespace Tokareva

open Finset

theorem sgn_zero : sgn 0 = 1 := rfl

theorem sgn_one : sgn 1 = -1 := rfl

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  fin_cases a <;> rfl

theorem dot_add_left {m : ℕ} (x y ω : Fin m → ZMod 2) : dot (x + y) ω = dot x ω + dot y ω := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_add_right {m : ℕ} (x ω ω' : Fin m → ZMod 2) :
    dot x (ω + ω') = dot x ω + dot x ω' := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_zero_left {m : ℕ} (ω : Fin m → ZMod 2) : dot 0 ω = 0 := by
  simp [dot]

theorem dot_zero_right {m : ℕ} (x : Fin m → ZMod 2) : dot x 0 = 0 := by
  simp [dot]

theorem dot_single {m : ℕ} (x : Fin m → ZMod 2) (i : Fin m) : dot x (Pi.single i 1) = x i := by
  simp [dot, Pi.single_apply]

theorem dot_cons {m : ℕ} (a b : ZMod 2) (x ω : Fin m → ZMod 2) :
    dot (Fin.cons a x : Fin (m + 1) → ZMod 2) (Fin.cons b ω) = a * b + dot x ω := by
  simp [dot, Fin.sum_univ_succ]

/-- The additive character `β ↦ (-1)^⟨z, β⟩` of `𝔽₂ᵐ`. -/
def chr {m : ℕ} (z : Fin m → ZMod 2) : AddChar (Fin m → ZMod 2) ℤ where
  toFun β := sgn (dot z β)
  map_zero_eq_one' := by rw [dot_zero_right]; rfl
  map_add_eq_mul' a b := by rw [dot_add_right, sgn_add]

theorem eq_one_of_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-- Orthogonality of characters: `∑_β (-1)^⟨z, β⟩` is `2^m` at `z = 0` and `0` elsewhere. -/
theorem sum_sgn_dot {m : ℕ} (z : Fin m → ZMod 2) :
    ∑ β, sgn (dot z β) = if z = 0 then 2 ^ m else 0 := by
  split_ifs with hz
  · subst hz
    simp [dot_zero_left, sgn_zero, Finset.card_univ, ZMod.card]
  · have hne : chr z ≠ 1 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
      rw [AddChar.ne_one_iff]
      refine ⟨Pi.single i 1, ?_⟩
      change sgn (dot z (Pi.single i 1)) ≠ 1
      rw [dot_single, eq_one_of_ne_zero _ hi, sgn_one]
      decide
    exact AddChar.sum_eq_zero_of_ne_one hne

/-- The Fourier transform `ψ̂(β) = ∑_z ψ(z) (-1)^⟨z, β⟩` of an integer-valued function. -/
def ft {m : ℕ} (ψ : (Fin m → ZMod 2) → ℤ) (β : Fin m → ZMod 2) : ℤ :=
  ∑ z, ψ z * sgn (dot z β)

/-- Fourier inversion at `0`: `∑_β ψ̂(β) = 2^m ψ(0)`. -/
theorem sum_ft {m : ℕ} (ψ : (Fin m → ZMod 2) → ℤ) : ∑ β, ft ψ β = 2 ^ m * ψ 0 := by
  unfold ft
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_sgn_dot, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin m → ZMod 2)]
  simp [mul_comm]

theorem neg_self {m : ℕ} (z : Fin m → ZMod 2) : -z = z :=
  funext fun i => ZMod.neg_eq_self_mod_two (z i)

theorem add_eq_zero_iff_eq {m : ℕ} (z z' : Fin m → ZMod 2) : z + z' = 0 ↔ z = z' := by
  rw [add_eq_zero_iff_eq_neg, neg_self]

/-- Parseval's identity: `∑_β ψ̂(β)² = 2^m ∑_z ψ(z)²`. -/
theorem sum_ft_sq {m : ℕ} (ψ : (Fin m → ZMod 2) → ℤ) :
    ∑ β, ft ψ β ^ 2 = 2 ^ m * ∑ z, ψ z ^ 2 := by
  have h1 : ∀ β, ft ψ β ^ 2 = ∑ z, ∑ z', ψ z * ψ z' * sgn (dot (z + z') β) := by
    intro β
    rw [sq, ft, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [dot_add_left, sgn_add]
    ring
  have h2 : ∀ z, ∑ β, ∑ z', ψ z * ψ z' * sgn (dot (z + z') β) = 2 ^ m * ψ z ^ 2 := by
    intro z
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_sgn_dot, add_eq_zero_iff_eq, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ z]
    simp only [Finset.mem_univ, ite_true]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]
  rw [Finset.mul_sum]

end Tokareva

end
