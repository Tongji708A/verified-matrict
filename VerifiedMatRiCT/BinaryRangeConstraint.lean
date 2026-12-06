import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedMatRiCT.BinaryRangeConstraint

/-!
MatRiCT (Esgin–Steinfeld–Liu–Ruj, ACM CCS 2019) proves a committed digit is a
bit by masking it. For bit `b` and mask `a`, the response to challenge `x` is
`f = x * b + a`. The verifier expands `f * (x - f)`. An honest bit kills the
`x ^ 2` term. A quadratic vanishing at three challenges with invertible pairwise
differences has leading coefficient zero, i.e. `b * (1 - b) = 0`. Corrector
digits lie in `{-1, 0, 1}`, the roots of `c ^ 3 - c`.
-/

variable {R : Type*} [CommRing R]

/-- Masked opening of bit `b` under challenge `x` and mask `a`. -/
def maskedResponse (x b a : R) : R :=
  x * b + a

/-- Expand the masked quadratic. The coefficient of `x ^ 2` is the bit defect. -/
theorem masked_bit_quadratic_expansion (x b a f : R) (hf : f = x * b + a) :
    f * (x - f) =
      x ^ 2 * (b * (1 - b)) + x * (a * (1 - 2 * b)) - a ^ 2 := by
  subst hf
  ring

/-- A genuine bit `b ∈ {0, 1}` makes the quadratic defect vanish. -/
theorem bit_kills_quadratic (b : R) (hb : b = 0 ∨ b = 1) : b * (1 - b) = 0 := by
  rcases hb with rfl | rfl <;> ring

/-- Honest bits drop the degree in the challenge from 2 to 1. -/
theorem honest_bit_eliminates_x_sq (x b a : R) (hb : b * (1 - b) = 0) :
    (x * b + a) * (x - (x * b + a)) = x * (a * (1 - 2 * b)) - a ^ 2 := by
  have h := masked_bit_quadratic_expansion x b a (x * b + a) rfl
  rw [hb] at h
  simpa [mul_zero, zero_add] using h

/-- The gap between `f * (x - f)` and the linear form is `x ^ 2 * (b * (1 - b))`. -/
theorem masked_gap_is_bit_defect (x b a f : R) (hf : f = x * b + a) :
    f * (x - f) - (x * (a * (1 - 2 * b)) - a ^ 2) = x ^ 2 * (b * (1 - b)) := by
  rw [masked_bit_quadratic_expansion x b a f hf]
  ring

/-- One invertible difference turns two roots into a linear relation on `(e2, e1)`. -/
theorem divided_difference_linear (x y e2 e1 e0 u : R)
    (hx : x ^ 2 * e2 + x * e1 + e0 = 0) (hy : y ^ 2 * e2 + y * e1 + e0 = 0)
    (hu : (y - x) * u = 1) : e2 * (x + y) + e1 = 0 := by
  have hdiff : (y ^ 2 * e2 + y * e1 + e0) - (x ^ 2 * e2 + x * e1 + e0) = 0 := by
    rw [hy, hx]; ring
  have hfac :
      (y ^ 2 * e2 + y * e1 + e0) - (x ^ 2 * e2 + x * e1 + e0) =
        (y - x) * (e2 * (x + y) + e1) := by ring
  rw [hfac] at hdiff
  have hmul : u * ((y - x) * (e2 * (x + y) + e1)) = u * 0 :=
    congrArg (fun t => u * t) hdiff
  have hleft :
      u * ((y - x) * (e2 * (x + y) + e1)) = (u * (y - x)) * (e2 * (x + y) + e1) := by ring
  have hu' : u * (y - x) = 1 := by rw [mul_comm]; exact hu
  rw [hleft, hu', one_mul, mul_zero] at hmul
  exact hmul

/-- Three unit pairwise differences force the quadratic coefficient `e2` to vanish. -/
theorem three_challenge_extracts_binary_bit (x0 x1 x2 e2 e1 e0 u10 u20 u21 : R)
    (h0 : x0 ^ 2 * e2 + x0 * e1 + e0 = 0) (h1 : x1 ^ 2 * e2 + x1 * e1 + e0 = 0)
    (h2 : x2 ^ 2 * e2 + x2 * e1 + e0 = 0) (hu10 : (x1 - x0) * u10 = 1)
    (hu20 : (x2 - x0) * u20 = 1) (hu21 : (x2 - x1) * u21 = 1) : e2 = 0 := by
  have c10 := divided_difference_linear x0 x1 e2 e1 e0 u10 h0 h1 hu10
  have c20 := divided_difference_linear x0 x2 e2 e1 e0 u20 h0 h2 hu20
  have hgap : (e2 * (x0 + x2) + e1) - (e2 * (x0 + x1) + e1) = 0 := by rw [c20, c10]; ring
  have hgap' : (e2 * (x0 + x2) + e1) - (e2 * (x0 + x1) + e1) = e2 * (x2 - x1) := by ring
  have hz : e2 * (x2 - x1) = 0 := by rw [← hgap']; exact hgap
  have hmul : u21 * (e2 * (x2 - x1)) = u21 * 0 := congrArg (fun t => u21 * t) hz
  have hleft : u21 * (e2 * (x2 - x1)) = (u21 * (x2 - x1)) * e2 := by ring
  have hu : u21 * (x2 - x1) = 1 := by rw [mul_comm]; exact hu21
  rw [hleft, hu, one_mul, mul_zero] at hmul
  exact hmul

/-- The same extraction with `e2` instantiated as the bit defect `b * (1 - b)`. -/
theorem three_challenge_forces_binary_digit (b a x0 x1 x2 u10 u20 u21 : R)
    (h0 : x0 ^ 2 * (b * (1 - b)) + x0 * (a * (1 - 2 * b)) + (-(a ^ 2)) = 0)
    (h1 : x1 ^ 2 * (b * (1 - b)) + x1 * (a * (1 - 2 * b)) + (-(a ^ 2)) = 0)
    (h2 : x2 ^ 2 * (b * (1 - b)) + x2 * (a * (1 - 2 * b)) + (-(a ^ 2)) = 0)
    (hu10 : (x1 - x0) * u10 = 1) (hu20 : (x2 - x0) * u20 = 1)
    (hu21 : (x2 - x1) * u21 = 1) : b * (1 - b) = 0 :=
  three_challenge_extracts_binary_bit x0 x1 x2 (b * (1 - b)) (a * (1 - 2 * b)) (-(a ^ 2))
    u10 u20 u21 h0 h1 h2 hu10 hu20 hu21

/-- Ternary corrector polynomial: `(c + 1) * c * (c - 1) = c ^ 3 - c`. -/
theorem corrector_ternary_constraint (c : ℤ) : (c + 1) * c * (c - 1) = c ^ 3 - c := by ring

/-- Each corrector value in `{-1, 0, 1}` is a root. -/
theorem corrector_ternary_vanishes (c : ℤ) (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    (c + 1) * c * (c - 1) = 0 := by
  rcases hc with rfl | rfl | rfl <;> decide

/-- Over `ℤ` those three corrector values are the only roots. -/
theorem corrector_ternary_zero_forces_member (c : ℤ) (h : (c + 1) * c * (c - 1) = 0) :
    c = -1 ∨ c = 0 ∨ c = 1 := by
  rw [mul_assoc] at h
  rcases mul_eq_zero.mp h with h1 | hrest
  · left
    omega
  · rcases mul_eq_zero.mp hrest with hz | hcm
    · right; left; exact hz
    · right; right; omega

end VerifiedMatRiCT.BinaryRangeConstraint
