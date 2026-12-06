import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedMatRiCT.CorrectorValuesCarry

/-!
MatRiCT (Esgin–Steinfeld–Liu–Ruj, ePrint 2019/1287, Lemma 4.2) checks binary
decomposition of input and output amounts with corrector (carry) values.
At bit `j` the aggregated input-minus-output digit `Δ_j` and the carries obey
`Δ_j + c_{j-1} - 2 * c_j = 0` (with `c_{-1} = 0`). The weighted sum then
telescopes to `2^4 * c_3`. A zero top carry forces exact integer balance.
A nonzero top carry mints `16` unbacked coins even though every bit equation holds.
-/

/-- Four-bit place value `b0 + 2 b1 + 4 b2 + 8 b3`. -/
def val4 (b0 b1 b2 b3 : ℤ) : ℤ :=
  b0 + 2 * b1 + 4 * b2 + 8 * b3

/-- A digit used by the binary encoding. -/
def isBit (b : ℤ) : Prop :=
  b = 0 ∨ b = 1

/-- Carry chain: the base-`2` weighting cancels every carry except the top. -/
theorem corrector_four_bit_telescoping
    (Δ0 Δ1 Δ2 Δ3 c0 c1 c2 c3 : ℤ)
    (h0 : Δ0 - 2 * c0 = 0)
    (h1 : Δ1 + c0 - 2 * c1 = 0)
    (h2 : Δ2 + c1 - 2 * c2 = 0)
    (h3 : Δ3 + c2 - 2 * c3 = 0) :
    Δ0 + 2 * Δ1 + 4 * Δ2 + 8 * Δ3 = 16 * c3 := by
  linarith

/-- Top carry fixed at zero restores exact conservation of the integer amount. -/
theorem matrict_zero_top_carry_forces_exact_balance
    (Δ0 Δ1 Δ2 Δ3 c0 c1 c2 : ℤ)
    (h0 : Δ0 - 2 * c0 = 0)
    (h1 : Δ1 + c0 - 2 * c1 = 0)
    (h2 : Δ2 + c1 - 2 * c2 = 0)
    (h3 : Δ3 + c2 = 0) :
    Δ0 + 2 * Δ1 + 4 * Δ2 + 8 * Δ3 = 0 := by
  have h3' : Δ3 + c2 - 2 * (0 : ℤ) = 0 := by omega
  have htele :=
    corrector_four_bit_telescoping Δ0 Δ1 Δ2 Δ3 c0 c1 c2 0 h0 h1 h2 h3'
  omega

/--
One zero input and two outputs of value `8` (only the `2^3` digit set).
Carries `(c0, c1, c2, c3) = (0, 0, 0, -1)` meet every bit equation, the top
carry is nonzero, and the outputs exceed the input by `16` coins.
-/
theorem missing_top_carry_inflation_counterexample :
    let i0 : ℤ := 0; let i1 : ℤ := 0; let i2 : ℤ := 0; let i3 : ℤ := 0
    let o0 : ℤ := 0; let o1 : ℤ := 0; let o2 : ℤ := 0; let o3 : ℤ := 1
    let p0 : ℤ := 0; let p1 : ℤ := 0; let p2 : ℤ := 0; let p3 : ℤ := 1
    let c0 : ℤ := 0; let c1 : ℤ := 0; let c2 : ℤ := 0; let c3 : ℤ := -1
    let Δ0 : ℤ := i0 - (o0 + p0)
    let Δ1 : ℤ := i1 - (o1 + p1)
    let Δ2 : ℤ := i2 - (o2 + p2)
    let Δ3 : ℤ := i3 - (o3 + p3)
    isBit i0 ∧ isBit i1 ∧ isBit i2 ∧ isBit i3 ∧
      isBit o0 ∧ isBit o1 ∧ isBit o2 ∧ isBit o3 ∧
      isBit p0 ∧ isBit p1 ∧ isBit p2 ∧ isBit p3 ∧
      c3 ≠ 0 ∧
      Δ0 - 2 * c0 = 0 ∧
      Δ1 + c0 - 2 * c1 = 0 ∧
      Δ2 + c1 - 2 * c2 = 0 ∧
      Δ3 + c2 - 2 * c3 = 0 ∧
      val4 o0 o1 o2 o3 + val4 p0 p1 p2 p3 - val4 i0 i1 i2 i3 = 16 ∧
      Δ0 + 2 * Δ1 + 4 * Δ2 + 8 * Δ3 = 16 * c3 := by
  simp only [isBit, val4]
  decide

/--
Aggregated digits of `M` inputs and `S` outputs, with carries strictly inside
`(-S, M)`, keep the corrector expression strictly below `2 (M + S)`.
A modulus `q` with `2 (M + S) ≤ q / 2` therefore cannot hide a nonzero residue.
-/
theorem corrector_small_modulus_no_wrap
    (M S inSum_j outSum_j c_prev c_curr : ℤ)
    (hin0 : 0 ≤ inSum_j) (hinM : inSum_j ≤ M)
    (hout0 : 0 ≤ outSum_j) (houtS : outSum_j ≤ S)
    (hpLo : -S < c_prev) (hpHi : c_prev < M)
    (hcLo : -S < c_curr) (hcHi : c_curr < M) :
    |(inSum_j - outSum_j) + c_prev - 2 * c_curr| < 2 * (M + S) := by
  have hspan :
      -(2 * (M + S)) < (inSum_j - outSum_j) + c_prev - 2 * c_curr ∧
        (inSum_j - outSum_j) + c_prev - 2 * c_curr < 2 * (M + S) := by
    omega
  rwa [abs_lt]

end VerifiedMatRiCT.CorrectorValuesCarry
