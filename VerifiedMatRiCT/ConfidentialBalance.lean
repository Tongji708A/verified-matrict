import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedMatRiCT.ConfidentialBalance

/-!
MatRiCT (Esgin–Steinfeld–Liu–Ruj, ACM CCS 2019) hides amounts in homomorphic
Pedersen/Ajtai commitments `A * r + B * v`. The balance check shows that input
commitments minus output commitments open as a commitment to zero. That check
sees values only modulo `q`, so outputs may exceed inputs by a multiple of `q`.
Range bounds in `[0, q)` rule the wrap-around out.
-/

variable {R : Type*} [CommRing R]

/-- Commitment to a value `v` hidden by randomness `r`. -/
def valCom (A B r v : R) : R :=
  A * r + B * v

theorem valCom_add (A B r₁ v₁ r₂ v₂ : R) :
    valCom A B r₁ v₁ + valCom A B r₂ v₂ = valCom A B (r₁ + r₂) (v₁ + v₂) := by
  simp only [valCom]
  ring

theorem valCom_sub (A B r₁ v₁ r₂ v₂ : R) :
    valCom A B r₁ v₁ - valCom A B r₂ v₂ = valCom A B (r₁ - r₂) (v₁ - v₂) := by
  simp only [valCom]
  ring

/-- Pull a coefficient out of a finset sum. Proved here from the monoid API. -/
theorem scalar_sum {ι : Type*} (c : R) (s : Finset ι) (f : ι → R) :
    c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
  induction s using Finset.cons_induction with
  | empty => simp [sum_empty]
  | cons i s hi ih => rw [sum_cons hi, sum_cons hi, mul_add, ih]

theorem valCom_sum {M : ℕ} (A B : R) (r v : Fin M → R) :
    (∑ i : Fin M, valCom A B (r i) (v i)) =
      valCom A B (∑ i : Fin M, r i) (∑ i : Fin M, v i) := by
  simp only [valCom, sum_add_distrib, ← scalar_sum]

/-- Net commitment equals the commitment to net randomness and net value. -/
theorem balance_commit_difference {M S : ℕ} (A B : R)
    (r_in v_in : Fin M → R) (r_out v_out : Fin S → R) :
    (∑ i : Fin M, valCom A B (r_in i) (v_in i)) -
        (∑ j : Fin S, valCom A B (r_out j) (v_out j)) =
      valCom A B
        ((∑ i : Fin M, r_in i) - (∑ j : Fin S, r_out j))
        ((∑ i : Fin M, v_in i) - (∑ j : Fin S, v_out j)) := by
  rw [valCom_sum, valCom_sum, valCom_sub]

/-- Equal input and output sums leave only the randomness term `A * r_net`. -/
theorem zero_balance_gives_commitment_to_zero {M S : ℕ} (A B : R)
    (r_in v_in : Fin M → R) (r_out v_out : Fin S → R)
    (hbal : (∑ i : Fin M, v_in i) = (∑ j : Fin S, v_out j)) :
    (∑ i : Fin M, valCom A B (r_in i) (v_in i)) -
        (∑ j : Fin S, valCom A B (r_out j) (v_out j)) =
      A * ((∑ i : Fin M, r_in i) - (∑ j : Fin S, r_out j)) := by
  rw [balance_commit_difference, valCom, hbal, sub_self, mul_zero, add_zero]

/--
For any modulus `q > 2`, input `1` and non-negative outputs `q - 1`, `2`
pass the mod-`q` balance test while minting exactly `q` unbacked coins.
-/
theorem mod_q_inflation_attack_without_range_proof (q : ℤ) (hq : 2 < q) :
    let v_in : ℤ := 1
    let v_out0 : ℤ := q - 1
    let v_out1 : ℤ := 2
    0 ≤ v_out0 ∧ 0 ≤ v_out1 ∧
      (v_out0 + v_out1 - v_in) % q = 0 ∧
      v_out0 + v_out1 - v_in = q ∧
      v_out0 + v_out1 = q + 1 ∧
      v_in < v_out0 + v_out1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hsum : (q - 1) + 2 - 1 = q := by omega
    rw [hsum]
    exact Int.emod_self
  · omega
  · omega
  · omega

/-- Same mint, at the concrete modulus `8380417`. -/
theorem mod_q_inflation_at_8380417 :
    let q : ℤ := 8380417
    let v_in : ℤ := 1
    let v_out0 : ℤ := q - 1
    let v_out1 : ℤ := 2
    0 ≤ v_out0 ∧ 0 ≤ v_out1 ∧
      (v_out0 + v_out1 - v_in) % q = 0 ∧
      v_out0 + v_out1 - v_in = q ∧
      v_out0 + v_out1 = q + 1 ∧
      v_in < v_out0 + v_out1 := by
  have hq : 2 < (8380417 : ℤ) := by decide
  exact mod_q_inflation_attack_without_range_proof 8380417 hq

/-- Aggregates in `[0, q)` that agree modulo `q` are equal, so the mint cannot hide. -/
theorem bounded_range_prevents_mod_q_wrap (q sum_in sum_out : ℤ)
    (hin0 : 0 ≤ sum_in) (hin : sum_in < q)
    (hout0 : 0 ≤ sum_out) (hout : sum_out < q)
    (hmod : (sum_in - sum_out) % q = 0) :
    sum_in = sum_out := by
  have hin_mod : sum_in % q = sum_in := Int.emod_eq_of_lt hin0 hin
  have hout_mod : sum_out % q = sum_out := Int.emod_eq_of_lt hout0 hout
  have hsame : sum_in % q = sum_out % q :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod
  omega

end VerifiedMatRiCT.ConfidentialBalance
