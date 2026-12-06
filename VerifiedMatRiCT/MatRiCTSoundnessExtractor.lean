import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedMatRiCT.MatRiCTSoundnessExtractor

/-!
MatRiCT (Esgin–Steinfeld–Liu–Ruj) binds a coin to the serial tag `H_tag * sk`.
Two spends of one secret emit the same tag. Forking two transcripts that share
a commitment produces the SIS relation `A * (z1 - z2) = (c1 - c2) * pk`.
Over `ℤ` the extracted response is at most twice the honest bound. Over
`ℤ × ℤ` a non-unit challenge gap can kill a nonzero key difference.
-/

variable {R : Type*} [CommRing R]

/-- Serial-number / key-image tag of a spending key. -/
def serialTag (H_tag sk : R) : R :=
  H_tag * sk

/-- Equal secrets produce one tag, so a second spend of the coin collides. -/
theorem same_secret_produces_identical_serial_tag (H_tag sk1 sk2 : R) (h : sk1 = sk2) :
    H_tag * sk1 = H_tag * sk2 := by
  rw [h]

/-- The packaged tag agrees whenever the underlying secrets agree. -/
theorem serial_tag_of_eq (H_tag sk1 sk2 : R) (h : sk1 = sk2) :
    serialTag H_tag sk1 = serialTag H_tag sk2 := by
  simpa [serialTag] using same_secret_produces_identical_serial_tag H_tag sk1 sk2 h

/-- A tag gap factors as the hash row times the secret gap. -/
theorem serial_tag_difference (H_tag sk1 sk2 : R) :
    serialTag H_tag sk1 - serialTag H_tag sk2 = H_tag * (sk1 - sk2) := by
  simp [serialTag]
  ring

/-- One accepting transcript binds `A * z - c * pk` to the commitment. -/
def transcriptBinds (A z c pk com : R) : Prop :=
  A * z - c * pk = com

/-- Two bindings of one commitment subtract to an SIS relation on the fork. -/
theorem double_spend_forking_sis_extract (A z1 z2 c1 c2 pk com : R)
    (h1 : A * z1 - c1 * pk = com) (h2 : A * z2 - c2 * pk = com) :
    A * (z1 - z2) = (c1 - c2) * pk := by
  have hdiff : (A * z1 - c1 * pk) - (A * z2 - c2 * pk) = 0 := by
    rw [h1, h2]
    ring
  have hfac :
      (A * z1 - c1 * pk) - (A * z2 - c2 * pk) =
        A * (z1 - z2) - (c1 - c2) * pk := by
    ring
  exact sub_eq_zero.mp (hfac.symm.trans hdiff)

/-- The same extraction, stated on the `transcriptBinds` predicate. -/
theorem forking_on_bindings (A z1 z2 c1 c2 pk com : R)
    (h1 : transcriptBinds A z1 c1 pk com) (h2 : transcriptBinds A z2 c2 pk com) :
    A * (z1 - z2) = (c1 - c2) * pk :=
  double_spend_forking_sis_extract A z1 z2 c1 c2 pk com h1 h2

/-- A left inverse of `c1 - c2` recovers `pk` from the extracted response. -/
theorem unit_challenge_recovers_pk (A z1 z2 c1 c2 pk com u : R)
    (h1 : A * z1 - c1 * pk = com) (h2 : A * z2 - c2 * pk = com)
    (hu : (c1 - c2) * u = 1) :
    pk = u * (A * (z1 - z2)) := by
  have hsis := double_spend_forking_sis_extract A z1 z2 c1 c2 pk com h1 h2
  have hmul : u * (A * (z1 - z2)) = u * ((c1 - c2) * pk) :=
    congrArg (fun t => u * t) hsis
  have hassoc : u * ((c1 - c2) * pk) = (u * (c1 - c2)) * pk := by ring
  have hu' : u * (c1 - c2) = 1 := by
    rw [mul_comm]
    exact hu
  rw [hassoc, hu', one_mul] at hmul
  exact hmul.symm

/-- Identical challenges and responses force the two bindings to agree. -/
theorem same_challenge_same_response (A z c pk1 pk2 com : R)
    (h1 : A * z - c * pk1 = com) (h2 : A * z - c * pk2 = com) :
    c * (pk1 - pk2) = 0 := by
  have hdiff : (A * z - c * pk1) - (A * z - c * pk2) = 0 := by
    rw [h1, h2]
    ring
  have hfac : (A * z - c * pk1) - (A * z - c * pk2) = c * (pk2 - pk1) := by ring
  have hz : c * (pk2 - pk1) = 0 := hfac.symm.trans hdiff
  have hneg : pk1 - pk2 = -(pk2 - pk1) := by ring
  rw [hneg, mul_neg, hz, neg_zero]

/-- Honest responses inside `[-B, B]` extract a response inside `[-2B, 2B]`. -/
theorem extracted_response_norm_bound (z1 z2 B : ℤ) (h1 : |z1| ≤ B) (h2 : |z2| ≤ B) :
    |z1 - z2| ≤ 2 * B := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- The factor `2` is tight: the corners `B` and `-B` meet the bound. -/
theorem extracted_norm_bound_attained (B : ℤ) (hB : 0 ≤ B) :
    |B - (-B)| = 2 * B := by
  have hdiff : B - (-B) = 2 * B := by ring
  rw [hdiff]
  exact abs_of_nonneg (by linarith)

/-- On `ℤ × ℤ`, distinct challenges can still annihilate a nonzero key gap. -/
theorem matrict_nonunit_challenge_obstruction :
    ∃ c1 c2 pk_diff : ℤ × ℤ, c1 ≠ c2 ∧ pk_diff ≠ 0 ∧ (c1 - c2) * pk_diff = 0 := by
  refine ⟨(1, 0), (0, 0), (0, 1), ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

end VerifiedMatRiCT.MatRiCTSoundnessExtractor
