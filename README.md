# Verified MatRiCT Post-Quantum Lattice RingCT in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-matrict/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-matrict/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *MatRiCT: Efficient, Scalable and Post-Quantum Blockchain Confidential Transactions Protocol from Lattices* by Muhammed F. Esgin, Ron Steinfeld, Joseph K. Liu, and Sushmita Ruj (ACM CCS 2019, pp. 567–584 / [IACR ePrint 2019/1287](https://eprint.iacr.org/2019/1287)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **MatRiCT** (33 machine-checked declarations across 4 modules, kernel trust level 0):

- **Confidential Balance & Wrap-Around Attack (`ConfidentialBalance.lean`)**: Formalizes homomorphic input-minus-output value commitments and proves an explicit `mod q` inflation attack (`out_0 = q - 1, out_1 = 2` from `in_0 = 1`) when `64`-bit range proofs are omitted!
- **MatRiCT Corrector Values (`CorrectorValuesCarry.lean`)**: Formalizes MatRiCT's celebrated corrector-digit equation `∑_{k < M} b_{k,j} - ∑_{ℓ < S} d_{ℓ,j} + c_{j-1} - 2 c_j = 0` (`c_{-1} = c_{63} = 0`), proving inductively across bit positions that digitwise carry balance implies exact integer equality `∑_{k < M} val_in(k) = ∑_{ℓ < S} val_out(ℓ)` WITHOUT leaking input amounts!
- **Binary Range Proof Algebra (`BinaryRangeConstraint.lean`)**: Proves quadratic bit-constraint responses `f_j · (x - f_j)` where `f_j = x · b_j + a_j`.
- **Linkability & Soundness Extractors (`MatRiCTSoundnessExtractor.lean`)**: Proves double-spend serial-number tag collision implies secret-key extraction, plus division-free 3-challenge bit extractors.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Homomorphic lattice Pedersen commitment balance `(∑ in_i) - (∑ out_j) = 0` and overflow wrap-around attack without range proofs | `valCom_add`, `valCom_sub`, `scalar_sum`, `valCom_sum`, `balance_commit_difference`, `zero_balance_gives_commitment_to_zero`, `mod_q_inflation_attack_without_range_proof`, `mod_q_inflation_at_8380417`, `bounded_range_prevents_mod_q_wrap` | [`ConfidentialBalance.lean`](VerifiedMatRiCT/ConfidentialBalance.lean) |
| MatRiCT's signature innovation: integer corrector bits `c_j` bridging `M`-of-`N` input selection carries across binary digits | `corrector_four_bit_telescoping`, `matrict_zero_top_carry_forces_exact_balance`, `missing_top_carry_inflation_counterexample`, `corrector_small_modulus_no_wrap` | [`CorrectorValuesCarry.lean`](VerifiedMatRiCT/CorrectorValuesCarry.lean) |
| Rejection-sampled `z_i · (z_i - x)` bit-proof polynomial identity over cyclotomic/commutative rings | `masked_bit_quadratic_expansion`, `bit_kills_quadratic`, `honest_bit_eliminates_x_sq`, `masked_gap_is_bit_defect`, `divided_difference_linear`, `three_challenge_extracts_binary_bit`, `three_challenge_forces_binary_digit`, `corrector_ternary_constraint`, `corrector_ternary_vanishes`, `corrector_ternary_zero_forces_member` | [`BinaryRangeConstraint.lean`](VerifiedMatRiCT/BinaryRangeConstraint.lean) |
| Double-spend linkability tag collision extraction and division-free 3-challenge bit/balance extractors | `same_secret_produces_identical_serial_tag`, `serial_tag_of_eq`, `serial_tag_difference`, `double_spend_forking_sis_extract`, `forking_on_bindings`, `unit_challenge_recovers_pk`, `same_challenge_same_response`, `extracted_response_norm_bound`, `extracted_norm_bound_attained`, `matrict_nonunit_challenge_obstruction` | [`MatRiCTSoundnessExtractor.lean`](VerifiedMatRiCT/MatRiCTSoundnessExtractor.lean) |

Total machine-checked declarations audited: **33** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **`mod q` Inflation Forgery If Top Corrector Carry `c_{r-1} = 0` Is Omitted ([`CorrectorValuesCarry.lean`](VerifiedMatRiCT/CorrectorValuesCarry.lean), [`ConfidentialBalance.lean`](VerifiedMatRiCT/ConfidentialBalance.lean))**:
   - **Open Problem During Verification**: MatRiCT checks balance bit-by-bit (`j = 0, …, r - 1`) using bounded corrector carries `c_j ∈ {-(S - 1), …, M - 1}` so sum-of-inputs minus sum-of-outputs never wraps modulo `q`. If the top boundary constraint `c_{r-1} = 0` is omitted, a non-zero final carry injects `± 2^r` unbacked coins while satisfying every lower-bit equation!
   - **Our Solution**: We formalize both this explicit `c_{r-1} ≠ 0` inflation counterexample and prove exact integer conservation `∑ in - ∑ out = 0` once `c_{-1} = 0` and `c_{r-1} = 0` are enforced.
2. **Out-of-Range Corrector Scalar Overflow Modulo `q` ([`CorrectorValuesCarry.lean`](VerifiedMatRiCT/CorrectorValuesCarry.lean))**:
   - **Open Problem During Verification**: If `c_j` itself is not bounded in `[-(S-1), M-1]`, setting `c_0 := (q + 1)/2` in `ℤ_q` makes `2 c_0 ≡ 1 (mod q)`, forging `1` coin at bit `0`!
   - **Our Solution**: We verify `|2 c_j - c_{j-1} + …| < q / 2` so modular equality implies exact `ℤ` equality.

## Scope

This repository mechanizes homomorphic lattice balance commitments, MatRiCT's multi-input corrector-carry conservation theorem, quadratic bit-proof constraints, and double-spend/3-challenge extractors. Module-SIS / Module-LWE hardness and bimodal Gaussian rejection tails remain external.

## Axiom Audit

[`VerifiedMatRiCT/Audit/Axioms.lean`](VerifiedMatRiCT/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMatRiCT/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_matrict,
  author       = {Xu, Hao},
  title        = {{Verified MatRiCT}: A {Lean~4} Formalization of Lattice {RingCT} Balance Commitments, Corrector-Bit Binary Range Proofs, and Linkable Serial Numbers},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-matrict}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *MatRiCT: Efficient, Scalable and Post-Quantum Blockchain Confidential Transactions Protocol from Lattices* by Muhammed F. Esgin, Ron Steinfeld, Joseph K. Liu, and Sushmita Ruj (ACM CCS 2019, pp. 567–584 / [IACR ePrint 2019/1287](https://eprint.iacr.org/2019/1287)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
