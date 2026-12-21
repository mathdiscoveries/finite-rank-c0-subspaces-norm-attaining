# FiniteRankC0Subspaces

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization resolving **Problem 3.13** of Kadets, López, Martín, and Werner (*Norm attaining operators of finite rank*, `arXiv:1905.08272`, `doi:10.1515/9783110656756-013`) for all finite-rank bounded linear operators on arbitrary closed real linear subspaces of `c₀(Γ)`.

AI systems generated and checked the formalization under human direction. No human mathematician has yet refereed the proof.

## Summary of Main Results (`6/6` Compared Specifications: 2 Main Theorems, 2 Formulations, 2 Corollaries; Zero External Hypotheses)

All spaces and operators are over `ℝ`, with zero separability, finite-codimension, proximinality, basis, or approximation-property assumptions on the domain subspace `X ⊆ c₀(Γ, ℝ)`:

- **C1 (`FiniteRankC0Subspaces.klmw313_finiteRank_sameRange_lp`, main theorem):** For every index set `Γ`, every real Banach space `X` linearly isometric to a subspace of `c₀(Γ, ℝ)` (`lp (fun _ : Γ => ℝ) ⊤` vanishing along `cofinite`), every real normed space `Y` (not necessarily complete), and every finite-rank `T : X →L[ℝ] Y`, `T` lies in the operator-norm closure of norm-attaining finite-rank operators `S : X →L[ℝ] Y` with `LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap`.
- **C2 (`FiniteRankC0Subspaces.klmw313_finiteRank_zeroAtInfty`, canonical formulation):** Equivalent formulation for discrete `Γ` and `E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ` into any real Banach space `Y`.
- **C3 (`FiniteRankC0Subspaces.klmw313_finiteRank_c0`, canonical formulation):** Equivalent formulation for `E →ₗᵢ[ℝ] C0Space Γ` into any real Banach space `Y`.
- **C4 (`FiniteRankC0Subspaces.klmw313_approximable_zeroAtInfty`, corollary):** Closure corollary for Banach targets `Y`: every approximable operator `T ∈ closure {F | IsFiniteRank F}` on a closed subspace of `C₀(Γ, ℝ)` into a real Banach space `Y` lies in `closure {S | IsFiniteRank S ∧ AttainsNorm S}`. This extends to all compact operators whenever finite-rank operators are dense in `K(E, Y)` (in particular if `E*` or `Y` has the approximation property), whereas compact-operator density fails in general even for domains with a Schauder basis (Martín 2014, Proposition 3 and Corollary 4).
- **C5 (`FiniteRankC0Subspaces.klmw313_euclidean_c0`, corollary):** For every `k : ℕ`, `NA(E, ℓ₂ᵏ)` is dense in `L(E, ℓ₂ᵏ)` for every closed subspace `E ⊆ c₀(Γ)`.
- **C6 (`FiniteRankC0Subspaces.klmw313_plane_lp`, main theorem):** Standalone plane result without requiring completeness of `X`: for every (not necessarily closed) real linear subspace `X ⊆ c₀(Γ)`, `NA(X, ℓ₂²)` is dense in `L(X, ℓ₂²)`.

## Prior Work and Antecedents

- V. Kadets, G. López, M. Martín, and D. Werner, *Norm attaining operators of finite rank* (`arXiv:1905.08272`, *The Mathematical Legacy of Victor Lomonosov: Operator Theory*, De Gruyter 2020, pp. 157–188, `doi:10.1515/9783110656756-013`): poses Problem 3.13 asking whether finite-rank norm-attaining operators are dense from every closed subspace of `c₀`, covering, in particular, proximinal finite-codimensional subspaces (Example 3.12(a)).
- M. Martín, *A Banach space whose set of norm-attaining functionals is algebraically trivial* (`doi:10.1016/j.jfa.2024.110815`, J. Funct. Anal. 288, 2025): constructs an equivalent renorming of `c₀` with no two-dimensional subspace of norm-attaining functionals.
- M. Han, M. Martín, and D. L. Rodríguez-Vidanes, *Norm-attaining operators on renormings of c₀* (`arXiv:2611.28352`, 2026): studies norm-attaining operators on Read's space and Martin's space while its introduction describes the general finite-rank problem as open.
- Y. Ma, *OpenAI_AP_BAP_Functional_Analysis_Complete_* (`doi:10.5281/zenodo.23889700`, 2026): integrated Zenodo volume proving compact and finite-rank norm-attaining density on finite-codimensional closed subspaces of standard `c₀` via tail-constraint induction and face reduction (NA01 Theorem 1.1, PDF pp. 103, 109–110) and on `c₀`-sums of single-constraint finite-codimensional blocks (NA05 Theorem 4.1, PDF p. 137), and separately formulating a Hilbert-range longitudinal/transverse target without constructing it on general Banach sources (NA08 §5, PDF p. 155); none settles arbitrary closed subspaces of `c₀` (Problem 3.13).
- G. Choi, H. del Río, A. Fovelle, M. Jung, and M. Martín, *Range strongly exposing operators between Banach spaces* (`arXiv:2503.18581`, 2025): studies range strongly exposing operators between Banach spaces.
- R. J. Aliaga, S. Dantas, J. Guerrero-Viu, M. Jung, and Ó. Roldán, *Integral representations of projective norm-attaining tensors* (`arXiv:2602.23796`, 2026): studies integral projective norm-attaining tensors in projective tensor products.
- M. Jung, G. Martínez-Cervantes, and A. Rueda Zoca, *Rank-one perturbations and norm-attaining operators* (`doi:10.1007/s00209-024-03458-z`, Math. Z. 2024): studies norm attainment via rank-one perturbations.
- G. Choi, Y. S. Choi, M. Jung, and M. Martín, *On quasi norm attaining operators between Banach spaces* (`doi:10.1007/s13398-022-01281-x`, RACSAM 116, 2022): characterizes RNP via quasi norm-attaining operators.
- H. del Río, *Bollobás-type theorems for range strongly exposing operators* (`doi:10.1007/s13398-026-01928-z`, RACSAM 120, 2026): studies Bishop–Phelps–Bollobás properties for range strongly exposing operators.
- E. Bishop and R. R. Phelps, *A proof that every Banach space is subreflexive* (`doi:10.1090/S0002-9904-1961-10514-4`, Bull. Amer. Math. Soc. 67, 1961, pp. 97–98): foundational density theorem for norm-attaining functionals on real Banach spaces.
- J. Lindenstrauss, *On operators which attain their norm* (`doi:10.1007/BF02759700`, Israel J. Math. 1, 1963, pp. 139–148): foundational introduction of norm-attaining operator density theory and properties (A) and (B).
- G. Godefroy and V. Indumathi, *Proximinality in subspaces of c₀* (`doi:10.1006/jath.1999.3382`, J. Approx. Theory 101, 1999, pp. 175–181): shows `NA(X)` is linear for finite-codimensional proximinal subspaces of `c₀` and exhibits a closed hyperplane where linearity fails.
- M. Martín, *Norm-attaining compact operators* (`doi:10.1016/j.jfa.2014.05.019`, J. Funct. Anal. 267, 2014, pp. 1585–1592): shows existence of compact operators from closed subspaces of `c₀` whose dual fails the approximation property (even with a Schauder basis; Proposition 3 and Corollary 4) that cannot be approximated by norm-attaining operators.
- Arbitrary real Banach domains outside `c₀(Γ)` remain open.

## Verification

- Toolchain: `leanprover/lean4:v4.35.0` with targeted `Mathlib` imports only.
- All proofs in `Solution.lean` and the audited `FiniteRankC0Subspaces` library use zero `sorry`, zero `native_decide`, and only the three standard axioms `{propext, Classical.choice, Quot.sound}` across all 337 explicitly listed theorem and lemma declarations in `FiniteRankC0Subspaces/Verify.lean`. By design of the Palomar Comparator interface, `Challenge.lean` holds 6 intentional `sorry` theorem stubs checked against `Solution.lean` by Comparator.
- See `FiniteRankC0Subspaces/Sanity.lean` (including an explicit non-norm-attaining dyadic functional on `c₀(ℕ)` calibrating `AttainsNorm` and all 6 hypothesis-satisfiability witnesses) and `FiniteRankC0Subspaces/Verify.lean`.

Result page: https://mathdiscoveries.org/results/finite-rank-c0-subspaces-norm-attaining

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
