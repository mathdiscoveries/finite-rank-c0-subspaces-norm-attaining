# FiniteRankC0Subspaces Modules

- `Defs.lean`: Core definitions `AttainsNorm`, `IsFiniteRank`, `c0Submodule`, `C0Space`, and completeness of `C0Space Γ`.
- `BishopPhelps.lean`, `Brouwer.lean`: Pure-kernel Bishop–Phelps functional attainment and Kuhn–Sperner–Brouwer fixed-point infrastructure.
- `C0Splitting.lean`, `CommonHead.lean`, `AngularPrices.lean`, `AngularMesh.lean`, `ContactMeasure.lean`, `KLMW313Plane.lean`: Common-head splitting, 1D angular price fields, and standalone plane density (`C6`).
- `LocalDual.lean`, `LocalGaussian.lean`, `HighDimContact.lean`, `GaussianMoments.lean`, `GaussianPriceField.lean`, `GaussianSlopeLimit.lean`: Higher-dimensional contact measure, Gaussian heat-kernel smoothing, finite-grid Brouwer + Arzelà–Ascoli equilibrium price fields, dyadic slope limit, and local dual row closure.
- `RowNorm.lean`, `SecondOrder.lean`, `GoodPoint.lean`, `ContactMap.lean`, `RangeReduction.lean`, `KLMW313FiniteRank.lean`: Second-order normal-pair transfer from local dual rows to arbitrary finite-dimensional normed targets and final range-preserving finite-rank density (`C1`–`C5`).
- `Sanity.lean`: Affirmative/negative calibrations of all 4 definitions and hypothesis-satisfiability witnesses for `C1`–`C6`.
- `Verify.lean`: `#check` and `#print axioms` audit across the 337 explicitly listed theorem and lemma declarations in `FiniteRankC0Subspaces`.
