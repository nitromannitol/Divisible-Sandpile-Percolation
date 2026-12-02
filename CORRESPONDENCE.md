# Correspondence: paper ↔ Lean

Maps every frozen declaration to *Quantitative explosion and percolation of the
divisible sandpile* (Bou-Rabee–Panagiotis).

## Conventions

- The paper is pinned at `paper/sandpile.tex`; its SHA-256 is in
  `ledger/manifest.yaml`.  Source locations are `sandpile.tex:<line range>` plus
  the LaTeX `\label` name.  Never cite an equation numeral.
- The bytes between `-- FROZEN-STATEMENT-BEGIN` and `-- FROZEN-STATEMENT-END`
  are the contract.  `python3 tools/check_manifest.py` is the authority on the
  hash recipe.

## Standing conventions

Three conventions are applied throughout and are referred to by name in the Lean
headers.

- **R1.**  A result the paper's proof quotes from another paper is stated as a
  proposition in `Sandpile/External/`, frozen like a paper statement.  When this
  repository does not prove it, it is attached to every theorem whose proof uses
  it as an explicit hypothesis, and nothing more; when it does, the proposition
  has a theorem beside it (see "Cited inputs proved here").
- **R2.**  When a Lean definition would return a junk value on inputs the paper
  never considers (the Bochner integral of a non-integrable function is zero,
  a supremum over an unbounded set is zero), the clause that rules those inputs
  out is conjoined to the statement rather than left implicit, so that the junk
  value cannot stand for a hypothesis or for a conclusion.
- **R4.**  Where a definition could be read in two ways, the reading the paper's
  proof uses is fixed explicitly in the statement rather than left to the
  reader, so that a silent choice cannot make a statement vacuous.

## Main results

The main results are additionally exposed, stated in full, in
[`Sandpile/MainTheorems.lean`](Sandpile/MainTheorems.lean), each proved by
`exact` of its certified statement, and all twelve are restated over a
Mathlib-only vocabulary for the comparator (see [`SandpileAudit/`](SandpileAudit/)).  The
hypothesis-free forms of Theorems 1.1, 1.2, 1.3(i)(a), 1.3(i)(b) and 1.3(ii)(c) have their own
pairs, `SandpileAudit/<Pair>Unconditional/`, checked against
`Sandpile.percolation_below_criticality_proved`, `Sandpile.critical_level_percolation_proved`,
`Sandpile.mean_growth_le_three_proved`, `Sandpile.brownian_scaling_limit_proved` and
`Sandpile.four_sobolev_of_proved_inputs`.

| Source | Main theorem | Certified statement | Comparator |
|---|---|---|---|
| Theorem 1.1, `thm:main-nontriviality` | `Sandpile.percolation_below_criticality` | `Sandpile.Frozen.percolation_below_criticality` | `SandpileAudit/Nontriviality/` |
| Theorem 1.2, `thm:main-critical-level-percolation` | `Sandpile.critical_level_percolation` | `Sandpile.Frozen.critical_level_percolation` | `SandpileAudit/CriticalLevels/` |
| Theorem 1.3(i)(a), `thm:main-explosion` | `Sandpile.mean_growth_le_three` | `Sandpile.Frozen.mean_growth_le_three` | `SandpileAudit/MeanGrowthLow/` |
| Theorem 1.3(i)(b), `thm:main-explosion` | `Sandpile.brownian_scaling_limit` | `Sandpile.Frozen.brownian_scaling_limit` | `SandpileAudit/BrownianScalingLimit/` |
| Theorem 1.3(ii)(a), first clause, `thm:main-explosion` | `Sandpile.mean_growth_four` | `Sandpile.Frozen.mean_growth_four` | `SandpileAudit/MeanGrowthFour/` |
| Theorem 1.3(ii)(a), second clause, `thm:main-explosion` | `Sandpile.four_first_order` | `Sandpile.Frozen.four_first_order` | `SandpileAudit/FourFirstOrder/` |
| Theorem 1.3(ii)(b), `thm:main-explosion` | `Sandpile.four_gaussian` | `Sandpile.Frozen.four_gaussian` | `SandpileAudit/FourGaussian/` |
| Theorem 1.3(ii)(c), `thm:main-explosion` | `Sandpile.four_sobolev` | `Sandpile.Frozen.four_sobolev` | `SandpileAudit/FourSobolev/` |
| Theorem 1.3(iii)(a), `thm:main-explosion` | `Sandpile.high_first_order` | `Sandpile.Frozen.high_first_order` | `SandpileAudit/HighFirstOrder/` |
| Theorem 1.3(iii)(b), `thm:main-explosion` | `Sandpile.high_tail` | `Sandpile.Frozen.high_tail` | `SandpileAudit/HighTail/` |
| Theorem 1.3(iii)(c), `thm:main-explosion` | `Sandpile.high_sobolev_limit` | `Sandpile.Frozen.high_sobolev_limit` | `SandpileAudit/HighSobolevLimit/` |
| Theorem 1.3(iii)(d), `thm:main-explosion` | `Sandpile.high_nonconvergence` | `Sandpile.Frozen.high_nonconvergence` | `SandpileAudit/HighNonconvergence/` |

Theorems 1.1 and 1.2 are also stated without the hypothesis
`Sandpile.External.BallOccupationDensity`, which `Sandpile.External.ballOccupationDensity_holds`
proves: `Sandpile.percolation_below_criticality'` and `Sandpile.critical_level_percolation'` in
[`Sandpile/PercolationCorollaries.lean`](Sandpile/PercolationCorollaries.lean), with every other
hypothesis and the conclusion as in `Sandpile/MainTheorems.lean`.  Their Mathlib-only
counterparts are in `SandpileAudit/Nontriviality/Corollary.lean` and
`SandpileAudit/CriticalLevels/Corollary.lean`.

All twelve hold without any cited hypothesis.  Theorems 1.3(ii)(a), (ii)(b) and
(iii)(a)-(d) take none in `Sandpile/MainTheorems.lean`.  Theorem 1.3(i)(a) is
`Sandpile.mean_growth_le_three_proved` and Theorem 1.3(i)(b) is
`Sandpile.brownian_scaling_limit_proved`: the certified statements with
`External.ContinuumStoppingStability`, proved by
`Sandpile.External.continuumStoppingStability_holds`, removed, and for (i)(a) also
`External.ContinuumOptimalStopping`, which its proof does not use.  Theorem 1.3(ii)(c) is
`Sandpile.four_sobolev_of_proved_inputs`.  Theorems 1.1 and 1.2 carry `External.PlanarRSW`,
`External.ContinuumRSW` and `External.CubeStoppingStability`.  The first is proved by
`Sandpile.External.planarRSW_holds` and implies the second
(`External.ContinuumRSW.continuumRSW_of_planarRSW`), so
`Sandpile.percolation_below_criticality_of_planar_rsw` and
`Sandpile.critical_level_percolation_of_planar_rsw`, applied to
`Sandpile.External.planarRSW_holds`, need only `External.CubeStoppingStability`, which
`Sandpile.External.cubeStoppingStability_holds` proves.  With every input of their certified
statements proved, `Sandpile.percolation_below_criticality_proved` and
`Sandpile.critical_level_percolation_proved` are Theorems 1.1 and 1.2 without hypotheses.

## Local Sobolev convergence

For a bounded smooth domain, `domainSobolevZero` is the closure of the compact
smooth tests in the restriction quotient of the real Fourier Sobolev space.
The field takes values in its continuous dual with the operator norm and its
Borel sigma algebra. The compact test evaluations agree with the paper's
lattice rescaling. Quantification over bounded smooth domains implements
the local convergence convention in `sandpile.tex:698–722`.

| Source | Domain-valued theorem | Content |
|---|---|---|
| Theorem 6.7, `sandpile.tex:4687–4709`, `thm:dgt4-diffusive-membrane` | `Sandpile.Continuum.dgt4_diffusive_membrane_with_domain_law` | Weak convergence of the Borel laws on the strong dual, with the original covariance and survival asymptotic. |
| Lemma 6.14, `sandpile.tex:5687–5730`, `lem:dgt4-linearization-from-survival` | `Sandpile.Continuum.dgt4_linearization_from_survival_domain` | Tested second moment and convergence in measure for the norm on the strong dual. The error bound is eventually uniform in the scale for each fixed cutoff. |

## How the paper's objects are modelled

| paper | Lean | where |
|---|---|---|
| `u_t`, the odometer driven by the masses `σ` | `Sandpile.odometer` | `Sandpile/Basic.lean` |
| `u_t`, written in the scenery `ζ` | `Sandpile.odometerOf` | `Sandpile/Walk.lean` |
| `ζ = (σ - 1)/(2d)` | `Sandpile.scenery` | `Sandpile/Walk.lean` |
| `P`, the averaging operator | `Sandpile.avg` | `Sandpile/Walk.lean` |
| `V_t`, the membrane field | `Sandpile.membrane` | `Sandpile/Walk.lean` |
| `p_k`, `g_t`, `G` | `Sandpile.heatKernel`, `greenTime`, `green` | `Sandpile/Walk.lean` |
| `g_t^D`, `g^D`, `τ_D` | `Sandpile.killedGreenTime`, `killedGreen`, `exitTime` | `Sandpile/Walk.lean` |
| simple random walk from `x` | `Sandpile.walkLaw d x` on `ℕ → Site d` | `Sandpile/Walk.lean` |
| `sup_{τ ≤ n} E_x[…]` | `Sandpile.stoppingSup` | `Sandpile/Walk.lean` |
| `v_n`, `u_t^D` | `Sandpile.stoppingValue`, `localizedOdometer` | `Sandpile/Walk.lean` |
| `p_t^{BM}`, `g_t^{BM}` | `Sandpile.Continuum.heatKernelBM`, `greenTimeBM` | `Sandpile/Continuum/Kernel.lean` |
| `C_c^∞(D)`, `‖·‖_{H^s}`, `‖·‖_{H^{-s}(D)}` | `IsTestFn`, `sobolevNormSq`, `negSobolevNorm` | `Sandpile/Continuum/Sobolev.lean` |
| `f^{(R)}(z) = f(⌊Rz⌋)`, `f^{(R)}(φ)` | `embed`, `latticePairing` | `Sandpile/Continuum/Sobolev.lean` |
| white noise `𝒲`, the field `Z` | `IsWhiteNoise`, `gaussianPotential` | `Sandpile/Continuum/WhiteNoise.lean` |
| `𝒢_{d,T}`, `ℋ_{κ,T}`, `𝒢_4`, `F^ω` | `weightedMembraneCov` (at `κ = 0` and general `κ`), `membraneCov4`, `omegaRep` | `Sandpile/Continuum/Membrane.lean` |
| `⟹ … in H^{-s}_loc`, tightness in `H^{-s}_loc` | `TendstoInNegSobolev`, `TightInNegSobolev` | `Sandpile/Continuum/Membrane.lean` |
| Brownian motion with generator `Δ/(2d)`, `𝒟_h`, `𝒰_h`, `𝒰_{h,A}` | `IsBrownian`, `brownianDiscount`, `brownianValue`, `brownianValueBall` | `Sandpile/Continuum/Stopping.lean` |

### Where the form of a Lean statement differs from the paper's

The paper is `paper/sandpile.tex`, the arXiv version with the corrections listed in
[`paper/CHANGES_FROM_ARXIV.md`](paper/CHANGES_FROM_ARXIV.md).  The rows below
record how its statements are encoded in Lean.

| paper | how the Lean statement differs | why |
|---|---|---|
| `thm:main-nontriviality`, the threshold `ρ₊` | `ρPlus` is bound after the witnesses `ρ₀`, `ν₀`, `θ₀`, `K₀` and before `ρ` | the paper writes `ρ₊ = ρ₊(d,(μ_ρ)) ∈ [ρ₀,1)`.  The membership forces `ρ₀ ≤ ρ₊`, so the threshold cannot be independent of `ρ₀`: for a valid witness `ρ₀'` above a witness-independent `ρ₊` the paper's own membership claim would fail.  The dependence the theorem's content rests on is the one the Lean statement does express, that `ρ₊` is fixed before the density `ρ` it is a threshold for |
| `thm:main-explosion` and everything in the `ζ` language | the field is fixed by its one-site law, through `centeredMassLaw d ν` or `LatticeProb.iidLaw d ν` | the paper's fields are i.i.d., and an i.i.d. field is determined by its one-site law |
| every `⟹ … in H^{-s}_loc(ℝ^d)` | two clauses: convergence in distribution of each pairing to the matching centred Gaussian, and tightness of the `H^{-s}(D)` norms | Mathlib 4.32 has no Sobolev space; for a limit that is Gaussian and a family linear in the test function, Cramér-Wold makes the pair equivalent to the paper's assertion |
| every `⟹ … in C_loc` | the same pair, with the uniform norm on compact sets in place of the `H^{-s}` norm | same reason |
| white noise, Brownian motion | predicates, with each statement quantified over a probability space carrying the objects | Mathlib 4.32 constructs neither; there is no Kolmogorov extension theorem in it.  Neither predicate is vacuous: `Sandpile.Continuum.exists_isWhiteNoise` builds a space carrying such a family from the isonormal process over a countable orthonormal basis of `L²(ℝ^d)`, and `Sandpile.Continuum.exists_isBrownian` builds one carrying the whole family of Brownian motions indexed by the starting point, from `d` independent copies of a real Brownian motion scaled by `1/√d`.  The statements quantify over a family indexed by the starting point on ONE space, which is what the construction supplies, since the starting point enters only as a translation |
| `lem:reflection-increment`, "concave in `t`" | the increments are nonincreasing | that is what the paper's proof establishes and what the rest of the paper uses |
| every node assuming `E e^{θ₀|ζ(0)|} ≤ K₀`, that is `thm:main-nontriviality`, `thm:main-critical-level-percolation`, `lem:weighted-exp-conc` (b), (c), (d), `thm:critical-toppling-d4`, `thm:d23-critical-level-percolation`, `thm:d4-ball-green-crossing`, `thm:d4-critical-level-percolation`, `lem:d4-exit-average-concentration`, `lem:dgt4-cascade`, `lem:dgt4-level-shift-decoupling`, `lem:dgt4-localization` and `thm:dgt4-nontriviality` | the exponential-moment bound is stated together with integrability of the exponential, as the paper's `K₀ < ∞` requires | the Bochner integral of a non-integrable nonnegative function is zero, so the bound alone holds for every law with no exponential moment |
| planar conclusions (`thm:d23-critical-level-percolation`, `thm:d4-critical-level-percolation`) | an infinite component of `ℤ²`, pulled back along the embedding of the coordinate plane | the paper's crossings all live inside the plane, so this is the statement its proof gives |
| `eq:dgt4-infinite-green-field`, `V_∞` | the infinite Green field is the limit of the finite-box partial sums along the boxes (`Sandpile.Support.InfiniteGreenField`), zero where the limit does not exist, not an unordered real `tsum` | modelling decision: the Gaussian Green series is not absolutely summable, so the unordered `tsum` is zero and the field vanishes; the box limit exists in `L²` and almost surely for the Gaussian scenery, which is the field the paper uses |
| `prop:fixed-scale-crossings`, `lem:finite-scale-extraction` | the white-noise hypothesis carries the continuous-modification clause of `sandpile.tex:2111`: almost-sure continuity of `u ↦ X_s(u)` for the scales the paper defines, `0 < s ≤ 1` | modelling decision: the paper's crossings are of the continuous modification's level sets, and the modification exists only up to a null set, so the clause is an explicit hypothesis in its almost-sure form |
| the continuum crossing comparison `External.ContinuumRSW`, and with it `prop:fixed-scale-crossings`, `lem:finite-scale-extraction`, `thm:limiting-odometer-crossing` | the comparison is stated for a field on a probability space, with measurable coordinates and almost surely continuous sample paths, symmetric in law and with positively associated finite-dimensional distributions, and the crossing probabilities are the outer measures of subsets of that space; the rectangles are the paper's | modelling decision: on the space of ALL planar functions a set measurable for the product σ-algebra is determined by countably many points and a horizontal line through the rectangle misses all of them, so every crossing event there has outer measure one (`Sandpile.Support.measure_crossingEvent_eq_one`); the crossing events of a field with continuous sample paths are genuine events |
| `thm:main-explosion`(i)(b), the interpolated field; `thm:main-explosion`(iii)(c)-(d), the rescaled fluctuation | `Sandpile.Continuum.multilinearInterp` and `Sandpile.Continuum.diffusiveFluctuation` are defined in `Sandpile/Support/ExplInterp.lean` and `Sandpile/Support/ExplFluctuation.lean`, not beside the statements that use them | a definition stated in a `Frozen` file forces every support module that names it to import that file, and then the theorem in it can never be proved from those modules |
| `prop:continuum-value-selfsimilar` | the value is built from a modification `Z` of the Gaussian heat potential, almost surely continuous on `[0,T] × ℝ^d` and of polynomial growth there for every `T > 0`, and the stopping input `External.ContinuumOptimalStopping` is an explicit hypothesis; the three clauses keep their shape | modelling decision: the paper fixes the locally continuous modification at `sandpile.tex:1020-1021` and says "throughout `Z` denotes that version", and the raw `gaussianPotential` of an arbitrary white-noise family has no joint regularity, so the stopping value read off it is a junk value; the modification is what makes the two transfers of `sandpile.tex:1985-1993` legitimate |
| `cor:dlt4-mean-asymptotic`, `thm:main-explosion`(i)(b) | the limiting value is built from the same modification `Z` of the Gaussian heat potential as `prop:continuum-value-selfsimilar`, carried by the binders `Z`, `hZmod`, `hZcont` and `hZgrow` in that proposition's form and position; every conclusion keeps its shape | modelling decision: the paper fixes the continuous version at `sandpile.tex:1019-1021` and `sandpile.tex:2104` and writes `Z` for it throughout the subsection, and it is continuity on the strip together with polynomial growth there that makes the supremum over the Brownian stopping rules a supremum over a bounded set of reals |
| `prop:continuum-value-selfsimilar`, `cor:dlt4-mean-asymptotic`, `thm:main-explosion`(i)(b) | the polynomial-growth clause of the modification is quantified almost surely, the constants `C` and `k` bound after the sample point | modelling decision: the potential is a centred Gaussian at each point of the strip, so the envelope of a sample path over the strip is a random quantity and the constants are read off the path; the argument that consumes the clause, `Sandpile.Support.bddAbove_farValues_of_growth_pointwise`, takes the bound at a fixed sample point |
| `prop:continuum-value-selfsimilar`, `cor:dlt4-mean-asymptotic`, the rescaled odometer and the continuum value | `Sandpile.Continuum.rescaledOdometer` and `Sandpile.Continuum.continuumValue` are defined in `Sandpile/Support/MeanAValue.lean`, not beside the statements that read them | modelling decision, for the reason already recorded for `multilinearInterp`: a definition stated in a `Frozen` file forces every support module that names it to import that file, and then the theorem in it can never be proved from those modules |
| the field `Z` of `sandpile.tex:1014-1021` | the modification of the Gaussian heat potential that is almost surely continuous on every strip `[0,T] × ℝ^d`, and its polynomial growth on every strip, are both CONSTRUCTED, as `Sandpile.Support.exists_continuous_version` and `Sandpile.Support.continuousVersionGrowth`; no external input remains for this field | the increment of the potential is a centred Gaussian whose variance is the `L²` increment of the finite-time Brownian Green kernel, that increment is Hölder of exponent a quarter in the space-time distance on every strip, and a moment of order `8(d+2)` therefore satisfies the Kolmogorov condition with exponent `d+2`, above the `d+1` of the index space; the growth is Borel-Cantelli over the unit boxes of the integer lattice against the polynomial box tail of a quantitative Kolmogorov criterion, transferred from the constructed version to every almost-surely-continuous modification by their almost-sure pointwise agreement on a countable dense subset of the strip |


The planar RSW comparison is registered as `External.PlanarRSW`, the
integer lattice site specialization of Köhler-Schindler–Tassion Theorem 1
and Comment 1, cited at `sandpile.tex:400,2064,2218,2235`. Its universal
increasing homeomorphism is chosen before the law, scale and level.
Translation invariance converts the source’s centered rectangles to the
origin-anchored rectangles used here. The field’s symmetry and positive
association are explicit hypotheses of this input; it contains no Gaussian
mean or tail estimate. The square estimate and planar duality are proved in
`Support/GaussianSquareMean.lean` and `Support/RectangleIntersection.lean`.
The comparison itself is proved by `Sandpile.External.planarRSW_holds`; see
[Planar RSW and the cited source](#planar-rsw-and-the-cited-source).

The continuum crossing comparison is registered as `External.ContinuumRSW`, the
continuum form of Köhler-Schindler–Tassion Theorem 1 and Comment 1 that the
paper applies at `sandpile.tex:2235-2240`, and Pitt's Gaussian FKG theorem as
`External.PittGaussianFKG`, cited at `sandpile.tex:2104` for the association of
the finite collections.  Both are stated on a field carried by its probability
space.  What a crossing statement of that kind can and cannot say is settled in
`Sandpile/Support/CrossUnion.lean`: the outer measure of a crossing of an almost
surely continuous field lies between the measures of the chain events
`crossApprox` at the level and at any lower level, and those are genuine events
depending on countably many values of the field.  For a law on the space of all
planar functions every crossing event has outer measure one
(`Sandpile/Support/CrossVacuity.lean`).  The continuum comparison follows from the planar one
(`External.ContinuumRSW.continuumRSW_of_planarRSW`): threshold samplings of the field on
square meshes are symmetric and associated lattice laws, fine-mesh crossings bracket the
continuum crossings up to an arbitrarily small loss of level, and the comparison passes to the
limit.  With `Sandpile.External.planarRSW_holds` it is proved by
`Sandpile.External.continuumRSW_holds`.

## Cited inputs of each node

A frozen statement whose paper proof cites a result the paper does not prove
takes that result as an explicit hypothesis, unless this repository proves it.
The cited results are the `Prop`s of `Sandpile/External/`; none of them is an
axiom.  The attribution below is the paper's own: the proof of the node cites the
displayed estimate, by its equation label.  The last column says whether the
frozen statement carries the input as a hypothesis, or whether it is a theorem of
this repository (see "Cited inputs proved here" below), so that the node assumes
nothing for it.

| node | cited input | which displays of the paper | in this repository |
|---|---|---|---|
| `lem-dgt4-blocking-to-crossing` | `External.ExteriorBoundaryConnected` | Timár Theorem 3, cited at `sandpile.tex:6595` | hypothesis |
| `prop-fixed-scale-crossings` | `External.ContinuumRSW` | the continuum form of the RSW theorem of Köhler-Schindler and Tassion, cited at `sandpile.tex:2218` and applied at `sandpile.tex:2235-2240` | hypothesis, proved: `Sandpile.External.continuumRSW_holds` |
| `prop-fixed-scale-crossings` | `External.GaussianLawDeterminedByCovariance` | the invariance in law of `𝒳_1` under the plane symmetries asserted at `sandpile.tex:2103-2104`, whose proof from the covariance identity of `Sandpile/Support/CrossBallSym.lean` needs the classical determination of a centred Gaussian law by its covariance | proved: `Sandpile.External.gaussianLawDeterminedByCovariance` |
| `prop-fixed-scale-crossings` | `External.PittGaussianFKG` | Pitt's Gaussian FKG theorem, cited at `sandpile.tex:2104` and applied at `sandpile.tex:2229` to build the circuit out of four rectangle crossings | hypothesis, proved: `Sandpile.External.pittGaussianFKG` |
| `prop-fixed-scale-crossings` | `External.Pinsker` | Pinsker's inequality, cited by name at `sandpile.tex:2390` for the last step of the level loss | proved: `Sandpile.External.pinsker` |
| `lem-finite-scale-extraction` | `External.ContinuumRSW` | the same, reached through the rescaled crossing estimate of `sandpile.tex:2429-2436`, which is `prop:fixed-scale-crossings` rescaled | hypothesis, proved: `Sandpile.External.continuumRSW_holds` |
| `lem-finite-scale-extraction` | `External.PittGaussianFKG` | the same, reached through `prop:fixed-scale-crossings` | hypothesis, proved: `Sandpile.External.pittGaussianFKG` |
| `thm-limiting-odometer-crossing` | `External.ContinuumRSW` | the same, reached through `lem:finite-scale-extraction`, which the proof at `sandpile.tex:2531-2560` applies | hypothesis, proved: `Sandpile.External.continuumRSW_holds` |
| `thm-limiting-odometer-crossing` | `External.PittGaussianFKG` | the same, reached through `lem:finite-scale-extraction` | hypothesis, proved: `Sandpile.External.pittGaussianFKG` |
| `thm-limiting-odometer-crossing` | `External.BallOccupationDensity` | the kernel of `X_s` at `sandpile.tex:2108-2121` and the stopped occupation and normalization at `sandpile.tex:2538-2549`. Mörters and Peres, *Brownian Motion*, Theorem 3.32 gives the occupation identity. Exercise 3.15 gives the disk kernel, and the exit correction following Theorem 3.30 with Theorems 3.33 and 3.35(ii) gives the three-dimensional centered kernel. [Author-hosted edition](https://www.mi.uni-koeln.de/~moerters/book/book.pdf) | hypothesis, proved: `Sandpile.External.ballOccupationDensity_holds` |
| `thm-rw`, `lem-odometer-derivative`, `lem-difference-representation`, `lem-localization-killing` | `External.OptimalStopping` | the optimal-stopping representation, `thm:RW` | proved: `Sandpile.External.optimalStopping` |
| `cor-mean-localization` | `External.HeatKernelBounds` | `eq:rw-max-displacement` | proved: `Sandpile.External.heatKernelBounds` |
| `prop-d4-diffusive-tightness` | `External.HeatKernelBounds` | `eq:rw-gaussian-upper` | proved: `Sandpile.External.heatKernelBounds` |
| `prop-d4-superdiffusive-limit` | `External.HeatKernelBounds` | `eq:rw-tv-gradient` | proved: `Sandpile.External.heatKernelBounds` |
| `thm-d4-ball-green-crossing` | `External.PlanarRSW` | Köhler-Schindler–Tassion Theorem 1 and Comment 1, cited at `sandpile.tex:400,2064,2218,2235`; dimension 4 in the RSW framework at `sandpile.tex:661-663` | hypothesis, proved: `Sandpile.External.planarRSW_holds`; discharged by `Sandpile.d4_ball_green_crossing` |
| `thm-d4-critical-level-percolation` | `External.PlanarRSW` | rectangle extension of the Gaussian far field, cited at `sandpile.tex:3987` via Theorem `thm:d4-ball-green-crossing` | hypothesis, proved: `Sandpile.External.planarRSW_holds`; discharged by `Sandpile.d4_critical_level_percolation` |
| `thm-d4-critical-level-percolation` | `External.LSSDomination` | Liggett-Schonmann-Stacey Corollary 1.4, cited at `sandpile.tex:3987` | hypothesis, proved: `Sandpile.External.lssDomination`; discharged by `Sandpile.d4_critical_level_percolation` |
| `thm-main-critical-level-percolation` | `External.PlanarRSW` | the `d = 4` branch, through `thm:d4-critical-level-percolation`, whose proof cites the rectangle extension of the Gaussian far field at `sandpile.tex:3987` | hypothesis, proved: `Sandpile.External.planarRSW_holds` |
| `thm-main-critical-level-percolation` | `External.LSSDomination` | the `d = 2,3` and `d = 4` branches, through `thm:d23-critical-level-percolation` and `thm:d4-critical-level-percolation`, whose proofs cite Liggett-Schonmann-Stacey Corollary 1.4 at `sandpile.tex:2589` and `sandpile.tex:3987` | hypothesis |
| `thm-main-critical-level-percolation` | `External.ExteriorBoundaryConnected` | the `d ≥ 5` branch, through `thm:dgt4-nontriviality`, whose proof cites Timar Theorem 3 at `sandpile.tex:6595` | hypothesis |
| `thm-dgt4-diffusive-membrane` | `External.HeatKernelBounds`, `External.GreenBoundsHigh`, `External.LocalCLT`, `External.ContinuumBesovTightness` | the same four, reached through `prop:weighted-membrane-limit`, which the proof at `sandpile.tex:4634-4686` applies with the weight `(1-r/T)^κ` | hypothesis: `ContinuumBesovTightness` (proved: `Sandpile.External.continuumBesovTightness_holds`); proved here: `HeatKernelBounds` by `Sandpile.External.heatKernelBounds`, `GreenBoundsHigh` by `Sandpile.External.greenBoundsHigh`, `LocalCLT` by `Sandpile.External.localCLT` |
| `prop-weighted-membrane-limit` | `External.HeatKernelBounds`, `External.GreenBoundsHigh`, `External.LocalCLT`, `External.ContinuumBesovTightness` | `eq:rw-gaussian-upper`, `eq:dgt4-intersection-first-moment`, `eq:lclt-parity`; and the Besov tightness criterion through `lem:sobolev-tightness`, which the tightness half of the proof applies | hypothesis: `ContinuumBesovTightness` (proved: `Sandpile.External.continuumBesovTightness_holds`); proved here: `HeatKernelBounds` by `Sandpile.External.heatKernelBounds`, `GreenBoundsHigh` by `Sandpile.External.greenBoundsHigh`, `LocalCLT` by `Sandpile.External.localCLT` |
| `thm-dgt4-height-lower` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail`, `eq:dgt4-green-l2` | proved: `Sandpile.External.greenBoundsHigh` |
| `lem-dgt4-localization` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail` | proved: `Sandpile.External.greenBoundsHigh` |
| `lem-dgt4-origin-frozen` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail` | proved: `Sandpile.External.greenBoundsHigh` |
| `lem-dgt4-smoothed-odometer-tail` | `External.GreenBoundsHigh` | `eq:dgt4-tail-kernel` | proved: `Sandpile.External.greenBoundsHigh` |
| `lem-dgt4-path-survival` | `External.GreenBoundsHigh` | `eq:dgt4-intersection-first-moment` | proved: `Sandpile.External.greenBoundsHigh` |
| `lem-dgt4-path-survival` | `External.NormalComparison` | Li and Shao Corollary 2.1, cited at `sandpile.tex:5507` for Step 1 of the proof in the Gaussian branch | hypothesis, proved: `Sandpile.External.normalComparison` |
| `lem-dgt4-linearization-from-survival` | `External.GreenBoundsHigh` | `eq:dgt4-intersection-first-moment`, whose walk form is proved from it | proved: `Sandpile.External.greenBoundsHigh` |
| `lem-dgt4-linearization-from-survival` | `External.IntersectionSecondMoment` | `eq:dgt4-intersection-second-moment`, cited from Lawler at `sandpile.tex:1324-1336` and used through `eq:dgt4-tested-intersection-moments` | proved: `Sandpile.External.intersectionSecondMoment` |
| `lem-dgt4-linearization-from-survival` | `External.ContinuumBesovTightness` | the Besov tightness criterion through `lem:sobolev-tightness`, which the `H^{-s}_loc` clause of the proof applies at `sandpile.tex:5845-5849` | hypothesis, proved: `Sandpile.External.continuumBesovTightness_holds` |
| `lem-dgt4-linearization-from-survival` | `External.RellichKondrachovNegSobolev` | the compact embedding of the Sobolev scale, cited implicitly in the `H^{-s}_loc` clause of the lemma, `sandpile.tex:5642-5687` | hypothesis, proved: `Sandpile.External.rellichKondrachovNegSobolev_holds` |
| `prop-dgt4-linearization` | `External.GreenBoundsHigh`, `External.NormalComparison`, `External.IntersectionSecondMoment`, `External.ContinuumBesovTightness` | the four cited results the proof at `sandpile.tex:5848-5859` reaches through `lem:dgt4-path-survival` and `lem:dgt4-linearization-from-survival`, which it applies to the time weights `(1-j/(R^2T))^k` | hypothesis: `NormalComparison` (proved: `Sandpile.External.normalComparison`), `ContinuumBesovTightness` (proved: `Sandpile.External.continuumBesovTightness_holds`); proved here: `GreenBoundsHigh` by `Sandpile.External.greenBoundsHigh`, `IntersectionSecondMoment` by `Sandpile.External.intersectionSecondMoment` |
| `prop-dgt4-linearization` | `External.GaussianLipschitzConcentration` | Gaussian concentration for a Lipschitz functional, cited at `sandpile.tex:5300-5305` | hypothesis, proved: `Sandpile.External.gaussianLipschitzConcentration` |
| `prop-dgt4-contact-asymptotics` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail`, `eq:dgt4-green-l2`, `eq:dgt4-tail-kernel`, `eq:dgt4-intersection-first-moment` | proved: `Sandpile.External.greenBoundsHigh` |
| `prop-dgt4-contact-asymptotics` | `External.GaussianLipschitzConcentration` | Gaussian concentration for the Lipschitz functional `\Theta_n` of Step 4 of case (a), cited at `sandpile.tex:5262-5266` | hypothesis, proved: `Sandpile.External.gaussianLipschitzConcentration` |
| `thm-dgt4-diffusive-membrane` | `External.GaussianLipschitzConcentration` | the same, through the theorem's second conjunct `prop:dgt4-contact-asymptotics` | hypothesis, proved: `Sandpile.External.gaussianLipschitzConcentration` |
| `thm-dgt4-diffusive-membrane` | `External.NormalComparison` | Li and Shao Corollary 2.1, cited at `sandpile.tex:5536-5543` | hypothesis, proved: `Sandpile.External.normalComparison` |
| `lem-d4-exit-average-concentration` | `External.BallGreenBounds` | `eq:d4ball-point` | proved: `Sandpile.External.ballGreenBounds` |
| `thm-d4-ball-green-crossing` | `External.BallGreenBounds` | `eq:d4ball-square`, `eq:d4ball-near`, `eq:d4ball-far-cube`, `eq:d4ball-shift` | proved: `Sandpile.External.ballGreenBounds` |
| `thm-d4-critical-level-percolation` | `External.BallGreenBounds` | `eq:d4ball-time-tail` | proved: `Sandpile.External.ballGreenBounds` |
| `lem-d4-double-heat-kernel` | `External.LocalCLT`, `External.PairedLocalCLTFour` | `eq:lclt-parity` and its quantitative paired remainder from Lawler–Limic Theorem 2.1.3, Eq. (2.8), used in `sandpile.tex:1171-1172` | hypothesis: `PairedLocalCLTFour` (the proposition is proved here as `Sandpile.External.pairedLocalCLTFour`); proved here: `LocalCLT` by `Sandpile.External.localCLT` |
| `thm-main-explosion-i-a` | `External.LocalCLT` | Lawler–Limic Theorem 2.1.3, Eq. (2.8), cited at `sandpile.tex:1145-1161`, through the parabolic scaling limit `thm:main-explosion`(i)(b). | proved: `Sandpile.External.localCLT` |
| `thm-main-explosion-i-a` | `External.ContinuumStoppingStability` | reached through `cor:dlt4-mean-asymptotic` and `thm:main-explosion`(i)(b), which the proof applies at `T = 1`; the paper's own reduction is `sandpile.tex:299`, "Part (i)(a) is Corollary~\ref{cor:dlt4-mean-asymptotic}". The input is taken at the universe of the realization spaces the statement builds for itself | hypothesis, proved: `Sandpile.External.continuumStoppingStability_holds`; discharged by `Sandpile.mean_growth_le_three_proved` |
| `thm-main-explosion-i-a` | `External.VarianceScale` | reached through `prop:continuum-value-selfsimilar` (`sandpile.tex:1961-1980`), whose uniform exponential moment is the input the corollary's sentence names at `sandpile.tex:2030-2032` | proved: `Sandpile.External.varianceScale` |
| `thm-main-explosion-i-a` | `External.ContinuumOptimalStopping` | Peskir and Shiryaev Theorem 2.2, cited at `sandpile.tex:1099`, reached through `prop:continuum-value-selfsimilar`. The statement names no probability space, so the hypothesis is carried for every space carrying a family of Brownian motions with continuous paths and measurable time slices, which is the form the cited theorem has | hypothesis, proved: `Sandpile.External.continuumOptimalStopping_holds`; not used by `Sandpile.mean_growth_le_three_proved` |
| `prop-dlt4-heat-potential-invariance` | `External.LocalCLT` | `eq:lclt-parity` | proved: `Sandpile.External.localCLT` |
| `thm-main-explosion-ii-c` | `External.ContinuumBesovTightness` | the Besov tightness criterion, reached through `prop:d4-diffusive-tightness` and `lem:sobolev-tightness`, which the paper cites at `sandpile.tex:1676-1680`; part (ii)(c) is those two propositions by `sandpile.tex:302-304` | hypothesis, proved: `Sandpile.External.continuumBesovTightness_holds` |
| `thm-main-explosion-iii-c` | `External.LocalCLT`, `External.ContinuumBesovTightness` | the same two that `thm:dgt4-diffusive-membrane` carries; part (iii)(c) is that theorem by `sandpile.tex:307-308` | hypothesis: `ContinuumBesovTightness` (proved: `Sandpile.External.continuumBesovTightness_holds`); proved here: `LocalCLT` by `Sandpile.External.localCLT` |
| `thm-main-explosion-iii-c` | `External.GaussianLipschitzConcentration`, `External.NormalComparison` | the same that `thm:dgt4-diffusive-membrane` carries; part (iii)(c) is that theorem by `sandpile.tex:307-308` | hypothesis: `GaussianLipschitzConcentration` (proved: `Sandpile.External.gaussianLipschitzConcentration`), `NormalComparison` (proved: `Sandpile.External.normalComparison`) |
| `thm-main-explosion-iii-d` | `External.LocalCLT`, `External.ContinuumBesovTightness` | the local central limit theorem that `thm:dgt4-many-limits` carries, and the Besov criterion through `lem:sobolev-tightness` for the tightness clause; part (iii)(d) is that theorem by `sandpile.tex:308-309` | hypothesis: `ContinuumBesovTightness` (proved: `Sandpile.External.continuumBesovTightness_holds`); proved here: `LocalCLT` by `Sandpile.External.localCLT` |
| `thm-main-nontriviality` | `External.BallGreenBounds` | `eq:d4ball-time-tail`, reached through `thm:main-critical-level-percolation`, from which Theorem 1.1 is deduced at `sandpile.tex:317-342` | proved: `Sandpile.External.ballGreenBounds` |
| `thm-main-nontriviality` | `External.PlanarRSW`, `External.LSSDomination`, `External.ExteriorBoundaryConnected`, `External.ContinuumRSW`, `External.PittGaussianFKG`, `External.BallOccupationDensity`, `External.CubeStoppingStability` | the seven inputs that `thm-main-critical-level-percolation` carries, through which Theorem 1.1 is deduced at `sandpile.tex:317-342` | hypothesis: `PlanarRSW` (proved: `Sandpile.External.planarRSW_holds`), `LSSDomination`, `ExteriorBoundaryConnected`, `ContinuumRSW` (proved: `Sandpile.External.continuumRSW_holds`), `PittGaussianFKG` (proved: `Sandpile.External.pittGaussianFKG`), `BallOccupationDensity` (proved: `Sandpile.External.ballOccupationDensity_holds`), `CubeStoppingStability` (proved: `Sandpile.External.cubeStoppingStability_holds`) |
| `thm-critical-toppling` | `External.VarianceScale`, `External.MultivariateBerryEsseen` | `eq:Qt-table`, `eq:corr-bound`; the multivariate Berry-Esseen comparison of `sandpile.tex:1770-1782` | hypothesis: `MultivariateBerryEsseen`; proved here: `VarianceScale` by `Sandpile.External.varianceScale` |
| `thm-critical-toppling-d4` | `External.VarianceScale` | `eq:Qt-table`, `eq:d4-full-window-bounds` | proved: `Sandpile.External.varianceScale` |
| `prop-continuum-value-selfsimilar` | `External.VarianceScale` | `eq:Qt-table` | proved: `Sandpile.External.varianceScale` |
| `prop-continuum-value-selfsimilar` | `External.LocalCLT` | Lawler–Limic Theorem 2.1.3, Eq. (2.8), cited at `sandpile.tex:1145-1161`, through the parabolic scaling limit `thm:main-explosion`(i)(b). | proved: `Sandpile.External.localCLT` |
| `prop-continuum-value-selfsimilar` | `External.ContinuumStoppingStability` | Coquet–Toldo Theorem 3 and Corollary 4, through the parabolic scaling limit `thm:main-explosion`(i)(b), used at `sandpile.tex:1995-1997`. The input is taken at the Brownian realization space’s universe, and the motion carries continuous paths and strongly measurable evaluations. | hypothesis, proved: `Sandpile.External.continuumStoppingStability_holds`; discharged by `Sandpile.continuum_value_self_similar_proved` |
| `prop-continuum-value-selfsimilar` | `External.ContinuumOptimalStopping` | Peskir and Shiryaev Theorem 2.2, cited at `sandpile.tex:1099` | hypothesis, proved: `Sandpile.External.continuumOptimalStopping_holds`; not used by `Sandpile.continuum_value_self_similar_proved` |
| `prop-d4-pointwise-linearization` | `External.VarianceScale` | `eq:d4-window-l2`, `eq:d4-window-linfty` | proved: `Sandpile.External.varianceScale` |
| `lem-d4-difference-tail` | `External.VarianceScale` | `eq:d4-full-window-bounds` | proved: `Sandpile.External.varianceScale` |
| `cor-critical-mean-one` | `External.VarianceScale`, `External.MultivariateBerryEsseen` | `eq:Qt-table`, `eq:corr-bound`; the multivariate Berry-Esseen comparison of `sandpile.tex:1770-1782` | hypothesis: `MultivariateBerryEsseen`; proved here: `VarianceScale` by `Sandpile.External.varianceScale` |
| `prop-d4-one-point-gaussian` | `External.VarianceScale`, `External.PairedLocalCLTFour` | `eq:d4-window-l2`, `eq:d4-window-linfty`; Lawler–Limic Theorem 2.1.3 cited at `sandpile.tex:3250-3256` | proved here: `VarianceScale` by `Sandpile.External.varianceScale`, `PairedLocalCLTFour` by `Sandpile.External.pairedLocalCLTFour` |
| `thm-main-explosion-ii-b` | `External.PairedLocalCLTFour` | Lawler–Limic Theorem 2.1.3 through `prop:d4-one-point-gaussian`, `sandpile.tex:3250-3256` | proved: `Sandpile.External.pairedLocalCLTFour` |
| `prop-d4-superdiffusive-limit` | `External.VarianceScale` as well | `eq:d4-full-window-bounds`, `eq:d4-window-l2`, `eq:d4-window-linfty` | proved: `Sandpile.External.varianceScale` |
| `prop-d4-superdiffusive-limit` | `External.MembraneScalingLimitFour` as well | Step 1, `sandpile.tex:3378`, citing Cipriani-Hazra-Ruszel Theorem 2 and Cipriani-Dan-Hazra Theorem 3.11 for the convergence of the discrete membrane field; the truncation hypothesis it carries is the paper's own new point and is proved here | hypothesis, proved: `Sandpile.External.membraneScalingLimitFour_holds`; discharged by `Sandpile.d4_superdiffusive_limit_of_proved_inputs` |
| `thm-main-explosion-ii-c` | `External.MembraneScalingLimitFour` | the same citation through `prop:d4-superdiffusive-limit` | hypothesis, proved: `Sandpile.External.membraneScalingLimitFour_holds`; discharged by `Sandpile.four_sobolev_of_proved_inputs` |
| `thm-d4-critical-level-percolation` | `External.VarianceScale` as well | `eq:Qt-table`, `eq:d4-full-window-bounds` | proved: `Sandpile.External.varianceScale` |
| `lem-dgt4-stretched-green-scenery-tail` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail`, `eq:dgt4-green-l2` | proved: `Sandpile.External.greenBoundsHigh` |
| `prop-dgt4-height-lower-stretched` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail`, `eq:dgt4-green-l2` | proved: `Sandpile.External.greenBoundsHigh` |
| `thm-dgt4-height-upper-tail` | `External.GreenBoundsHigh` | `eq:dgt4-tail-kernel` | proved: `Sandpile.External.greenBoundsHigh` |
| `thm-main-explosion-iii-a` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail`, `eq:dgt4-green-l2`, through `thm:dgt4-height-lower` | proved: `Sandpile.External.greenBoundsHigh` |
| `thm-main-explosion-iii-b` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail`, `eq:dgt4-green-l2`, `eq:dgt4-tail-kernel`, through `prop:dgt4-height-lower-stretched` and `thm:dgt4-height-upper-tail` | proved: `Sandpile.External.greenBoundsHigh` |
| `lem-dgt4-level-shift-decoupling` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail` | proved: `Sandpile.External.greenBoundsHigh` |
| `lem-dgt4-cascade` | `External.GreenBoundsHigh` | `eq:dgt4-green-tail` | proved: `Sandpile.External.greenBoundsHigh` |
| `thm-dgt4-nontriviality` | `External.GreenBoundsHigh`, `External.ExteriorBoundaryConnected` | `eq:dgt4-green-tail`; Timár Theorem 3 through `lem:dgt4-blocking-to-crossing`, `sandpile.tex:6595` | hypothesis: `ExteriorBoundaryConnected`; proved here: `GreenBoundsHigh` by `Sandpile.External.greenBoundsHigh` |
| `thm-dgt4-many-limits` | `External.GreenBoundsHigh`, `External.LocalCLT` | `eq:dgt4-green-tail`, `eq:dgt4-green-l2`, `eq:dgt4-tail-kernel`, `eq:dgt4-intersection-first-moment`, `eq:dgt4-intersection-second-moment`, `eq:lclt-parity` | proved here: `GreenBoundsHigh` by `Sandpile.External.greenBoundsHigh`, `LocalCLT` by `Sandpile.External.localCLT` |
| `thm-dgt4-many-limits` | `External.ContinuumBesovTightness` | the Besov tightness criterion through `lem:sobolev-tightness`, for the tightness clause | hypothesis, proved: `Sandpile.External.continuumBesovTightness_holds` |
| `thm-main-critical-level-percolation` | `External.BallGreenBounds` | `eq:d4ball-point`, `eq:d4ball-square`, `eq:d4ball-near`, `eq:d4ball-far-cube`, `eq:d4ball-shift`, `eq:d4ball-time-tail` | proved: `Sandpile.External.ballGreenBounds` |
| `thm-main-critical-level-percolation` | `External.GreenBoundsHigh`, `External.VarianceScale` | `eq:dgt4-green-tail`; `eq:Qt-table`, `eq:d4-full-window-bounds` | proved here: `GreenBoundsHigh` by `Sandpile.External.greenBoundsHigh`, `VarianceScale` by `Sandpile.External.varianceScale` |
| `thm-main-critical-level-percolation` | `External.ContinuumRSW`, `External.PittGaussianFKG`, `External.BallOccupationDensity`, `External.CubeStoppingStability` | the `d = 2, 3` branch, through `thm:d23-critical-level-percolation` | hypothesis: `ContinuumRSW` (proved: `Sandpile.External.continuumRSW_holds`), `PittGaussianFKG` (proved: `Sandpile.External.pittGaussianFKG`), `BallOccupationDensity` (proved: `Sandpile.External.ballOccupationDensity_holds`), `CubeStoppingStability` (proved: `Sandpile.External.cubeStoppingStability_holds`) |
| `prop-brownian-os` | `External.ContinuumOptimalStopping` | the finite-horizon optimal-stopping theorem applied to the gain `-h(T-s,B_s)`, Peskir and Shiryaev Theorem 2.2, cited at `sandpile.tex:1099` | hypothesis, proved: `Sandpile.External.continuumOptimalStopping_holds`; discharged by `Sandpile.brownian_optimal_stopping_proved` |
| `lem-sobolev-tightness` | `External.ContinuumBesovTightness` | the tightness criterion of Furlan and Mourrat, Theorem 2.30, at `p = q = 2` with regularity exponent `-β/2` and `α = -s`, together with the identification of `B^{-s,loc}_{2,2}` with `H^{-s}_loc`, cited at `sandpile.tex:1661-1662` and `sandpile.tex:1676-1680` | hypothesis, proved: `Sandpile.External.continuumBesovTightness_holds` |
| `prop-d4-diffusive-tightness` | `External.ContinuumBesovTightness` as well | the same criterion, reached through `lem:sobolev-tightness`, which the proof at `sandpile.tex:3288-3316` applies with `β = 2ε` | hypothesis, proved: `Sandpile.External.continuumBesovTightness_holds` |
| `cor-dlt4-mean-asymptotic` | `External.LocalCLT` | Lawler–Limic Theorem 2.1.3, Eq. (2.8), cited at `sandpile.tex:1145-1161`, through the parabolic scaling limit `thm:main-explosion`(i)(b). | proved: `Sandpile.External.localCLT` |
| `cor-dlt4-mean-asymptotic` | `External.ContinuumStoppingStability` | reached through `thm:main-explosion`(i)(b), which the corollary's proof applies at `T = 1` and at the origin (`sandpile.tex:2030-2032`). The input is taken at the universe of the corollary's own Brownian realization space and beside the path regularity of the motion | hypothesis, proved: `Sandpile.External.continuumStoppingStability_holds`; discharged by `Sandpile.dlt4_mean_asymptotic_proved` |
| `cor-dlt4-mean-asymptotic` | `External.VarianceScale` | reached through `prop:continuum-value-selfsimilar` (`sandpile.tex:1961-1980`), whose uniform exponential moment is the input the corollary's sentence names at `sandpile.tex:2030-2032` | proved: `Sandpile.External.varianceScale` |
| `cor-dlt4-mean-asymptotic` | `External.ContinuumOptimalStopping` | Peskir and Shiryaev Theorem 2.2, cited at `sandpile.tex:1099`, reached through `prop:continuum-value-selfsimilar`; carried at the corollary's own Brownian realization space, exactly as that proposition carries it | hypothesis, proved: `Sandpile.External.continuumOptimalStopping_holds`; not used by `Sandpile.dlt4_mean_asymptotic_proved` |
| `thm-main-explosion-i-b` | `External.LocalCLT` | Lawler–Limic Theorem 2.1.3, Eq. (2.8), cited at `sandpile.tex:1145-1161`, through the heat-potential invariance proposition used in the scaling proof at `sandpile.tex:1877-1879`. | proved: `Sandpile.External.localCLT` |
| `thm-main-explosion-i-b` | `External.ContinuumStoppingStability` | the stability of optimal-stopping values under uniform convergence of bounded rewards, together with the invariance principle for the stopped walk, Coquet and Toldo Theorem 3 and Corollary 4, cited at `sandpile.tex:1900-1907` and announced at `sandpile.tex:649`. The input is taken at the universe of the statement's own Brownian realization space, and the motion carries the path regularity of `lem:brownian-ball-localization` | hypothesis, proved: `Sandpile.External.continuumStoppingStability_holds`; discharged by `Sandpile.brownian_scaling_limit_proved` |
| `rem-dlt4-killed-scaling` | `External.ContinuumStoppingStability`, `External.CubeStoppingStability`, `External.LocalCLT` | Coquet–Toldo stopping stability and its killed form, `sandpile.tex:1900-1907` and `sandpile.tex:1929-1931`; the parity local central limit theorem `eq:lclt-parity` through `prop:dlt4-heat-potential-invariance`. The stopping stability is taken at the universe of the statement's two realization spaces | hypothesis: `ContinuumStoppingStability` (proved: `Sandpile.External.continuumStoppingStability_holds`), `CubeStoppingStability` (proved: `Sandpile.External.cubeStoppingStability_holds`); proved here: `LocalCLT` by `Sandpile.External.localCLT` |
| `thm-d23-critical-level-percolation` | `External.LSSDomination` | Liggett-Schonmann-Stacey Corollary 1.4, cited at `sandpile.tex:2589` | hypothesis |
| `thm-d23-critical-level-percolation` | `External.ContinuumRSW`, `External.PittGaussianFKG`, `External.BallOccupationDensity` | the three inputs that `thm-limiting-odometer-crossing` carries | hypothesis: `ContinuumRSW` (proved: `Sandpile.External.continuumRSW_holds`), `PittGaussianFKG` (proved: `Sandpile.External.pittGaussianFKG`), `BallOccupationDensity` (proved: `Sandpile.External.ballOccupationDensity_holds`) |
| `thm-d23-critical-level-percolation` | `External.CubeStoppingStability` | the killed form of the stopping stability, which `rem-dlt4-killed-scaling` carries as well | hypothesis, proved: `Sandpile.External.cubeStoppingStability_holds` |
| `lem-brownian-ball-localization` | `External.BrownianExitStep` | the strong Markov property of Brownian motion at the exit time of the ball, `sandpile.tex:1648-1686`; Mörters and Peres, *Brownian Motion*, Theorem 2.16 | hypothesis, proved: `Sandpile.External.brownianExitStep_holds` |

`thm-critical-toppling` and the corollary that follows it are the nodes whose
paper proof cites a work directly rather than through a display of
`ssec:green-estimates`.  The cited work is Raic's multivariate Berry-Esseen
theorem, and `Sandpile/External/BerryEsseen.lean` states it in the form the
proof applies, namely after the standardization by `\Sigma^{-1/2}` that the
paper performs: the comparison is between the law of the linear forms
`Y_j = \sum_i a_i(j)\xi_i` of an i.i.d. field and the centred Gaussian with the
covariance of those forms, on an orthant, with a constant depending on the third
moment ratio and on the conditioning of the covariance matrix.  The index set is
the finite set of coordinates the application reads, as in
`lem:weighted-exp-conc`; the paper's sum over `\Z^d` is finitely supported
because `g_{n_j}(0,\cdot)` is.

The matrix that `Sandpile.External.MultivariateBerryEsseen` feeds to
`multivariateGaussian` is never an arbitrary matrix: it is
`Sandpile.External.BerryEsseen.gram ν a`, which is `Var(ν)` times the Gram
matrix of the coefficient family, hence symmetric with a quadratic form that is
a nonnegative multiple of a sum of squares.  That is
`Sandpile.External.BerryEsseen.gram_posSemidef`, proved in
`Sandpile/Support/Gram.lean`, and it is why the statement needs no
positive-semidefiniteness hypothesis of its own: a comparison of Gaussian laws
that is false for a non-symmetric matrix is never invoked at one.

Twelve of the rows come from the citation graph of the paper, extracted and
closed transitively: every `\ref` inside every `\begin{proof}`, iterated until
the chain either terminates or reaches a display of `ssec:green-estimates`.
Three of the twelve also reach `eq:rw-gaussian-upper` or `eq:rw-max-displacement`,
and they are not listed against `External.HeatKernelBounds` for that reason,
because those two clauses are theorems here (`Sandpile.External.gaussianUpper`,
`Sandpile.External.maxDisplacement`) and a proof reaching them assumes nothing.
`lem-dgt4-stretched-green-scenery-tail` cites `\sum_y G(0,y)^2<\infty` and
`G(0,y)\leq C(1+|y|)^{2-d}` in prose rather than by `\ref`, so the extraction
does not see it; the two are `eq:dgt4-green-l2` and `eq:dgt4-green-tail`, and
the table lists them for it.

The quantitative paired local limit input `External.PairedLocalCLTFour`
records the summable remainder used in `sandpile.tex:1171-1172`. It is the
dimension-four specialization of Lawler–Limic Theorem 2.1.3, Eq. (2.8):
`p_n + p_{n+1}` differs from twice the Gaussian density by at most `C/n³`,
uniformly in the sites. The qualitative `External.LocalCLT` limit does not
state that remainder. The elementary paired-sum and logarithmic comparisons
are proved in `Support/DoubleSum.lean` and `Support/ExponentialHarmonic.lean`.

## Where a constant is bound, and why

The paper's constants "depend only on `d`", and in a formal statement that is a
property of quantifier order: a witness bound after a quantity may depend on it.
`tools/check_constants.py` reads every frozen statement for the pattern and is
one of the gates.

`prop:continuum-value-selfsimilar` reads "For every
$T>0$ and every $x\in\R^d$, [the self-similarity].  There is $\theta>0$ such
that [the exponential moments].  In particular, for every $p>0$, [the moment
identity]" (`sandpile.tex:1961-1980`).  The middle sentence stands outside the
scope of `T` and `x`: it speaks only of `𝒰(1,0)` and of `𝒰_R(1,0)`, and `θ` is a
constant of the scenery law alone.  The frozen statement therefore quantifies `T`
and `x` inside the first and third conjuncts, where the paper has them, and the
`∃ θ` conjunct stands between them with no `T` and no `x` in scope
(`prop-continuum-value-selfsimilar`).

Five statements were read against the paper and are correct as they stand; the
reasons are recorded in the checker's own table, since that is where a reader
meets the question.

| node | the quantity | why the constant may depend on it |
|---|---|---|
| `prop-brownian-os` | `x` | the proposition opens "Fix $T>0$ and $x\in\R^d$"; the existentials are a right-continuous modification of the value process and the first time the value vanishes, both built from the path started at `x`, not constants |
| `thm-limiting-odometer-crossing` | `ε` | "For every $\varepsilon>0$, there are $T<\infty$ and $H>0$": the horizon and the height are chosen after the error, and a horizon uniform in the error would be false |
| `lem-finite-scale-extraction` | `ε` | "For every $\varepsilon>0$, there are $c>0$ and rational scales $s_1,\ldots,s_k$": the level and the list of scales are chosen after the error |
| `thm-main-explosion-ii-c` | `s` | "For every $T>0$ and $s>0$, the fields ... are tight in $H^{-s}_{\rm loc}$": the Sobolev exponent is fixed first, and the existential is the tightness threshold, which is per-exponent and per-error by definition |
| `prop-d4-superdiffusive-limit` | `s` | "Then, for every $s>0$": same reading, with the same tightness threshold |

The checker reads only a top-level bracket group as a binder, so a type
ascription such as `(m : ℝ)` inside the body of a hypothesis (as in
`lem-dgt4-path-survival`) is not taken for one.

## Where the stopping value is read as a functional of the field

`prop:continuum-value-selfsimilar` opens "For every $T>0$ and every $x\in\R^d$,
$\mathcal U(T,x)\stackrel d= T^{(4-d)/4}\mathcal U(1,0)$"
(`sandpile.tex:1962-1966`).  The frozen statement asserts that identity not for
`continuumValue` itself but for a measurable version `U` of the value: `U T x` is
measurable and agrees with `continuumValue … T x` almost everywhere, and the
identity of laws is the identity for `U`.

The reason is the paper's own proof.  `continuumValue` is an `sSup` over the
Brownian stopping times of `B x`, one family per starting point, and the proof
at `sandpile.tex:1988-1992` rescales time by `T`, which carries the stopping
times bounded by `T` of the motion started at `x` to the stopping times bounded
by one of `s ↦ T^{-1/2}(B_x(Ts)-x)`.  That rescaled motion is a Brownian motion
started at the origin but is not the member `B 0` of the given family, so an
identity for `continuumValue` itself would relate the two sides' stopping
families in no way at all.  What licenses the descent from the equality in law
of the two FIELDS, which is what white-noise stationarity and Brownian scaling
give, to the equality in law of the two VALUES is that the stopping value is a
measurable functional of the field alone.  That is what `prop:brownian-os` supplies, on the one probability
space the theorem fixes: a measurable, right-continuous value process, with the
optimal time the first entry into the contact set the field determines.  A
measurable version is strictly more than almost-everywhere measurability of
`continuumValue` itself, so the form weakens nothing the paper asserts
(`prop-continuum-value-selfsimilar`).

## Brownian optimal stopping

`External.ContinuumOptimalStopping` is the finite-horizon optimal-stopping theorem of Peskir
and Shiryaev (Theorem 2.2), cited at `sandpile.tex:1099`, for a family of Brownian motions
indexed by the starting point. Following the paper's convention that Brownian motion has
continuous paths, every path of the family is continuous, and every time slice is a strongly
measurable random variable, so that the value process is a process on the given space; the
main theorems that build the family carry both hypotheses (`hBc`, `hBm`). The theorem is
proved by `External.continuumOptimalStopping_holds`, and
`Sandpile.brownian_optimal_stopping_proved` is `prop:brownian-os` without its
optimal-stopping hypothesis.

The supporting results prove that the raw and augmented values agree
(`Support.snellValue_eq_sSup_usualAugmentation`), that the value does not depend on the
Brownian realization (`Support.snellValue_eq_of_isBrownian`), and that it is jointly
continuous in time and starting point (`Support.continuousOn_brownian_snellValue`).
`Support.exists_adapted_brownian_value_process` constructs a continuous adapted value
process with an integrable path bound and a least raw contact time.
`Support.brownian_stopped_value_expectation_bound` proves the stopped expectation bound
for every bounded raw stop, and `Support.brownian_first_contact_stopped_martingale`
proves the martingale property through first contact. The first contact attains the value
and is minimal among optimal stops.

The proof departs from the cited source in three places.

- *Markovian superharmonicity.* The paper cites the continuous-time Snell-envelope theorem.
  The proof here uses Brownian restart and superharmonicity in the Markovian setting, as in
  Peskir and Shiryaev, Chapter I, Section 2.2. Superharmonicity itself follows by selecting
  finitely many near-optimal continuations on compact sets, using Brownian restart and
  controlling the tails; dyadic stopping-time approximation extends the bound to arbitrary
  bounded stops.
- *Contact optimality from near-optimal gaps.* Choose near-optimal bounded stops. Their
  expected nonnegative value-minus-reward gaps converge to zero, so the probability that such
  a stop precedes the first ε-contact tends to zero. The stopped supermartingale comparison
  and the integrable path envelope then show that the expected value at ε-contact equals the
  initial value. Continuity and domination pass this equality to first contact. The stopped
  martingale follows from equal expectations.
- *Raw and augmented filtrations.* The paper's stopping times are those of the completed
  natural filtration of the motion (`sandpile.tex:973-974`); the statements here use the raw
  natural filtration (`Continuum.IsBrownianStopping`). For a gain of polynomial growth the
  value is the same over the stopping times of the raw filtration and of its usual
  augmentation (`Support.snellValue_eq_sSup_usualAugmentation`), and the first contact time
  is a stopping time of the raw filtration.

The self-similarity proof does not use its optimal-stopping hypothesis. The successors
`Support.continuum_value_self_similar_without_optimal_stopping`,
`Support.dlt4_mean_asymptotic_without_optimal_stopping`,
`Support.mean_variance_limit_at_origin_without_optimal_stopping`,
`Support.mean_growth_le_three_without_optimal_stopping`,
`Support.dlt4_mean_asymptotic_from_stability`, and
`Sandpile.mean_growth_le_three_from_stability` establish the corresponding conclusions
without it, retaining continuum stopping stability. With
`Sandpile.External.continuumStoppingStability_holds` they become
`Sandpile.continuum_value_self_similar_proved`, `Sandpile.dlt4_mean_asymptotic_proved` and
`Sandpile.mean_growth_le_three_proved`, which take no hypothesis. The description of
`prop:continuum-value-selfsimilar` above records the frozen declaration and its intended
argument; the successor uses the parabolic scaling limit directly.

## Cube-killed stopping stability

`External.CubeStoppingStability` is proved by `External.cubeStoppingStability_holds`. The
paper cites Coquet and Toldo, Theorem 3 and Corollary 4, applied to the walk killed on
leaving the lattice box and to the motion killed on leaving the cube. The proof follows
their argument with the following additions.

The lower bound, Brownian value at most lattice value plus `ε`, couples the diffusively
rescaled walk with the Brownian motion so that the paths and the cube exit clocks converge
almost surely, approximates a Brownian stopping rule by finite rules clipped at the exit
clock, and transfers them to the walk. The upper bound passes to weak limits of the joint
laws of the walk and a near-optimal lattice stopping clock. The cube constraint survives the
limit because it is a closed condition on the stopped path, and the limiting clock is a
randomized stop whose future increments are independent of it, so its reward is at most the
Brownian cube value. This bounds the lattice values by the cube value over stopping times
whose stopping events are measurable up to null sets.

The frozen statement uses the raw natural filtration of a Brownian motion whose paths are
continuous only almost surely, a point the paper and the cited source do not discuss. The
two values agree because the open-cube exit truncated at the horizon agrees almost surely
with a raw stopping time, `Stopping.rawExitClock`. That clock reads the path only at rational
times strictly before the current time: the gap is the infimum of the distances from those
positions to the complement of the cube, and the clock is the first zero of the gap when the
infimum of its zero set is attained, and the horizon otherwise. Its stopping events are
countable combinations of gap conditions (`Stopping.isBrownianStopping_rawExitClock`), and
on a continuous path it is the truncated exit time (`Stopping.rawExitClock_eq_of_continuous`).

`Sandpile.dlt4_killed_scaling_proved` is `rem:dlt4-killed-scaling` without hypotheses.
`Sandpile.percolation_below_criticality_of_planar_rsw_proved` and
`Sandpile.critical_level_percolation_of_planar_rsw_proved` are Theorems 1.1 and 1.2 with the
planar RSW input as their only hypothesis, and
`Sandpile.d23_critical_level_percolation_of_continuum_rsw` is
`thm:d23-critical-level-percolation` with the continuum RSW input as its only hypothesis.
With `Sandpile.External.planarRSW_holds` and `Sandpile.External.continuumRSW_holds`,
`Sandpile.percolation_below_criticality_proved`, `Sandpile.critical_level_percolation_proved`
and `Sandpile.d23_critical_level_percolation_proved` hold without hypotheses.

## Four-dimensional membrane input and cited scope

The cited Cipriani–Hazra–Ruszel Theorem 2 treats a torus model, and
Cipriani–Dan–Hazra Theorem 3.11 treats a clamped finite-domain model. Neither
states the whole-space ω-representative scaling or the uniform negative Sobolev
norm bound for every positive order in `MembraneScalingLimitFour`. This is an
allowed deviation from the cited results, proved here by an additional argument.

For scalar convergence, Fourier analysis gives convergence of the paired Green
coefficients and their ℓ² norms, and a weighted independent-variable central
limit theorem applies because the largest coefficient tends to zero. The stated
coefficient-defect condition transfers the limit to the finite-time field. For
the norm bound, a uniform logarithmic covariance estimate for the centered
whole-space field gives local power bounds of arbitrarily small positive order;
a Fourier negative Sobolev energy estimate and Markov's inequality then give
the bound uniformly in time and scale. The resulting theorem is
`Sandpile.External.membraneScalingLimitFour_holds`.

## Continuum stopping stability and the cited source

`External.ContinuumStoppingStability` is proved as frozen by
`Sandpile.External.continuumStoppingStability_holds` (`Sandpile/External/Stopping/`). The paper
cites Coquet and Toldo, Theorem 3 and Corollary 4 (arXiv:math/0504318v2), at
`sandpile.tex:1900-1907`. The cited results do not yield the frozen conclusion from its
premises. They are stated for real-valued processes and assume convergence in probability,
the Aldous condition and inclusion or convergence of the filtrations. Here the walks and the
Brownian family live on different spaces, so only convergence in law is available, and the
Brownian paths are continuous only almost surely. The paper's
sentence asserts convergence uniformly in the horizon and the starting point and gives no
argument for the uniformity; the frozen conclusion is uniform over `[T₀, T₁] × K`, for
rewards `G'_R` that need be neither measurable nor continuous. The proof here assumes no
filtration hypothesis.

- *Invariance principle.* The diffusively rescaled interpolated walk converges in law on
  continuous path space to Brownian motion for convergent rescaled starts, by a central limit
  theorem for disjoint increment blocks and a Gaussian modulus estimate.
- *Lower bound.* A Skorokhod coupling makes the centred walks converge to Brownian paths
  almost surely and uniformly. A Brownian stopping time is approximated by finitely valued
  natural rules, and each decision event by conditional predictions in the walk filtrations,
  as in Coquet and Toldo, Section 2.2. The predictions use the step walk, constant between
  lattice times, because the linear interpolation reveals the next increment and is not
  adapted to the walk. The rules are then rounded to lattice stopping times at the cost of the
  temporal modulus of the reward.
- *Upper bound.* Near-optimal lattice stopping times, encoded as clocks in `[0, 1]`, have
  joint path-clock laws with weakly convergent subsequences. When a lattice time lies strictly
  between `t` and `u`, the increments after `u` depend on steps disjoint from those that
  determine the path stopped at `t` and the clock clipped at `t`, so they are independent of
  both. The independence passes to the weak limit, and letting `u` decrease to `t` closes the
  gap. The limiting conditional clock law is therefore adapted, and its quantile at an
  independent uniform parameter realizes the limit as a randomized stopping time of the
  right-continuous Brownian filtration. For continuous paths neither the randomization nor the
  right continuation raises the value, and bounded continuous rewards converge along the
  subsequence.
- *Uniformity.* Both bounds are proved along sequences of converging starts and horizons and
  then made uniform over `[T₀, T₁] × K` by compactness, using the joint continuity of the
  Brownian value in the start and the horizon. The value depends only on the law of a
  continuous version of the Brownian family, which handles exceptional paths. The
  approximation of `G` by `G'_R` is applied to the lattice values directly, so `G'_R` needs no
  regularity.

## Planar RSW and the cited source

`External.PlanarRSW` is proved as frozen by `Sandpile.External.planarRSW_holds`
(`Sandpile/External/RSW/`), following Köhler-Schindler and Tassion, arXiv:2011.04618v1, the
only arXiv version (published in Duke Math. J. 172 (2023)). The proof runs on bond percolation
of `ℤ²` and its dual. The following steps are not in the source as written and are proved
here.

- *Site to bond.* Comment 1 asserts the site case without an argument. A site configuration
  gives the bond configuration in which `{u, v}` is open when `u` and `v` are both open. This
  map is measurable, increasing and commutes with the lattice symmetries, so symmetry and
  positive association pass to the bond law. A site crossing gives a bond crossing, and every
  vertex of a nonempty bond crossing is an open site, so the rectangle events agree.
- *Dual boundaries.* The source writes `C(m, n) = 1 − C*(n, m)` with dual paths on
  `(ℤ + ½)²`, whose endpoints cannot lie on the integral boundary lines. Exact duality here
  pairs rectangles whose sides differ by one, as in
  `P[C(2m+1, 16m−1)] + P*[C(16m, 2m)] = 1`, and the unit shifts are carried through every
  estimate.
- *Rounding and scales.* The source takes `αn` integral and dismisses small scales as
  rounding, while translations such as `2βn` need not be integral. The induction here runs at
  the scales `1536 · 4^j`, at which every bridge, wall and quasi-crossing is integral. The
  initial scale is made good by a horizontal midline of `L` edges, giving `b ≥ p^L` and
  `b* ≥ (1 − p)^L`, in place of the source's scale one. Bounded scales are handled through a
  finite box, in which every crossing has an open site, and association. A scale
  `4^j ≤ n < 4^(j+1)` is reached by inclusion of crossing events.
- *Zero denominators.* The cascade divides by `q(ℓ, k)` and by `√b(n)`, which may vanish. The
  proof uses the undivided inequality `P(E) q(ℓ, k) ≤ 1 − (1 − b(ℓ))²` and treats the
  endpoint cases separately.
- *Composition.* The inequality `f_{2i} ≤ f_i ∘ f_i` is asserted for real exponents without
  proof. It is proved for the integer exponents `a = 2000^i` that are used, from an `a × a`
  array of independent Bernoulli(`t`) entries: an all-open column gives an open entry in
  every row, so `1 − (1 − t^a)^a ≤ (1 − (1 − t)^a)^a`.
- *Gluing bridges.* Consecutive bridges need not intersect when their bottom endpoint
  intervals are nested. The intervals of distinct open components are disjoint or nested,
  since alternating endpoints force an intersection, so a maximal one spans the target.
- *Corridor and adjacent-scale arguments.* Where the source passes from the absence of a
  smaller path to a continuous curve avoiding the larger one, the proof uses the untrimmed
  wired dual cut on the refined lattice. It avoids the open path and meets both attached
  walls, and with the wall links it forms a crossing that the path must meet
  (`kstUnorientedCorridorIntersects` and `kstAdjacentSixEvent_subset_quasi`).

`Sandpile.d4_ball_green_crossing` and `Sandpile.d4_critical_level_percolation` are the
certified statements of `thm:d4-ball-green-crossing` and `thm:d4-critical-level-percolation`
with the planar comparison, and for the latter LSS domination, supplied.

## Cited inputs proved here

A cited result that this repository proves keeps its `Prop`, so that no frozen
statement depends on whether it is proved, and has a theorem beside it.  The
theorems are in `Sandpile/External/*Proved.lean`, from the shared library
Lattice-Probability.

| the `Prop` and clause | the theorem that proves it |
|---|---|
| `External.OptimalStopping` | `Sandpile.External.optimalStopping` |
| `External.HeatKernelBounds`, first clause, the Gaussian upper bound | `Sandpile.External.gaussianUpper` |
| `External.HeatKernelBounds`, second clause, the total-variation gradient | `Sandpile.exists_heatKernel_tv_gradient` |
| `External.HeatKernelBounds`, third clause, the maximal displacement | `Sandpile.External.maxDisplacement` |
| `External.HeatKernelBounds`, all three clauses | `Sandpile.External.heatKernelBounds` |
| `External.VarianceScale`, all three clauses | `Sandpile.External.varianceScale` |
| `External.GreenBoundsHigh`, all five displays | `Sandpile.External.greenBoundsHigh` |
| `External.LocalCLT`, the parity local central limit theorem | `Sandpile.External.localCLT` |
| `External.PairedLocalCLTFour`, the paired dimension-four form | `Sandpile.External.pairedLocalCLTFour` |
| `External.BallGreenBounds`, the ball-killed Green bounds | `Sandpile.External.ballGreenBounds` |
| `External.IntersectionSecondMoment` | `Sandpile.External.intersectionSecondMoment` |
| `External.Pinsker` | `Sandpile.External.pinsker` |
| `External.GaussianLawDeterminedByCovariance` | `Sandpile.External.gaussianLawDeterminedByCovariance` |
| `External.PittGaussianFKG` | `Sandpile.External.pittGaussianFKG` |
| `External.GaussianLipschitzConcentration` | `Sandpile.External.gaussianLipschitzConcentration` |
| `External.BrownianExitStep`, the strong Markov step at the exit time of a ball | `Sandpile.External.brownianExitStep_holds` |
| `External.BallOccupationDensity`, the occupation density of Brownian motion killed on exiting a ball | `Sandpile.External.ballOccupationDensity_holds` |
| `External.RellichKondrachovNegSobolev`, the Rellich-Kondrachov compact embedding of the Sobolev scale on a bounded domain | `Sandpile.External.rellichKondrachovNegSobolev_holds` |
| `External.ContinuumBesovTightness`, the Besov tightness criterion of Furlan and Mourrat in its covariance form | `Sandpile.External.continuumBesovTightness_holds` |
| `External.ContinuumStoppingStability`, the stability of optimal-stopping values with the invariance principle for the stopped walk | `Sandpile.External.continuumStoppingStability_holds` |
| `External.ContinuumOptimalStopping`, the finite-horizon optimal-stopping theorem for Brownian motion | `Sandpile.External.continuumOptimalStopping_holds` |
| `External.PlanarRSW`, the planar crossing comparison of Köhler-Schindler and Tassion | `Sandpile.External.planarRSW_holds` |
| `External.ContinuumRSW`, the continuum crossing comparison, from the planar one | `Sandpile.External.continuumRSW_holds` |
| `External.CubeStoppingStability`, the stability of cube-killed optimal-stopping values | `Sandpile.External.cubeStoppingStability_holds` |
| the existence of white noise on `ℝ^d`, on which every `IsWhiteNoise` statement is quantified | `Sandpile.Continuum.exists_isWhiteNoise` |
| the existence of Brownian motion on `ℝ^d`, on which every `IsBrownian` statement is quantified | `Sandpile.Continuum.exists_isBrownian` |

Two identifications carry the heat-kernel clauses.  The heat kernel `p_k(x, y)`
depends on its two arguments through their difference, and there it is the
kernel of the walk started at the origin, by the induction of
`Sandpile.External.heatKernel_eq_srwHeat`.  And the bounds proved for the walk
carry the `ℓ¹` norm of the displacement, whereas the paper writes the Euclidean
norm; since the Euclidean norm is at most the `ℓ¹` norm
(`Sandpile.External.latticeDist_le_graphNorm`), the event of the paper's
maximal-displacement bound is contained in the event of the proved one, and the
paper's Gaussian exponent is at most the proved one once `n + 2d ≤ (1 + 2d) n`
is used for `n ≥ 1`.

Two identities that `External.VarianceScale` deliberately does not assume,
because they are the paper's own lines rather than the literature's, are
theorems here too: `Sandpile.variance_membrane` is
`Var(V_t(x)) = Var(ζ(0)) ∑_z g_t(x,z)^2` of `sandpile.tex:1179-1184`, and
`Sandpile.covariance_membrane` is
`Cov(V_m(x), V_n(y)) = Var(ζ(0)) ∑_z g_m(x,z) g_n(y,z)` of
`sandpile.tex:1197-1204`.  Both go through `Sandpile.measurePreserving_pick`,
which reads finitely many distinct sites of the field and carries its law to the
finite product of the one-site law; the variance of a linear functional is then
Mathlib's `variance_sum_pi` and the covariance is polarization.

## Linearization in dimensions five and higher

Proposition 6.9's `Sandpile.Support.dgt4_linearization_l2` supplies the cited inputs
and proves square integrability of the tested error at each scale and convergence to
zero in `L²`. Lemma 6.14's `Sandpile.dgt4_linearization_from_survival_l2` supplies the
cited inputs, square integrability and vanishing probabilities for the measurable
strict negative-Sobolev norm threshold events.

## Frozen surface

<!-- FROZEN-SURFACE-BEGIN (generated by tools/sync_docs.py) -->

| id | Lean | paper | state |
|---|---|---|---|
| `ext-green-bounds-high` | `Sandpile.External.greenBoundsHigh` | external input, Lawler-Limic Theorem 4.3.1 and Lawler Chapter 3, the d at least five estimates of ssec-green-estimates; a cited result, proved unconditionally in this repository from the shared library rather than assumed | PROVED |
| `ext-variance-scale` | `Sandpile.External.varianceScale` | external input, the finite-time variance scale, membrane correlations and window bounds of ssec-green-estimates; a cited result, proved unconditionally in this repository from the shared library rather than assumed | PROVED |
| `lem-reflection-increment` | `Sandpile.Frozen.reflection_increment` | `sandpile.tex:899-905`, `lem-reflection-increment` | PROVED |
| `ext-optimal-stopping` | `Sandpile.External.optimalStopping` | external input, Theorem 3.2 of BPSH, the statement of thm-RW; a cited result, proved unconditionally in this repository from the shared library rather than assumed | PROVED |
| `thm-gaussian-upper-proved` | `Sandpile.External.gaussianUpper` | the cited Gaussian upper bound on the heat kernel, proved from the shared library rather than assumed | PROVED |
| `lem-weighted-exp-conc` | `Sandpile.Frozen.weighted_exp_concentration` | `sandpile.tex:1345-1405`, `lem-weighted-exp-conc` | PROVED |
| `lem-convex-linear-bound` | `Sandpile.Frozen.convex_linear_bound` | `sandpile.tex:1548-1570`, `lem-convex-linear-bound` | PROVED |
| `ext-multivariate-berry-esseen` | `Sandpile.External.MultivariateBerryEsseen` | external input, Raic Theorem 1.1, the multivariate Berry-Esseen comparison used in the proof of thm-critical-toppling | FROZEN |
| `thm-white-noise-exists` | `Sandpile.Continuum.exists_isWhiteNoise` | the existence of white noise on R^d, proved from the shared library rather than assumed | PROVED |
| `thm-brownian-exists` | `Sandpile.Continuum.exists_isBrownian` | the existence of Brownian motion on R^d with generator Delta over 2d, proved from the shared library rather than assumed | PROVED |
| `cor-dgt4-mean-lower` | `Sandpile.Frozen.dgt4_mean_lower` | `sandpile.tex:4326-4341`, `cor-dgt4-mean-lower` | PROVED |
| `cor-d4-logarithmic-mean-lower` | `Sandpile.Frozen.d4_log_mean_lower` | `sandpile.tex:2998-3005`, `cor-d4-logarithmic-mean-lower` | PROVED |
| `lem-d4-finite-range-lower-bound` | `Sandpile.Frozen.d4_finite_range_lower_bound` | `sandpile.tex:3950-3958`, `lem-d4-finite-range-lower-bound` | PROVED |
| `thm-main-explosion-ii-a` | `Sandpile.Frozen.mean_growth_four` | `sandpile.tex:241-244`, `thm:main-explosion` | PROVED |
| `thm-main-explosion-ii-a-first-order` | `Sandpile.Frozen.four_first_order` | `sandpile.tex:245-246`, `thm:main-explosion` | PROVED |
| `lem-d4-soft-bottleneck` | `Sandpile.Frozen.d4_soft_bottleneck` | `sandpile.tex:3478-3500`, `lem-d4-soft-bottleneck` | PROVED |
| `ext-exterior-boundary-connected` | `Sandpile.External.ExteriorBoundaryConnected` | sandpile.tex:6600 (Timar Theorem 3, exterior nearest-neighbor boundary connectivity) | FROZEN |
| `lem-dgt4-blocking-to-crossing` | `Sandpile.Frozen.dgt4_blocking_to_crossing` | `sandpile.tex:6662-6669`, `lem-dgt4-blocking-to-crossing` | PROVED |
| `ext-planar-rsw` | `Sandpile.External.PlanarRSW` | sandpile.tex:2262-2264 (Kohler-Schindler–Tassion Theorem 1 and Comment 1, planar crossing comparison) | FROZEN |
| `ext-lss-domination` | `Sandpile.External.LSSDomination` | sandpile.tex:2589,3992 (LSS Corollary 1.4) | FROZEN |
| `ext-continuum-optimal-stopping` | `Sandpile.External.ContinuumOptimalStopping` | sandpile.tex:1099 (PeskirShiryaev Theorem 2.2, finite-horizon optimal stopping for Brownian motion) | FROZEN |
| `prop-brownian-os` | `Sandpile.Frozen.brownian_optimal_stopping` | `sandpile.tex:1083-1099`, `prop-brownian-os` | SEALED |
| `lem-sobolev-tightness` | `Sandpile.Frozen.sobolev_tightness` | `sandpile.tex:1692-1702`, `lem-sobolev-tightness` | PROVED |
| `lem-dgt4-weighted-last-visits` | `Sandpile.Frozen.dgt4_last_visits` | `sandpile.tex:4831-4847`, `lem-dgt4-weighted-last-visits` | PROVED |
| `ext-normal-comparison` | `Sandpile.External.normalComparison` | sandpile.tex:5536-5543 (LiShao Corollary 2.1 p. 496, normal comparison inequality); a cited result, proved unconditionally in this repository from the shared library rather than assumed | SEALED |
| `ext-continuum-rsw` | `Sandpile.External.ContinuumRSW` | sandpile.tex:2218 (KST Theorem 1 and Comment 1, continuum form on a field over a probability space) | FROZEN |
| `ext-pitt-gaussian-fkg` | `Sandpile.External.pittGaussianFKG` | sandpile.tex:2104 (Pitt Theorem p. 496 Eq. (1), Gaussian FKG); a cited result, proved unconditionally in this repository from the shared library rather than assumed | SEALED |
| `ext-gaussian-law-covariance` | `Sandpile.External.gaussianLawDeterminedByCovariance` | sandpile.tex:2137-2138 (the unit-scale field's invariances, which this classical fact supports, namely that a centred Gaussian field is determined in law by its covariance); a cited result, proved unconditionally in this repository from the shared library rather than assumed | PROVED |
| `ext-pinsker` | `Sandpile.External.pinsker` | sandpile.tex:2390 (Pinsker inequality, total variation against relative entropy); a cited result, proved unconditionally in this repository from the shared library rather than assumed | PROVED |
| `ext-cube-stopping-stability` | `Sandpile.External.CubeStoppingStability` | sandpile.tex:1956-1958 and sandpile.tex:1900-1907 (CoquetToldo Theorem 3 and Corollary 4, stability of killed optimal-stopping values) | FROZEN |
| `ext-gaussian-lipschitz-concentration` | `Sandpile.External.gaussianLipschitzConcentration` | sandpile.tex:5300-5305 (Borell 1975 and Tsirelson-Ibragimov-Sudakov 1976, Gaussian concentration for a Lipschitz functional); a cited result, proved unconditionally in this repository from the shared library rather than assumed | SEALED |
| `ext-membrane-scaling-four` | `Sandpile.External.MembraneScalingLimitFour` | external input, Cipriani-Hazra-Ruszel Theorem 2 and Cipriani-Dan-Hazra Theorem 3.11, the scaling limit of the four-dimensional discrete membrane field cited in Step 1 of prop-d4-superdiffusive-limit | FROZEN |
| `ext-continuum-stopping-stability` | `Sandpile.External.ContinuumStoppingStability` | sandpile.tex:1927-1934 (CoquetToldo Theorem 3 and Corollary 4, stability of optimal-stopping values) | FROZEN |
| `ext-rellich-kondrachov-negsobolev` | `Sandpile.External.rellichKondrachovNegSobolev_holds` | sandpile.tex:5642-5687 (RellichKondrachov compact Sobolev embedding, cited implicitly in the H-s-loc clause of lem:dgt4-linearization-from-survival); a cited result, proved unconditionally in this repository from the shared library rather than assumed | SEALED |
| `ext-ball-occupation-density` | `Sandpile.External.ballOccupationDensity_holds` | sandpile.tex:2108-2121 (the kernel of X_s), sandpile.tex:2538-2549 (stopped occupation and normalization). Mörters–Peres, Brownian Motion, Theorem 3.32 for the occupation identity, Exercise 3.15 for the disk, and the exit correction following Theorem 3.30 with Theorems 3.33 and 3.35(ii) for dimension three | SEALED |
| `lem-recursion` | `Sandpile.Frozen.odometer_recursion` | `sandpile.tex:817-822`, `lem-recursion` | PROVED |
| `lem-finite-scale-extraction` | `Sandpile.Frozen.finite_scale_extraction` | `sandpile.tex:2451-2461`, `lem-finite-scale-extraction` | PROVED |
| `thm-limiting-odometer-crossing` | `Sandpile.Frozen.limiting_odometer_crossing` | sandpile.tex:2542-2557 (thm-limiting-odometer-crossing); the stopping value is evaluated at the continuous heat-potential modification fixed at sandpile.tex:1019-1021, required by the stopped-field comparison at sandpile.tex:2500-2513; ball-field continuity is retained for finite-scale extraction | PROVED |
| `prop-fixed-scale-crossings` | `Sandpile.Frozen.fixed_scale_crossings` | `sandpile.tex:2157-2164`, `prop-fixed-scale-crossings` | PROVED |
| `prop-finite-time-concentration-scale` | `Sandpile.Frozen.finite_time_concentration_scale` | `sandpile.tex:1462-1487`, `prop-finite-time-concentration-scale` | PROVED |
| `ext-heat-kernel-bounds` | `Sandpile.External.heatKernelBounds` | external input, Lawler-Limic Propositions 2.4.1 and 2.4.4 with Hoeffding, the estimates of ssec-green-estimates; a cited result, proved unconditionally in this repository from the shared library rather than assumed | PROVED |
| `thm-max-displacement-proved` | `Sandpile.External.maxDisplacement` | the cited maximal-displacement estimate, proved from the shared library rather than assumed | PROVED |
| `ext-continuum-besov-tightness` | `Sandpile.External.continuumBesovTightness_holds` | sandpile.tex:1703-1707 (FurlanMourrat Theorem 2.30 at p=q=2, covariance form, with the Besov-Sobolev identification); a cited result, proved unconditionally in this repository from the shared library rather than assumed | SEALED |
| `thm-rw` | `Sandpile.Frozen.random_walk_representation` | `sandpile.tex:857-863`, `thm-RW` | PROVED |
| `lem-difference-representation` | `Sandpile.Frozen.difference_representation` | `sandpile.tex:928-936`, `lem-difference-representation` | PROVED |
| `lem-localization-killing` | `Sandpile.Frozen.localization_killing` | `sandpile.tex:1612-1617`, `lem-localization-killing` | PROVED |
| `lem-odometer-derivative` | `Sandpile.Frozen.odometer_derivative` | `sandpile.tex:868-881`, `lem-odometer-derivative` | PROVED |
| `thm-main-explosion-iii-a` | `Sandpile.Frozen.high_first_order` | `sandpile.tex:263-265`, `thm:main-explosion` | PROVED |
| `thm-main-explosion-iii-b` | `Sandpile.Frozen.high_tail` | `sandpile.tex:266-273`, `thm:main-explosion` | PROVED |
| `thm-main-explosion-ii-c` | `Sandpile.Frozen.four_sobolev` | `sandpile.tex:254-258`, `thm:main-explosion` | PROVED |
| `ext-intersection-second-moment` | `Sandpile.External.intersectionSecondMoment` | `sandpile.tex:1319-1324`, `eq-dgt4-intersection-second-moment` | PROVED |
| `cor-mean-localization` | `Sandpile.Frozen.mean_localization` | `sandpile.tex:1624-1634`, `cor-mean-localization` | PROVED |
| `prop-d4-diffusive-tightness` | `Sandpile.Frozen.d4_diffusive_tightness` | `sandpile.tex:3317-3324`, `prop-d4-diffusive-tightness` | PROVED |
| `thm-critical-toppling` | `Sandpile.Frozen.critical_toppling` | `sandpile.tex:1730-1748`, `thm-critical-toppling` | PROVED |
| `cor-critical-mean-one` | `Sandpile.Frozen.critical_mean_one` | `sandpile.tex:1820-1826`, `cor-critical-mean-one` | PROVED |
| `lem-d4-difference-tail` | `Sandpile.Frozen.d4_difference_tail` | `sandpile.tex:3029-3042`, `lem-d4-difference-tail` | PROVED |
| `prop-d4-pointwise-linearization` | `Sandpile.Frozen.d4_pointwise_linearization` | `sandpile.tex:3087-3102`, `prop-d4-pointwise-linearization` | PROVED |
| `thm-critical-toppling-d4` | `Sandpile.Frozen.critical_toppling_d4` | `sandpile.tex:2719-2748`, `thm-critical-toppling-d4` | PROVED |
| `prop-d4-superdiffusive-limit` | `Sandpile.Frozen.d4_superdiffusive_limit` | `sandpile.tex:3356-3364`, `prop-d4-superdiffusive-limit` | PROVED |
| `lem-dgt4-cascade` | `Sandpile.Frozen.dgt4_cascade` | `sandpile.tex:6570-6579`, `lem-dgt4-cascade` | PROVED |
| `prop-dgt4-contact-asymptotics` | `Sandpile.Frozen.dgt4_contact_asymptotics` | `sandpile.tex:4894-4896`, `prop-dgt4-contact-asymptotics` | PROVED |
| `lem-dgt4-stretched-green-scenery-tail` | `Sandpile.Frozen.dgt4_green_scenery_tail` | `sandpile.tex:4412-4429`, `lem-dgt4-stretched-green-scenery-tail` | PROVED |
| `thm-dgt4-height-lower` | `Sandpile.Frozen.dgt4_height_lower` | `sandpile.tex:4195-4218`, `thm-dgt4-height-lower` | PROVED |
| `prop-dgt4-height-lower-stretched` | `Sandpile.Frozen.dgt4_height_lower_stretched` | `sandpile.tex:4366-4377`, `prop-dgt4-height-lower-stretched` | PROVED |
| `thm-dgt4-height-upper-tail` | `Sandpile.Frozen.dgt4_height_upper_tail` | `sandpile.tex:4528-4539`, `thm-dgt4-height-upper-tail` | PROVED |
| `lem-dgt4-level-shift-decoupling` | `Sandpile.Frozen.dgt4_level_shift_decoupling` | `sandpile.tex:6499-6513`, `lem-dgt4-level-shift-decoupling` | PROVED |
| `lem-dgt4-linearization-from-survival` | `Sandpile.Frozen.dgt4_linearization_from_survival` | `sandpile.tex:5686-5731`, `lem-dgt4-linearization-from-survival` | PROVED |
| `prop-dgt4-linearization` | `Sandpile.Frozen.dgt4_linearization` | `sandpile.tex:4809-4825`, `prop-dgt4-linearization` | PROVED |
| `lem-dgt4-localization` | `Sandpile.Frozen.dgt4_localization` | `sandpile.tex:6451-6462`, `lem-dgt4-localization` | PROVED |
| `thm-dgt4-nontriviality` | `Sandpile.Frozen.dgt4_nontriviality` | `sandpile.tex:6699-6721`, `thm-dgt4-nontriviality` | PROVED |
| `lem-dgt4-origin-frozen` | `Sandpile.Frozen.dgt4_origin_frozen` | `sandpile.tex:4909-4945`, `lem-dgt4-origin-frozen` | PROVED |
| `lem-dgt4-path-survival` | `Sandpile.Frozen.dgt4_path_survival` | `sandpile.tex:5540-5557`, `lem-dgt4-path-survival` | PROVED |
| `lem-dgt4-smoothed-odometer-tail` | `Sandpile.Frozen.dgt4_smoothed_odometer_tail` | `sandpile.tex:4488-4499`, `lem-dgt4-smoothed-odometer-tail` | PROVED |
| `ext-paired-local-clt-four` | `Sandpile.External.pairedLocalCLTFour` | sandpile.tex:1145-1172 (LawlerLimic Theorem 2.1.3 Eq. (2.8), paired dimension-four estimate); proved outright from the Fourier-inversion and Gaussian-comparison lemmas | PROVED |
| `ext-local-clt` | `Sandpile.External.localCLT` | external input, Lawler-Limic Theorem 2.1.3 Eq. (2.8), the local central limit theorem of ssec-green-estimates; proved outright from the Fourier-inversion parity decomposition and Gaussian comparison | PROVED |
| `ext-ball-green-bounds` | `Sandpile.External.ballGreenBounds` | external input, Lawler-Limic Theorem 4.3.1 and Chapter 6, the ball-killed estimates of ssec-green-estimates; proved outright from the Green-function asymptotic, killed-walk energy estimates, and annular summation | PROVED |
| `thm-dgt4-many-limits` | `Sandpile.Frozen.dgt4_many_limits` | `sandpile.tex:5971-5999`, `thm-dgt4-many-limits` | PROVED |
| `thm-d23-critical-level-percolation` | `Sandpile.Frozen.d23_critical_level_percolation` | `sandpile.tex:2596-2611`, `thm-d23-critical-level-percolation` | PROVED |
| `prop-continuum-value-selfsimilar` | `Sandpile.Frozen.continuum_value_self_similar` | `sandpile.tex:1989-2008`, `prop-continuum-value-selfsimilar` | PROVED |
| `thm-main-explosion-i-b` | `Sandpile.Frozen.brownian_scaling_limit` | `sandpile.tex:216-236`, `thm-main-explosion` | PROVED |
| `lem-d4-double-heat-kernel` | `Sandpile.Frozen.d4_double_heat_kernel` | `sandpile.tex:1164-1169`, `lem-d4-double-heat-kernel` | PROVED |
| `thm-dgt4-diffusive-membrane` | `Sandpile.Frozen.dgt4_diffusive_membrane` | `sandpile.tex:4687-4710`, `thm-dgt4-diffusive-membrane` | PROVED |
| `prop-dlt4-heat-potential-invariance` | `Sandpile.Frozen.heat_potential_invariance` | `sandpile.tex:1869-1876`, `prop-dlt4-heat-potential-invariance` | PROVED |
| `thm-main-explosion-i-a` | `Sandpile.Frozen.mean_growth_le_three` | `sandpile.tex:213-215`, `thm:main-explosion` | PROVED |
| `cor-dlt4-mean-asymptotic` | `Sandpile.Frozen.dlt4_mean_asymptotic` | `sandpile.tex:2068-2086`, `cor-dlt4-mean-asymptotic` | PROVED |
| `thm-main-explosion-iii-d` | `Sandpile.Frozen.high_nonconvergence` | `sandpile.tex:286-293`, `thm-main-explosion` | PROVED |
| `prop-weighted-membrane-limit` | `Sandpile.Frozen.weighted_membrane_limit` | `sandpile.tex:4763-4774`, `prop-weighted-membrane-limit` | PROVED |
| `rem-dlt4-killed-scaling` | `Sandpile.Frozen.dlt4_killed_scaling` | `sandpile.tex:1957-1984`, `rem-dlt4-killed-scaling` | PROVED |
| `thm-main-explosion-iii-c` | `Sandpile.Frozen.high_sobolev_limit` | `sandpile.tex:274-285`, `thm-main-explosion` | PROVED |
| `prop-d4-one-point-gaussian` | `Sandpile.Frozen.d4_one_point_gaussian` | `sandpile.tex:3270-3283`, `prop-d4-one-point-gaussian` | PROVED |
| `thm-main-explosion-ii-b` | `Sandpile.Frozen.four_gaussian` | `sandpile.tex:247-253`, `thm-main-explosion` | PROVED |
| `thm-main-nontriviality` | `Sandpile.Frozen.percolation_below_criticality` | `sandpile.tex:95-103`, `thm-main-nontriviality` | PROVED |
| `thm-main-critical-level-percolation` | `Sandpile.Frozen.critical_level_percolation` | `sandpile.tex:113-126`, `thm-main-critical-level-percolation` | PROVED |
| `thm-d4-ball-green-crossing` | `Sandpile.Frozen.d4_ball_green_crossing` | `sandpile.tex:3575-3596`, `thm:d4-ball-green-crossing` | PROVED |
| `lem-d4-exit-average-concentration` | `Sandpile.Frozen.d4_exit_average_concentration` | `sandpile.tex:3974-3985`, `lem-d4-exit-average-concentration` | PROVED |
| `thm-d4-critical-level-percolation` | `Sandpile.Frozen.d4_critical_level_percolation` | `sandpile.tex:4023-4039`, `thm:d4-critical-level-percolation` | PROVED |
| `ext-brownian-exit-step` | `Sandpile.External.brownianExitStep_holds` | sandpile.tex:1648-1686 (lem:brownian-ball-localization, lemma and proof); Morters-Peres, Brownian Motion, Theorem 2.16; a cited result, proved unconditionally in this repository from the shared library rather than assumed | SEALED |
| `lem-brownian-value-mono-horizon` | `Sandpile.Frozen.brownian_value_mono_horizon` | `sandpile.tex:1648-1659`, `lem:brownian-ball-localization` | PROVED |
| `lem-brownian-ball-localization` | `Sandpile.Frozen.brownian_ball_localization` | `sandpile.tex:1648-1659`, `lem:brownian-ball-localization` | PROVED |
| `ext-continuum-optimal-stopping-proved` | `Sandpile.External.continuumOptimalStopping_holds` | sandpile.tex:1099 (PeskirShiryaev Theorem 2.2, finite-horizon optimal stopping for Brownian motion); a cited result, proved unconditionally in this repository rather than assumed | SEALED |
| `prop-brownian-os-proved` | `Sandpile.brownian_optimal_stopping_proved` | `sandpile.tex:1083-1099`, `prop-brownian-os` | SEALED |
| `thm-main-explosion-i-a-proved` | `Sandpile.mean_growth_le_three_proved` | `sandpile.tex:213-215`, `thm:main-explosion` | SEALED |
| `thm-main-explosion-i-b-proved` | `Sandpile.brownian_scaling_limit_proved` | `sandpile.tex:216-236`, `thm-main-explosion` | SEALED |
| `prop-continuum-value-selfsimilar-proved` | `Sandpile.continuum_value_self_similar_proved` | `sandpile.tex:1989-2008`, `prop-continuum-value-selfsimilar` | SEALED |
| `cor-dlt4-mean-asymptotic-proved` | `Sandpile.dlt4_mean_asymptotic_proved` | `sandpile.tex:2068-2086`, `cor-dlt4-mean-asymptotic` | SEALED |
| `thm-d4-ball-green-crossing-proved` | `Sandpile.d4_ball_green_crossing` | `sandpile.tex:3575-3596`, `thm:d4-ball-green-crossing` | SEALED |
| `thm-d4-critical-level-percolation-proved` | `Sandpile.d4_critical_level_percolation` | `sandpile.tex:4023-4039`, `thm:d4-critical-level-percolation` | SEALED |
| `ext-cube-stopping-stability-proved` | `Sandpile.External.cubeStoppingStability_holds` | sandpile.tex:1956-1958 and sandpile.tex:1900-1907 (CoquetToldo Theorem 3 and Corollary 4, stability of killed optimal-stopping values); a cited result, proved unconditionally in this repository rather than assumed | SEALED |
| `thm-main-nontriviality-proved` | `Sandpile.percolation_below_criticality_proved` | `sandpile.tex:95-103`, `thm-main-nontriviality` | SEALED |
| `thm-main-critical-level-percolation-proved` | `Sandpile.critical_level_percolation_proved` | `sandpile.tex:113-126`, `thm-main-critical-level-percolation` | SEALED |
| `thm-d23-critical-level-percolation-proved` | `Sandpile.d23_critical_level_percolation_proved` | `sandpile.tex:2596-2611`, `thm-d23-critical-level-percolation` | SEALED |
| `rem-dlt4-killed-scaling-proved` | `Sandpile.dlt4_killed_scaling_proved` | `sandpile.tex:1957-1984`, `rem-dlt4-killed-scaling` | SEALED |

<!-- FROZEN-SURFACE-END -->
