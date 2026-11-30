# Quantitative explosion and percolation of the divisible sandpile

[![CI](https://github.com/nitromannitol/Divisible-Sandpile-Percolation/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Divisible-Sandpile-Percolation/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Divisible-Sandpile-Percolation/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Divisible-Sandpile-Percolation/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee and Christoforos Panagiotis,
> [*Quantitative explosion and percolation of the divisible sandpile*](https://arxiv.org/abs/2609.02829),
> arXiv:2609.02829.

The divisible sandpile on `ℤᵈ` starts from independent random masses; every site holding more than
one unit keeps one and shares the excess equally among its neighbours. The paper shows that the set
of toppled sites percolates at every mean close to the critical value one, and finds the growth and
scaling limits of the toppled mass at mean one. Every labelled result of the paper is proved in
Lean, with no `sorry` and only the standard axioms. The results that the paper quotes from other
works are proved too, so nothing beyond the setting of the paper is assumed.

## The paper

The *divisible sandpile* on `ℤᵈ` starts from a mass `σ(x)` at each site, independent and identically
distributed. A site is unstable when its mass exceeds one. At each discrete step, every unstable
site *topples*: it keeps one unit and shares the excess equally among its `2d` neighbours. Let
`u_t(x)` be the mass that `x` has sent to each neighbour during the first `t` steps. Then `u_0 = 0`
and

> `u_{t+1}(x) = ((σ(x) − 1)/(2d) + (1/(2d)) Σ_{y∼x} u_t(y))₊`.

The *odometer* `u_∞(x) = lim u_t(x)` lies in `[0, ∞]`. Levine, Murugan, Peres and Ugurcan showed that
at mean `ρ = E σ(0)` either the odometer is finite at every site (the sandpile *stabilizes*) or
infinite at every site (it *explodes*). It stabilizes for `ρ < 1`, and explodes for `ρ = 1` when
`σ(0)` has positive finite variance. The paper asks how fast it explodes at `ρ = 1`, and what the
*toppled set* `𝒯^(ρ) = {x : u_∞^(ρ)(x) > 0}` looks like for `ρ < 1`.

- **Theorem 1.1.** For every `d ≥ 2`, the toppled set contains an infinite component at every mean
  close enough to one: the toppled set has a non-trivial percolation phase transition.
- **Theorem 1.2.** At mean one, an explicit level set of the finite-time odometer percolates.
- **Theorem 1.3.** At mean one, the growth and the scaling limits of `u_t` in every dimension:
  order `t^((4−d)/4)` and a Brownian optimal-stopping limit for `d ≤ 3`; order `log t`, Gaussian
  fluctuations and the membrane model for `d = 4`; and a rate set by the lower tail of the masses,
  with weighted membrane limits that may fail to converge, for `d ≥ 5`.

Precisely:

**Theorem 1.1.** Let `d ≥ 2` and let `(μ_ρ)` be a family of laws with mean `ρ`. Suppose that, for
`ρ₀ ≤ ρ < 1`, `Var_{μ_ρ}(σ(0)) ≥ ν₀²` and `E_{μ_ρ} e^(θ₀|σ(0) − ρ|) ≤ K₀`. Then there is
`ρ₊ ∈ [ρ₀, 1)` such that, for every `ρ ∈ (ρ₊, 1)`, the toppled set contains an infinite
nearest-neighbour component almost surely.

**Theorem 1.2.** Let `d ≥ 2`. There are `c > 0` and `t₀`, depending only on `d, ν₀, θ₀, K₀`, such
that, for every i.i.d. field with mean one, `Var(σ(0)) ≥ ν₀²` and `E e^(θ₀|σ(0) − 1|) ≤ K₀`, and
every `t ≥ t₀`, the set `{x : u_t(x) > c h(t)}` contains an infinite component almost surely. Here
`h(t) = t^((4−d)/4)` for `d ∈ {2, 3}`, `log t` for `d = 4` and `(log t)^(2/d)` for `d ≥ 5`.

**Theorem 1.3.** Let `σ = 1 + 2dζ` with `ζ(x)` i.i.d., `E ζ(0) = 0` and `0 < Var(ζ(0)) < ∞`; in
parts (i), (ii) and (iii)(a)–(b), also `E e^(θ₀|ζ(0)|) < ∞` for some `θ₀ > 0`.

1. *Dimensions one to three.* (a) `t^(−(4−d)/4) E u_t(0)` converges to a limit in `(0, ∞)`.
   (b) After parabolic rescaling, `u_{⌊TR²⌋}` converges in `C_loc(ℝᵈ)` to the value `𝒰(T, ·)` of a
   Brownian optimal-stopping problem driven by white noise.
2. *Dimension four.* (a) `E u_t(0) ≍ log t`, and `u_t(x)/E u_t(0) → 1` in `L²` and almost surely.
   (b) `(u_t(0) − E u_t(0))/√(log t)` converges in law to `N(0, 4 Var(ζ(0))/π²)`, and the variance
   converges too. (c) The centred fields are tight in `H^(−s)_loc(ℝ⁴)` at diffusive times, and at
   the times `⌊R^α⌋`, `α > 2`, converge modulo constants to the membrane model `𝒢_4`.
3. *Dimensions five and higher.* (a) `u_t(x)/E u_t(0) → 1` in `L²` and almost surely, and
   `E u_t(0) ≥ c (log t)^(2/d)` for large `t`. (b) If `−log P(ζ(0) ≤ −s) ≍ s^γ` with `γ ≥ 1`,
   `γ ≠ d/2`, then `E u_t(0) ≍ (log t)^(1/min{γ, d/2})`. (c) The rescaled centred fields converge
   in `H^(−s)_loc` to a weighted membrane field, for Gaussian masses and for atomless masses bounded
   above with a regularly varying lower tail. (d) For some law with a smooth positive density and an exponential moment,
   the rescaled fluctuations have uncountably many distinct subsequential limits.

## The main theorems in Lean

Theorem 1.3 is stated in ten parts, so there are twelve main statements.

| Paper | Lean declaration |
| --- | --- |
| Theorem 1.1 | `Sandpile.percolation_below_criticality_proved` |
| Theorem 1.2 | `Sandpile.critical_level_percolation_proved` |
| Theorem 1.3 (i)(a) | `Sandpile.mean_growth_le_three_proved` |
| Theorem 1.3 (i)(b) | `Sandpile.brownian_scaling_limit_proved` |
| Theorem 1.3 (ii)(a), growth | `Sandpile.mean_growth_four` |
| Theorem 1.3 (ii)(a), first order | `Sandpile.four_first_order` |
| Theorem 1.3 (ii)(b) | `Sandpile.four_gaussian` |
| Theorem 1.3 (ii)(c) | `Sandpile.four_sobolev_of_proved_inputs` |
| Theorem 1.3 (iii)(a) | `Sandpile.high_first_order` |
| Theorem 1.3 (iii)(b) | `Sandpile.high_tail` |
| Theorem 1.3 (iii)(c) | `Sandpile.high_sobolev_limit` |
| Theorem 1.3 (iii)(d) | `Sandpile.high_nonconvergence` |

These declarations take no hypothesis beyond the setting of the paper.
[`Sandpile/MainTheorems.lean`](Sandpile/MainTheorems.lean) states all twelve in full. In five of
them (Theorems 1.1, 1.2, 1.3(i)(a), 1.3(i)(b) and 1.3(ii)(c)) the form there also takes results of
other papers as hypotheses. These results are proved in the repository, and the table gives the
forms with those hypotheses removed.

How to read the statements:

- Each theorem holds for every law that satisfies its moment, variance and tail hypotheses. An
  i.i.d. field is determined by its one-site law, so the field is given as
  `Sandpile.massLaw d μ` or `Sandpile.centeredMassLaw d ν`. The odometer is `Sandpile.odometer`,
  its mean `Sandpile.meanOdometer`, and the toppled set `Sandpile.toppledSet`.
- In Theorem 1.1, `ρ₊` is chosen after `ρ₀, ν₀, θ₀, K₀` and before `ρ`, the reading under which
  `ρ₊ ∈ [ρ₀, 1)` holds.
- An exponential-moment bound is stated together with the integrability of the exponential, since
  the Lean integral of a non-integrable function is zero.

## All numbered results

The paper has 58 labelled theorems, lemmas, propositions and corollaries. Each is stated in
[`Sandpile/Frozen/`](Sandpile/Frozen/) and proved; a statement in several parts is stated one part
per declaration. The table gives one declaration for each; where the repository also states a
result without cited hypotheses, it gives that form. The declarations marked † take results of
other works as explicit hypotheses. Each of these results is proved in
[`Sandpile/External/`](Sandpile/External/), so every numbered result holds with no hypothesis
beyond the setting of the paper. Here `u_t` is the odometer and `ζ = (σ − 1)/(2d)` the centred mass.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1 | `Sandpile.percolation_below_criticality_proved` | The toppled set percolates at every mean close enough to one. |
| Theorem 1.2 | `Sandpile.critical_level_percolation_proved` | At mean one, the level set `{u_t > c h(t)}` percolates for all large `t`. |
| Theorem 1.3 | the ten declarations of the table above | Growth and scaling limits of the odometer at mean one. |
| Lemma 2.1 | `Sandpile.Frozen.odometer_recursion` | The recursion `u_{n+1}(x) = ((1/2d) Σ_{y∼x} u_n(y) + ζ(x))₊`. |
| Theorem 2.2 | `Sandpile.Frozen.random_walk_representation` | `u_n` is the value of an optimal-stopping problem for the random walk (Bou-Rabee, Peres and Sava-Huss, Theorem 3.2). |
| Lemma 2.3 | `Sandpile.Frozen.odometer_derivative` | The derivative of `u_n(x)` in the mass at `z` is the expected number of visits to `z` before the optimal stopping time. |
| Lemma 2.4 | `Sandpile.Frozen.reflection_increment` | `E u_t(0)` is nondecreasing and concave in `t`, with an explicit increment. |
| Lemma 2.5 | `Sandpile.Frozen.difference_representation` | `u_t − V_t` as an optimal-stopping value, where `V_t` is linear in the masses. |
| Proposition 2.6 | `Sandpile.brownian_optimal_stopping_proved` | The Brownian optimal-stopping representation of the continuum value. |
| Lemma 3.1 | `Sandpile.Frozen.d4_double_heat_kernel` † | In `d = 4`, `Σ_{a,b<t} p_{a+b}(x, y) = (4/π²) log(t/(1 + \|x − y\|²)) + O(1)`. |
| Lemma 3.2 | `Sandpile.Frozen.weighted_exp_concentration` | Exponential concentration for functions of independent variables with weighted bounded differences. |
| Proposition 3.3 | `Sandpile.Frozen.finite_time_concentration_scale` | `u_t(x)` is convex and Lipschitz in the masses, and concentrates at its fluctuation scale. |
| Lemma 3.5 | `Sandpile.Frozen.convex_linear_bound` | A second-moment bound for a coordinatewise convex function minus its linear part. |
| Lemma 3.6 | `Sandpile.Frozen.localization_killing` | The error made by killing the odometer outside a set `D`. |
| Corollary 3.7 | `Sandpile.Frozen.mean_localization` | Killing outside a box of side `AR` lowers `E u_t` by at most `C e^{−cA²/T} E u_t(0)`. |
| Lemma 3.8 | `Sandpile.Frozen.brownian_ball_localization` † | The same localization for the Brownian value, `d < 4`. |
| Lemma 3.9 | `Sandpile.Frozen.sobolev_tightness` † | Tightness in `H^(−s)_loc` from polynomial decay of covariances. |
| Theorem 4.1 | `Sandpile.Frozen.critical_toppling` † | Lower tail of `u_t(0)` at the critical scale `t^((4−d)/4)`, `d ≤ 3`. |
| Corollary 4.2 | `Sandpile.Frozen.critical_mean_one` † | `P(u_t(0) ≤ t^γ) ≤ C t^(−α)` for every `γ < (4 − d)/4`. |
| Proposition 4.3 | `Sandpile.Frozen.heat_potential_invariance` | Invariance principle for the heat potential. |
| Proposition 4.5 | `Sandpile.continuum_value_self_similar_proved` | Self-similarity and exponential moments of the continuum value `𝒰`. |
| Corollary 4.6 | `Sandpile.dlt4_mean_asymptotic_proved` | `E u_t(0) ∼ E 𝒰(1, 0) t^((4−d)/4)`, with the matching variance asymptotics. |
| Proposition 4.7 | `Sandpile.Frozen.fixed_scale_crossings` † | Crossings of rectangles at a fixed scale have probability bounded below. |
| Lemma 4.8 | `Sandpile.Frozen.finite_scale_extraction` † | The crossings are realized by finitely many scales of the field. |
| Theorem 4.9 | `Sandpile.Frozen.limiting_odometer_crossing` † | A level set of the localized continuum value crosses prescribed rectangles with high probability. |
| Theorem 4.10 | `Sandpile.d23_critical_level_percolation_proved` | Critical level-set percolation for `d ∈ {2, 3}`. |
| Theorem 5.1 | `Sandpile.Frozen.critical_toppling_d4` | Logarithmic growth of the odometer at mean one in dimension four. |
| Corollary 5.2 | `Sandpile.Frozen.d4_log_mean_lower` | `E u_t(0) ≥ c log t` in dimension four. |
| Lemma 5.3 | `Sandpile.Frozen.d4_difference_tail` | Upper tail of `u_t − V_t` in dimension four. |
| Proposition 5.4 | `Sandpile.Frozen.d4_pointwise_linearization` | Exponential concentration of `u_t(x) − E u_t(0) − V_t(x)`. |
| Proposition 5.5 | `Sandpile.Frozen.d4_one_point_gaussian` | Gaussian fluctuations of `u_t(0)` at the scale `√(log t)`. |
| Proposition 5.6 | `Sandpile.Frozen.d4_diffusive_tightness` † | Tightness of the centred fields in `H^(−s)_loc(ℝ⁴)` at diffusive times. |
| Proposition 5.7 | `Sandpile.Frozen.d4_superdiffusive_limit` † | Convergence to the membrane model at the times `⌊R^α⌋`, `α > 2`. |
| Lemma 5.8 | `Sandpile.Frozen.d4_soft_bottleneck` | A smooth approximation of the left-to-right bottleneck of a field on a planar rectangle. |
| Theorem 5.9 | `Sandpile.d4_ball_green_crossing` | A uniform crossing estimate for the ball-killed Green field. |
| Lemma 5.10 | `Sandpile.Frozen.d4_finite_range_lower_bound` | A lower bound for the odometer by a field of finite range. |
| Lemma 5.11 | `Sandpile.Frozen.d4_exit_average_concentration` | Concentration of the exit averages `Y_r(z)`. |
| Theorem 5.12 | `Sandpile.d4_critical_level_percolation` | Critical level-set percolation in dimension four. |
| Theorem 6.1 | `Sandpile.Frozen.dgt4_height_lower` | `E u_t(0) ≥ c (log t)^(2/d)` for `d ≥ 5`. |
| Corollary 6.2 | `Sandpile.Frozen.dgt4_mean_lower` | The same lower bound for every integrable nondegenerate law. |
| Proposition 6.3 | `Sandpile.Frozen.dgt4_height_lower_stretched` | A sharper lower bound under a stretched-exponential lower tail. |
| Lemma 6.4 | `Sandpile.Frozen.dgt4_green_scenery_tail` | Lower tail of the Green-weighted sum of the masses. |
| Lemma 6.5 | `Sandpile.Frozen.dgt4_smoothed_odometer_tail` | Lower tail of the smoothed odometer. |
| Theorem 6.6 | `Sandpile.Frozen.dgt4_height_upper_tail` | `E u_t(0) ≤ C (log t)^(1/min{γ, d/2})` under a lower-tail bound of order `γ`. |
| Theorem 6.7 | `Sandpile.Frozen.dgt4_diffusive_membrane` † | Diffusive limits of the odometer: weighted membrane fields. |
| Proposition 6.8 | `Sandpile.Frozen.weighted_membrane_limit` † | Scaling limit of time-weighted sums of the evolved masses. |
| Proposition 6.9 | `Sandpile.Support.dgt4_linearization_l2` | The tested linearization error is square integrable and converges to zero in `L²`. |
| Lemma 6.10 | `Sandpile.Frozen.dgt4_last_visits` | An asymptotic for the last visits of simple random walk. |
| Proposition 6.11 | `Sandpile.Frozen.dgt4_contact_asymptotics` † | `P(u_n(0) = 0) ∼ G(0, 0) κ/n`. |
| Lemma 6.12 | `Sandpile.Frozen.dgt4_origin_frozen` | Comparison with the odometer killed at the origin. |
| Lemma 6.13 | `Sandpile.Frozen.dgt4_path_survival` † | A survival probability limit and a covariance bound. |
| Lemma 6.14 | `Sandpile.dgt4_linearization_from_survival_l2` | Tested `L²` linearization and vanishing probabilities of measurable local Sobolev norm tails. |
| Theorem 6.15 | `Sandpile.Frozen.dgt4_many_limits` † | A law of the masses with a continuum of diffusive subsequential limits. |
| Lemma 6.16 | `Sandpile.Frozen.dgt4_localization` | `u_t` on a finite set depends mainly on the masses nearby. |
| Lemma 6.17 | `Sandpile.Frozen.dgt4_level_shift_decoupling` | Decoupling of low-level events at distant boxes. |
| Lemma 6.18 | `Sandpile.Frozen.dgt4_cascade` | A multiscale bound on the probability of low crossings. |
| Lemma 6.19 | `Sandpile.Frozen.dgt4_blocking_to_crossing` † | A box not connected to infinity forces a `∗`-connected crossing of an annulus. |
| Theorem 6.20 | `Sandpile.Frozen.dgt4_nontriviality` † | Critical level-set percolation for `d ≥ 5`. |

[`CORRESPONDENCE.md`](CORRESPONDENCE.md) maps each label of the paper to all its Lean declarations
and records where the form of a Lean statement differs from the paper's.

## Corrections

The Lean statements follow [`paper/sandpile.tex`](paper/sandpile.tex), a corrected text of
[arXiv:2609.02829v1](https://arxiv.org/abs/2609.02829v1) with nine corrections.
[`paper/CHANGES_FROM_ARXIV.md`](paper/CHANGES_FROM_ARXIV.md) lists them with their reasons.

- One changes a statement: the minimality clause of the Brownian optimal-stopping proposition
  (`prop:brownian-os`), since pathwise domination by every optimal stopping time is false.
- Two change definitions: the fields `𝒳_s` of Section 4.3.1 are fixed as their continuous
  versions, and the probability of the crossing event `H_ℛ(ℓ)` is read as an outer probability.
- Six change proofs only.

The unmodified arXiv source is [`paper/sandpile-arxiv.tex`](paper/sandpile-arxiv.tex), with its
bibliography and figures in [`paper/arxiv/`](paper/arxiv/).

## Scope

- **Sobolev spaces.** Mathlib has no Sobolev space. Convergence in `H^(−s)_loc` is stated as
  convergence in law of each pairing with a test function, together with tightness of the
  `H^(−s)(D)` norms. Convergence in `C_loc` is stated likewise with the uniform norm on compact
  sets.
- **White noise and Brownian motion.** Mathlib constructs neither, so both are predicates, and each
  statement is quantified over a probability space carrying them.
  `Sandpile.Continuum.exists_isWhiteNoise` and `Sandpile.Continuum.exists_isBrownian` show that
  neither predicate is vacuous.
- **Fields.** The infinite Green field is the limit of the partial sums over finite boxes. The
  crossing statements take the paper's continuous modification as an explicit almost-sure
  hypothesis, and the continuum value is read off a continuous modification of the Gaussian heat
  potential with polynomial growth.
- **Not formalized.** The overview, related-work and open-question subsections, the unlabelled
  remarks (among them the nonpercolation remark at low mean, which quotes a Peierls argument of
  Fey, Meester and Redig), the labelled remark `rem:kernel-concentration`, and the figures.

## Checking the proofs

- **No `sorry`.** The library has none, and `tools/check_manifest.py` rejects any `sorry`, `admit`,
  `axiom` or `sorryAx` in `Sandpile/`. Each of the 17 comparator challenges under
  [`SandpileAudit/`](SandpileAudit/) contains one intentional `sorry` at the statement, which the
  matching solution proves.
- **Standard axioms only.** [`Sandpile/Meta/AxiomsAudit.lean`](Sandpile/Meta/AxiomsAudit.lean)
  prints the axioms of the main theorems, and `python3 tools/check_axioms.py` checks that every
  statement in the manifest depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **Pinned statements.** Each statement of the paper is listed in
  [`ledger/manifest.yaml`](ledger/manifest.yaml), with the SHA-256 of its Lean text, its line range
  in `paper/sandpile.tex` and its label; `tools/check_manifest.py` checks the hashes.
  [`CERTIFICATE.md`](CERTIFICATE.md) records the build and the axiom closure of each statement.
- **Independent check of the statements.** Each of the 12 main statements has a comparator pair in
  [`SandpileAudit/`](SandpileAudit/), and the forms without cited hypotheses of Theorems 1.1, 1.2,
  1.3(i)(a), 1.3(i)(b) and 1.3(ii)(c) have five more. Each `Challenge.lean` imports mathlib alone
  and rebuilds every definition the statement uses.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the solution proves
  it with only the three standard axioms, through the Lean kernel and the independent nanoda
  kernel. See [`SandpileAudit/README.md`](SandpileAudit/README.md) and
  [`SandpileAudit/COMPARATOR_RUNS.md`](SandpileAudit/COMPARATOR_RUNS.md).
- **Continuous integration.** The **CI** workflow ([`build.yml`](.github/workflows/build.yml))
  builds the library, rejecting any warning, builds the axiom audit and checks the statement
  hashes. The **Comparator audit** workflow ([`comparator.yml`](.github/workflows/comparator.yml))
  runs the 17 pairs. Both run on pushes to `main` that change Lean files, `tools/`, `paper/`,
  `ledger/`, `formalization.yaml` or the build configuration, and can be started manually from the
  [Actions page](https://github.com/nitromannitol/Divisible-Sandpile-Percolation/actions).

<!-- STATUS-BEGIN (generated by tools/sync_docs.py) -->

The manifest `ledger/manifest.yaml` pins the text of 112 statements. 103 are theorems, and every one is proved. The other 9 are results quoted from other works, which some theorems take as hypotheses; each of them is also proved in the repository, and `ASSUMPTIONS.md` gives the details. This paragraph is generated from the manifest by `python3 tools/sync_docs.py`.

<!-- STATUS-END -->

`Sandpile.lean` and `Sandpile/` contain 1,866 Lean files with 268,835 lines, built on mathlib and
Lattice-Probability. The comparator sources are 65 files with 41,296 lines.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), and Lake fetches the dependencies.

```bash
lake exe cache get   # prebuilt mathlib
lake build
```

Lattice-Probability has no prebuilt cache, so the first build compiles it as well as the
library. `import Sandpile.MainTheorems` loads the main theorems and what they use. The
dependencies are public repositories, pinned to exact commits in
[`lake-manifest.json`](lake-manifest.json):

- mathlib: `https://github.com/leanprover-community/mathlib4` at
  `065356127b1dc0016f66b7283ce0ce2c4055aa55`;
- Lattice-Probability: `https://github.com/nitromannitol/Lattice-Probability` at
  `4813e841be22ce80bb1ad2d24ba606a63eb98b8a`.

To reproduce the axiom reports, build the comparator pairs and run the checkers (Python 3 and
PyYAML, `pip install pyyaml`):

```bash
lake build Sandpile.Meta.AxiomsAudit   # the axioms of the main theorems
lake build SandpileAudit               # the comparator challenges and solutions
python3 tools/check_manifest.py        # statement hashes; no sorry, admit or axiom
python3 tools/check_axioms.py          # the axioms of every statement in the manifest
python3 tools/check_warnings.py        # the build emits no warning
python3 tools/check_coverage.py        # every labelled result of the paper is in the manifest
python3 tools/check_constants.py       # existential constants are not bound after paper parameters
python3 tools/check_clauses.py         # paper assertions against Lean conjuncts
python3 tools/check_exponents.py       # paper exponents against Lean exponents
```

`tools/` also holds `paper_anchors.py` and `paper_citations.py`, which check the line ranges cited
in the manifest and the Lean docstrings, and the generators `sync_docs.py`, `assumptions.py`,
`certificate.py` and `freeze.py`. See [`CONTRIBUTING.md`](CONTRIBUTING.md) for further notes.

## Running the comparators

Each pair has a configuration `SandpileAudit/<Pair>/comparator.json` that permits exactly
`propext`, `Classical.choice` and `Quot.sound` and enables the nanoda kernel. Build
`leanprover/comparator`, `lean4export`, `landrun` and `nanoda_lib` at the revisions pinned in
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml), then run from the repository
root

```bash
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  lake env <comparator>/.lake/build/bin/comparator SandpileAudit/<Pair>/comparator.json
```

A pair passes when the comparator prints `Your solution is okay!`.

## Repository layout

```text
Sandpile.lean             the root module
Sandpile/
  MainTheorems.lean       the main theorems, stated in full
  Frozen/                 the statements of the paper, one per file
  External/               the results quoted from other works, and their proofs (*Proved.lean)
  Support/                definitions and lemmas used by the proofs
  Continuum/              white noise, Brownian motion, the continuum fields and stopping values
  Meta/AxiomsAudit.lean   the axiom reports
  Basic.lean, Law.lean, Walk.lean
                          the odometer and toppled set, the mass laws, the walk and its kernels
SandpileAudit/            the mathlib-only comparator pairs, with README.md and COMPARATOR_RUNS.md
ledger/manifest.yaml      one entry per statement: hash, paper lines, state
paper/                    sandpile.tex (corrected), sandpile-arxiv.tex, CHANGES_FROM_ARXIV.md
tools/                    the checkers and generators listed under Building
CORRESPONDENCE.md         paper and Lean, statement by statement
CERTIFICATE.md            generated record of the build and each statement's axiom closure
formalization.yaml        the disclosure of models, tooling, cost and review
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and DeepSeek,
under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel. The models,
tooling, cost and review status are recorded in [`formalization.yaml`](formalization.yaml),
following the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml)
standard.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**.  The paper it formalizes
(arXiv:2609.02829) is joint work of Ahmed Bou-Rabee and Christoforos
Panagiotis.  To cite the formalization, use [`CITATION.cff`](CITATION.cff).

This formalization is built on [Lean 4](https://lean-lang.org),
[Mathlib](https://github.com/leanprover-community/mathlib4) and the shared
library [`Lattice-Probability`](https://github.com/nitromannitol/Lattice-Probability);
the comparator audit in [`SandpileAudit/`](SandpileAudit/) is set up for
[`leanprover/comparator`](https://github.com/leanprover/comparator).

## License

The Lean code in this repository is licensed under the **Apache License 2.0**
(see [`LICENSE`](LICENSE)).  The paper source in `paper/` is included for
reference and is not covered by the Apache license.
