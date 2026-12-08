module

public import Sandpile.Support.BrownianScalingLimitUnconditional
public import Sandpile.Support.ContinuumValueSelfSimilarUnconditional
public import Sandpile.Support.MeanAsymptoticUnconditional
public import Sandpile.Support.MeanGrowthLowUnconditional

@[expose] public section

/-!
# Consequences of continuum stopping stability

The Brownian scaling limit, self-similarity, and low-dimensional mean and
variance asymptotics follow from the proved stopping stability theorem:
`Sandpile.brownian_scaling_limit_proved`,
`Sandpile.continuum_value_self_similar_proved`,
`Sandpile.dlt4_mean_asymptotic_proved` and `Sandpile.mean_growth_le_three_proved`,
each in its own module.
-/
