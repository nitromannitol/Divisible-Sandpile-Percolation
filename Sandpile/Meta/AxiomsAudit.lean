module

public import Sandpile.External.Dgt4LinearizationFromSurvivalL2
public import Sandpile.MainTheorems
public import Sandpile.PercolationCorollaries
public import Sandpile.PercolationBoundaryCorollaries
public import Sandpile.Support.Dgt4LinearizationL2
public import Sandpile.Support.LatticePairingSobolevMeasurable
public import Sandpile.Continuum.DomainSobolev.MembraneCovariance
public import Sandpile.Support.DiffusiveDomainLimit
public import Sandpile.Support.LinearizationDomainLimit

@[expose] public section

/-!
# Axioms audit

Building this module prints the axiom dependencies of the twelve main theorems of
`Sandpile/MainTheorems.lean` and of the variants of Theorems 1.1 and 1.2 in
`Sandpile/PercolationCorollaries.lean` and `Sandpile/PercolationBoundaryCorollaries.lean`.
It also checks the tested `L²` linearization of Proposition 6.9 and the tested `L²` limit and
measurable norm tails of Lemma 6.14. The audit includes the domain-law companion
of Theorem 6.7 and the domain-norm limit in Lemma 6.14.
Each must report exactly the three standard foundational axioms of Mathlib: `propext`, `Classical.choice`, `Quot.sound`.

The results the paper cites without proof are not axioms here: each is a `Prop` in
`Sandpile/External/` taken as an explicit hypothesis of the theorems that use it, so it
appears in the statement, not in this list.

This file is not imported by the library root; the report runs when it is built explicitly
(`lake build Sandpile.Meta.AxiomsAudit`), as continuous integration does on every push.
-/

#print axioms Sandpile.percolation_below_criticality
#print axioms Sandpile.critical_level_percolation
#print axioms Sandpile.mean_growth_le_three
#print axioms Sandpile.brownian_scaling_limit
#print axioms Sandpile.mean_growth_four
#print axioms Sandpile.four_first_order
#print axioms Sandpile.four_gaussian
#print axioms Sandpile.four_sobolev
#print axioms Sandpile.high_first_order
#print axioms Sandpile.high_tail
#print axioms Sandpile.high_sobolev_limit
#print axioms Sandpile.high_nonconvergence
#print axioms Sandpile.percolation_below_criticality'
#print axioms Sandpile.critical_level_percolation'

#print axioms Sandpile.External.exteriorBoundaryConnected_holds
#print axioms Sandpile.percolation_below_criticality_without_exterior_boundary
#print axioms Sandpile.critical_level_percolation_without_exterior_boundary

#print axioms Sandpile.Support.dgt4_linearization_l2
#print axioms Sandpile.Support.continuous_latticePairing
#print axioms Sandpile.Support.lowerSemicontinuous_negSobolevNorm_latticePairing
#print axioms Sandpile.Support.measurable_negSobolevNorm_latticePairing
#print axioms Sandpile.Support.measurable_negSobolevNorm_odometer_error
#print axioms Sandpile.Support.measurableSet_negSobolevNorm_odometer_error_gt
#print axioms Sandpile.Support.memLp_two_odometer_error_pairing
#print axioms Sandpile.dgt4_linearization_from_survival_l2

#print axioms Sandpile.Continuum.dgt4_diffusive_membrane_with_domain_law
#print axioms Sandpile.Continuum.isGaussian_map_domain_test_evaluations
#print axioms Sandpile.Continuum.covariance_domain_test_evaluations
#print axioms Sandpile.Continuum.dgt4_linearization_from_survival_domain
#print axioms Sandpile.Continuum.measurable_linearization_domain_dual
