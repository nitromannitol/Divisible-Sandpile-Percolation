module

public import Sandpile.Continuum.DomainSobolev.MembraneCovariance
public import Sandpile.Continuum.DomainSobolev.Lattice
public import Sandpile.Support.Dgt4ALinNegSobolev
public import Sandpile.Support.ExplFluctuation
public import Sandpile.Continuum.DomainSobolev.DualCompactness
public import Sandpile.Continuum.Membrane
public import Sandpile.Continuum.DomainSobolev.Comparison
public import Sandpile.Continuum.DomainSobolev.GraphCharts
public import Sandpile.Frozen.DGT4DiffusiveMembrane
public import Sandpile.External.GaussianLipschitzConcentrationProved
public import Sandpile.External.NormalComparisonProved
public import Sandpile.External.ContinuumBesovTightnessProved

@[expose] public section

/-! # The diffusive odometer law on bounded smooth domains -/

section

/-! # The original rescaled odometer in the strong domain Sobolev dual -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- The exact rescaled centred lattice odometer realized on the completed
test space of the domain. -/
noncomputable def odometerDomainDual {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (P : Measure (Site d → ℝ)) (T R : ℝ) (σ : Site d → ℝ) :
    domainSobolevZero hs D →L[ℝ] ℝ :=
  latticeDomainDual hs hD hDm R (fun x => R ^ (((d : ℝ) - 4) / 2) *
    (Sandpile.odometer σ ⌊T * R ^ 2⌋₊ x - Sandpile.meanOdometer P ⌊T * R ^ 2⌋₊))

/-- Evaluation gives the original scalar random functional. -/
theorem odometerDomainDual_test {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (P : Measure (Site d → ℝ)) (T R : ℝ) (σ : Site d → ℝ) (φ : testFnSubmodule D) :
    odometerDomainDual hs hD hDm P T R σ (domainTestMapZero hs D φ) =
      diffusiveFluctuation P T R σ φ.1 := by
  rw [odometerDomainDual, latticeDomainDual_test,
    Sandpile.Support.latticePairing_const_mul]
  rfl

/-- The law of the odometer is a Borel law in the actual strong dual. -/
theorem measurable_odometerDomainDual {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (P : Measure (Site d → ℝ)) (T R : ℝ) :
    @Measurable _ _ inferInstance (borel _) (odometerDomainDual hs hD hDm P T R) := by
  have hσ : Measurable (fun (σ : Site d → ℝ) (x : Site d) => R ^ (((d : ℝ) - 4) / 2) *
      (Sandpile.odometer σ ⌊T * R ^ 2⌋₊ x - Sandpile.meanOdometer P ⌊T * R ^ 2⌋₊)) := by
    apply Measurable.of_eval
    intro x
    exact ((Sandpile.measurable_odometer _ x).sub_const _).const_mul _
  exact (measurable_latticeDomainDual hs hD hDm R).comp hσ

/-- An algebraic extension of the realized functional has the identical raw
norm to the published tested field at every order. -/
theorem exists_raw_odometerDomainDual_extension {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (P : Measure (Site d → ℝ)) (T R : ℝ) (σ : Site d → ℝ) :
    ∃ F : (Space d → ℝ) →ₗ[ℝ] ℝ,
      (∀ φ : testFnSubmodule D,
        F φ.1 = odometerDomainDual hs hD hDm P T R σ (domainTestMapZero hs D φ)) ∧
      ∀ t : ℝ, negSobolevNorm d t D F = negSobolevNorm d t D (diffusiveFluctuation P T R σ) := by
  obtain ⟨F, hF, _⟩ := exists_raw_domain_dual_extension hs D (odometerDomainDual hs hD hDm P T R σ)
  refine ⟨F, hF, fun t => Sandpile.Support.negSobolevNorm_congr ?_⟩
  intro φ hφ
  exact (hF ⟨φ, hφ⟩).trans (odometerDomainDual_test hs hD hDm P T R σ ⟨φ, hφ⟩)

end Sandpile.Continuum

end

section

/-! # Domain-valued laws for the diffusively rescaled odometer -/

open MeasureTheory ProbabilityTheory Filter LatticeProb.Sobolev
open scoped ENNReal Topology

namespace Sandpile.Continuum

/-- The probability law of the actual strong-dual-valued sampled odometer. -/
noncomputable def odometerDomainLaw {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : IsDomain D)
    (P : Measure (Site d → ℝ)) [IsProbabilityMeasure P] (T R : ℝ) :
    @ProbabilityMeasure (domainSobolevZero hs D →L[ℝ] ℝ) (borel _) := by
  letI : MeasurableSpace (domainSobolevZero hs D →L[ℝ] ℝ) := borel _
  exact ⟨P.map (odometerDomainDual hs hD.2.1 hD.1.measurableSet P T R), inferInstance⟩

/-- The tested limit and its uniform smaller-order tails imply weak
convergence on the actual domain strong dual. -/
theorem exists_tendsto_odometerDomainLaw_of_tested_limit {d : ℕ} {s s₀ t : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : IsDomain D) (hst : s₀ < t)
    (C : ℝ) (hC : 0 < C) (hcompare : ∀ φ : testFnSubmodule D,
      (sobolevNormSq d t φ.1) ^ ((2 : ℝ)⁻¹) ≤ ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖))
    (P : Measure (Site d → ℝ)) [IsProbabilityMeasure P] (T : ℝ)
    (K : (Space d → ℝ) → (Space d → ℝ) → ℝ)
    (hlimit : TendstoInNegSobolev d s₀ P (diffusiveFluctuation P T) K) :
    letI : MeasurableSpace (domainSobolevZero hs D →L[ℝ] ℝ) := borel _
    ∃ μ : ProbabilityMeasure (domainSobolevZero hs D →L[ℝ] ℝ),
      Tendsto (odometerDomainLaw hs hD P T) atTop (𝓝 μ) ∧
      ∀ φ : testFnSubmodule D,
        (μ.map (fun U => U (domainTestMapZero hs D φ)) : Measure ℝ) =
          gaussianReal 0 (Real.toNNReal (K φ.1 φ.1)) := by
  classical
  let H := domainSobolevZero hs D
  let H' := H →L[ℝ] ℝ
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace H' := borel H'
  let : BorelSpace H' := ⟨rfl⟩
  let X (R : ℝ) := odometerDomainDual hs hD.2.1 hD.1.measurableSet P T R
  let p (R : ℝ) : ProbabilityMeasure H' := odometerDomainLaw hs hD P T R
  let laws := Set.range (fun R : Set.Ici (1 : ℝ) => p R)
  have hX (R : ℝ) : Measurable (X R) := measurable_odometerDomainDual hs hD.2.1 hD.1.measurableSet P T R
  have hpre := isTightMeasureSet_map_of_tail P (Set.Ici (1 : ℝ)) X hX
    (fun R σ => negSobolevNorm d s₀ D (diffusiveFluctuation P T R σ))
    (hlimit.2 D hD) ?_
  · have hlt : IsTightMeasureSet {((p' : ProbabilityMeasure H') : Measure H') | p' ∈ laws} := by
      refine hpre.subset ?_
      rintro _ ⟨p', ⟨R, rfl⟩, rfl⟩
      exact ⟨R, rfl⟩
    have hp : ∀ᶠ R : ℝ in atTop, p R ∈ laws :=
      (eventually_ge_atTop 1).mono fun R hR => ⟨⟨R, hR⟩, rfl⟩
    let G (φ : testFnSubmodule D) : ProbabilityMeasure ℝ :=
      ⟨gaussianReal 0 (Real.toNNReal (K φ.1 φ.1)), inferInstance⟩
    let v := domainTestMapZero hs D
    let Q := Function.extend v G (fun _ => G 0)
    have hQ (φ : testFnSubmodule D) : Q (v φ) = G φ :=
      (domainTestMapZero_injective hs D hD.1).extend_apply _ _ _
    have hscl : ∀ z ∈ Set.range v,
        Tendsto (fun R => (p R).map (fun U : H' => U z)) atTop (𝓝 (Q z)) := by
      rintro _ ⟨φ, rfl⟩
      rw [hQ]
      have htu : IsTestFn Set.univ φ.1 := ⟨φ.property.1, φ.property.2.1, Set.subset_univ _⟩
      have hv := (hlimit.1 φ.1 htu).tendsto
      have hmap (R : ℝ) : (p R).map (fun U : H' => U (v φ)) =
          ⟨P.map (fun σ => diffusiveFluctuation P T R σ φ.1), inferInstance⟩ := by
        apply ProbabilityMeasure.toMeasure_injective
        change (P.map (X R)).map (fun U : H' => U (v φ)) = _
        have hev : Measurable (fun U : H' => U (v φ)) := (continuous_eval_const (v φ)).measurable
        rw [Measure.map_map hev (hX R)]
        congr 1
        funext σ
        exact odometerDomainDual_test hs hD.2.1 hD.1.measurableSet P T R σ φ
      simp only [hmap]
      simpa only [Measure.map_id] using hv
    let hB : @BorelSpace H' inferInstance (borel H') := ⟨rfl⟩
    obtain ⟨μ, hμ, hμQ⟩ := @exists_tendsto_strongDual_of_tight_test_laws H ℝ
      inferInstance inferInstance inferInstance (borel H) ⟨rfl⟩ inferInstance
      (borel H') hB atTop inferInstance (Set.range v)
      (domainTestMapZero_denseRange hs D) p Q laws hlt hp hscl
    refine ⟨μ, hμ, fun φ => ?_⟩
    have h := hμQ (v φ) (Set.mem_range_self φ)
    rw [hQ] at h
    exact congrArg ProbabilityMeasure.toMeasure h
  · intro r hr
    refine ⟨closure (rawDualBall hs D s₀ r),
      isCompact_closure_rawDualBall hs D hD hst C hC hcompare r hr, ?_⟩
    intro R _ σ hσ
    apply subset_closure
    obtain ⟨F, hF, hn⟩ := exists_raw_odometerDomainDual_extension hs hD.2.1
      hD.1.measurableSet P T R σ
    exact ⟨F, hF, (hn s₀).trans_le hσ⟩

end Sandpile.Continuum

end

section

/-! # The diffusive odometer limit in the actual domain Sobolev topology -/

open MeasureTheory ProbabilityTheory Filter LatticeProb.Sobolev
open scoped ENNReal NNReal Topology

namespace Sandpile.Continuum

private theorem complement_nonempty_of_bounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) : Dᶜ.Nonempty := by
  have : NeZero d := ⟨by omega⟩
  by_contra hn
  have he : D = Set.univ := by simpa using Set.not_nonempty_iff_eq_empty.1 hn
  exact NormedSpace.unbounded_univ ℝ (Space d) (he ▸ hD)

/-- A family of tested limits at all orders above a threshold gives an actual
law at every target order strictly above that threshold. -/
theorem exists_tendsto_odometerDomainLaw {d : ℕ} (hd : 1 ≤ d)
    {a s : ℝ} (ha : 0 ≤ a) (has : a < s)
    {D : Set (Space d)} (hD : IsDomain D)
    (hgraph : ∀ p ∈ frontier D, Nonempty (LocalBoundaryGraph (Space (d - 1)) (Space d) D p))
    (P : Measure (Site d → ℝ)) [IsProbabilityMeasure P] (T : ℝ)
    (K : (Space d → ℝ) → (Space d → ℝ) → ℝ)
    (hlimit : ∀ t : ℝ, a < t → TendstoInNegSobolev d t P (diffusiveFluctuation P T) K) :
    let hs : 0 ≤ s := ha.trans has.le
    letI : MeasurableSpace (domainSobolevZero hs D →L[ℝ] ℝ) := borel _
    ∃ μ : ProbabilityMeasure (domainSobolevZero hs D →L[ℝ] ℝ),
      Tendsto (odometerDomainLaw hs hD P T) atTop (𝓝 μ) ∧
      ∀ φ : testFnSubmodule D,
        (μ.map (fun U => U (domainTestMapZero hs D φ)) : Measure ℝ) =
          gaussianReal 0 (Real.toNNReal (K φ.1 φ.1)) := by
  let s₀ := (a + s) / 2
  have ha₀ : a < s₀ := by dsimp [s₀]; linarith
  have h₀s : s₀ < s := by dsimp [s₀]; linarith
  obtain ⟨t, hst, _, C, hC, hcmp⟩ :=
    exists_globalTestNorm_le_domain_at_intermediate_order hd hD.1 hD.2.1
      (complement_nonempty_of_bounded hd hD.2.1) hgraph (ha.trans ha₀.le) h₀s
  exact exists_tendsto_odometerDomainLaw_of_tested_limit (ha.trans has.le) hD
    hst C hC hcmp P T K (hlimit s₀ ha₀)

/-- Theorem 6.7 with its laws in the actual strong Sobolev dual of each
bounded smooth domain, and the original survival asymptotic. -/
theorem dgt4_diffusive_membrane_with_domain_law
    (d : ℕ) (hd : 5 ≤ d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hatom : ∀ z : ℝ, ν {z} = 0) (hmean : ∫ z, z ∂ν = 0)
    (hvar : 0 < evariance (id : ℝ → ℝ) ν) (hvar' : evariance (id : ℝ → ℝ) ν < ∞)
    (κ : ℝ)
    (hcase :
      ((∃ v : ℝ≥0, ν = gaussianReal 0 v) ∧ κ = 1) ∨
      (∃ α : ℝ, 2 < α ∧ (∃ M : ℝ, ν (Set.Ioi M) = 0) ∧
        (∀ lam : ℝ, 0 < lam →
          Tendsto (fun r : ℝ => (ν (Set.Iio (-(lam * r)))).toReal / (ν (Set.Iio (-r))).toReal)
            atTop (𝓝 (lam ^ (-α)))) ∧ κ = 1 - 1 / α)) :
    (∀ T : ℝ, 0 < T → ∀ (s : ℝ) (hds : ((d : ℝ) - 4) / 2 < s),
      ∀ (D : Set (Space d)) (hD : IsDomain D),
      (∀ p ∈ frontier D, Nonempty (SmoothBoundaryGraph (Space (d - 1)) (Space d) D p)) →
      let hs : 0 ≤ s := by
        have hd' : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      letI : MeasurableSpace (domainSobolevZero hs D →L[ℝ] ℝ) := borel _
      ∃ μ : ProbabilityMeasure (domainSobolevZero hs D →L[ℝ] ℝ),
        Tendsto (odometerDomainLaw hs hD (Sandpile.centeredMassLaw d ν) T) atTop (𝓝 μ) ∧
        (∀ φ : testFnSubmodule D,
          (μ.map (fun U => U (domainTestMapZero hs D φ)) : Measure ℝ) =
            gaussianReal 0 (Real.toNNReal
              (weightedMembraneCov d (variance (id : ℝ → ℝ) ν) κ T φ.1 φ.1))) ∧
        (∀ (n : ℕ) (ψ : Fin n → testFnSubmodule D),
          IsGaussian ((μ : Measure (domainSobolevZero hs D →L[ℝ] ℝ)).map
            (fun U => fun i => U (domainTestMapZero hs D (ψ i))))) ∧
        (∀ φ ψ : testFnSubmodule D,
          covariance (fun U : domainSobolevZero hs D →L[ℝ] ℝ =>
            U (domainTestMapZero hs D φ))
            (fun U => U (domainTestMapZero hs D ψ))
            (μ : Measure (domainSobolevZero hs D →L[ℝ] ℝ)) =
              weightedMembraneCov d (variance (id : ℝ → ℝ) ν) κ T φ.1 ψ.1)) ∧
      Tendsto (fun n : ℕ =>
        ((Sandpile.centeredMassLaw d ν) {σ | Sandpile.odometer σ n 0 = 0}).toReal /
          (Sandpile.green d 0 0 * κ / n)) atTop (𝓝 1) := by
  obtain ⟨hraw, hsurv⟩ := Sandpile.Frozen.dgt4_diffusive_membrane
    Sandpile.External.gaussianLipschitzConcentration Sandpile.External.normalComparison
    d hd (Sandpile.External.continuumBesovTightness_holds _) ν hatom hmean hvar hvar' κ hcase
  refine ⟨?_, hsurv⟩
  intro T hT s hds D hD hgraph
  have ha : 0 ≤ ((d : ℝ) - 4) / 2 := by
    have hd' : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlocal (p : Space d) (hp : p ∈ frontier D) :
      Nonempty (LocalBoundaryGraph (Space (d - 1)) (Space d) D p) :=
    (Classical.choice (hgraph p hp)).nonempty_localBoundaryGraph
  have hκ : 0 ≤ κ := by
    rcases hcase with hgauss | ⟨α, hα, _, _, hκ⟩
    · rw [hgauss.2]; norm_num
    · rw [hκ]
      have hdiv : 1 / α ≤ 1 := (div_le_one (by linarith : 0 < α)).2 (by linarith)
      linarith
  have hlimit : ∀ t : ℝ, ((d : ℝ) - 4) / 2 < t →
      TendstoInNegSobolev d t (Sandpile.centeredMassLaw d ν)
        (diffusiveFluctuation (Sandpile.centeredMassLaw d ν) T)
        (weightedMembraneCov d (variance (id : ℝ → ℝ) ν) κ T) := by
    intro t ht
    have hfield :
      diffusiveFluctuation (Sandpile.centeredMassLaw d ν) T =
        fun (R : ℝ) (σ : Site d → ℝ) (φ : Space d → ℝ) =>
          R ^ (((d : ℝ) - 4) / 2) * latticePairing R
            (fun x => Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
              Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊) φ := by
      funext R σ φ
      simp only [diffusiveFluctuation, mul_comm T (R ^ 2)]
    rw [hfield]
    exact hraw T hT t ht
  obtain ⟨μ, hμt, hμ⟩ := exists_tendsto_odometerDomainLaw
    (show 1 ≤ d by omega) ha hds hD hlocal (Sandpile.centeredMassLaw d ν) T
    (weightedMembraneCov d (variance (id : ℝ → ℝ) ν) κ T) hlimit
  refine ⟨μ, hμt, hμ, ?_, ?_⟩
  · intro n ψ
    exact isGaussian_map_domain_test_evaluations (ha.trans hds.le) D
      (μ : Measure (domainSobolevZero (ha.trans hds.le) D →L[ℝ] ℝ))
      (fun φ => Real.toNNReal
        (weightedMembraneCov d (variance (id : ℝ → ℝ) ν) κ T φ.1 φ.1)) hμ ψ
  · intro φ ψ
    exact covariance_domain_test_evaluations (ha.trans hds.le) D (by omega) hT hκ
      (variance_nonneg (id : ℝ → ℝ) ν) Sandpile.External.localCLT
      Sandpile.External.heatKernelBounds
      (μ : Measure (domainSobolevZero (ha.trans hds.le) D →L[ℝ] ℝ)) hμ φ ψ

end Sandpile.Continuum

end
