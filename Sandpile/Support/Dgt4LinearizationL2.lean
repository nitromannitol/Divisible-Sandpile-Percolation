module

public import Sandpile.Frozen.DGT4Linearization
public import Sandpile.External.GaussianLipschitzConcentrationProved
public import Sandpile.External.NormalComparisonProved
public import Sandpile.External.ContinuumBesovTightnessProved
public import Sandpile.Support.ContDGT4Membrane

@[expose] public section

/-!
# Tested asymptotic linearization in `L²`

The rescaled pairing of the difference between the centered odometer and the
time-weighted scenery field is square integrable at every scale, and its
second moment and `L²` norm converge to zero.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Sandpile.Support

/-- A tested odometer error with deterministic weights is square integrable. -/
theorem memLp_two_odometer_error_pairing
    (d : ℕ) (hd : 1 ≤ d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hLp : MemLp (id : ℝ → ℝ) 2 ν) (T R : ℝ) (q : ℕ → ℝ)
    (φ : Sandpile.Continuum.Space d → ℝ) (hφ : Sandpile.Continuum.IsTestFn Set.univ φ) :
    MemLp (fun σ : Sandpile.Site d → ℝ =>
      R ^ (((d : ℝ) - 4) / 2) * Sandpile.Continuum.latticePairing R
        (fun x => Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
          Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
          ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
            q j * (Sandpile.avg^[j] (Sandpile.scenery d σ)) x) φ) 2
      (Sandpile.centeredMassLaw d ν) := by
  have hsqν : Integrable (fun z : ℝ => z ^ 2) ν := by simpa using hLp.integrable_sq
  obtain ⟨_, L, _, _, _, hsupp, hint⟩ := exists_bound_of_isTestFn hφ
  have hF : ∀ x : Sandpile.Site d, MemLp (fun σ : Sandpile.Site d → ℝ =>
      Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
        Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
        weightedField q ⌊R ^ 2 * T⌋₊ (Sandpile.scenery d σ) x) 2
      (Sandpile.centeredMassLaw d ν) :=
    fun x => ((memLp_two_odometer ν hsqν hd ⌊R ^ 2 * T⌋₊ x).sub (memLp_const _)).sub
      (memLp_two_weightedField_mass ν hLp hd q ⌊R ^ 2 * T⌋₊ x)
  exact (memLp_two_latticePairing (Sandpile.centeredMassLaw d ν) R _ hF φ hint hsupp).const_mul _

/-- The tested linearization error is in `L²` at every real scale and tends to zero
in second moment and in `L²` norm. -/
theorem dgt4_linearization_l2
    (d : ℕ) (hd : 5 ≤ d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hatom : ∀ z : ℝ, ν {z} = 0) (hmean : ∫ z, z ∂ν = 0)
    (hvar : 0 < evariance (id : ℝ → ℝ) ν) (hvar' : evariance (id : ℝ → ℝ) ν < ⊤)
    (κ : ℝ)
    (hcase :
      ((∃ v : ℝ≥0, ν = gaussianReal 0 v) ∧ κ = 1) ∨
      (∃ α : ℝ, 2 < α ∧ (∃ M : ℝ, ν (Set.Ioi M) = 0) ∧
        (∀ lam : ℝ, 0 < lam →
          Tendsto (fun r : ℝ => (ν (Set.Iio (-(lam * r)))).toReal / (ν (Set.Iio (-r))).toReal)
            atTop (𝓝 (lam ^ (-α)))) ∧
        κ = 1 - 1 / α))
    (T : ℝ) (hT : 0 < T)
    (φ : Sandpile.Continuum.Space d → ℝ) (hφ : Sandpile.Continuum.IsTestFn Set.univ φ) :
    let Z : ℝ → (Sandpile.Site d → ℝ) → ℝ := fun R σ =>
      R ^ (((d : ℝ) - 4) / 2) *
        Sandpile.Continuum.latticePairing R
          (fun x => Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
            Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
            ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
              (1 - (j : ℝ) / (R ^ 2 * T)) ^ κ *
                (Sandpile.avg^[j] (Sandpile.scenery d σ)) x) φ
    (∀ R : ℝ, MemLp (Z R) 2 (Sandpile.centeredMassLaw d ν)) ∧
      Tendsto (fun R : ℝ => ∫ σ, (Z R σ) ^ 2 ∂(Sandpile.centeredMassLaw d ν))
        atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ => eLpNorm (Z R) 2 (Sandpile.centeredMassLaw d ν)) atTop (𝓝 0) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hLp : MemLp (id : ℝ → ℝ) 2 ν :=
    (evariance_lt_top_iff_memLp measurable_id.aestronglyMeasurable).mp hvar'
  have hmem := fun R : ℝ => memLp_two_odometer_error_pairing d hd1 ν hLp T R
    (fun j => (1 - (j : ℝ) / (R ^ 2 * T)) ^ κ) φ hφ
  have hlimit := Sandpile.Frozen.dgt4_linearization
    Sandpile.External.gaussianLipschitzConcentration Sandpile.External.normalComparison d hd
    (Sandpile.External.continuumBesovTightness_holds _) ν hatom hmean hvar hvar' κ hcase T hT φ hφ
  refine ⟨hmem, hlimit, ?_⟩
  exact tendsto_eLpNorm_of_tendsto_integral_sq _ _
    (fun R => (hmem R).aestronglyMeasurable) (fun R => (hmem R).integrable_sq) hlimit

end Sandpile.Support
