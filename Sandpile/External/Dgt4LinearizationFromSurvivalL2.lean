module

public import Sandpile.External.RellichKondrachovNegSobolevProved
public import Sandpile.Support.Dgt4LinearizationL2
public import Sandpile.Support.LatticePairingSobolevMeasurable

@[expose] public section

/-!
# Square-integrable linearization from survival

The tested odometer error is square integrable and converges to zero in second
moment and in `L²`, while its negative Sobolev norm has measurable vanishing tails.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- Tested `L²` linearization and measurable negative Sobolev tails from survival. -/
theorem Sandpile.dgt4_linearization_from_survival_l2
    (d : ℕ) (hd : 5 ≤ d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hatom : ∀ z : ℝ, ν {z} = 0) (hmean : ∫ z, z ∂ν = 0)
    (hvar : 0 < evariance (id : ℝ → ℝ) ν) (hvar' : evariance (id : ℝ → ℝ) ν < ⊤)
    (T : ℝ) (hT : 0 < T) (q : ℝ → ℕ → ℝ)
    (hq : ∀ (R : ℝ) (j : ℕ), j < ⌊R ^ 2 * T⌋₊ → q R j ∈ Set.Icc (0 : ℝ) 1)
    (hsurvival : Tendsto (fun R : ℝ => (R ^ 2)⁻¹ *
        ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
          ∫ X, |(∫ σ, Sandpile.Frozen.DGT4LinearizationFromSurvival.survival σ
                  ⌊R ^ 2 * T⌋₊ j X ∂(Sandpile.centeredMassLaw d ν)) - q R j|
            ∂(Sandpile.walkLaw d 0)) atTop (𝓝 0))
    (hcov : ∃ C : ℝ, ∀ δ : ℝ, δ ∈ Set.Ioo 0 T →
      ∃ εfun : ℝ → ℝ, (∀ R : ℝ, 0 ≤ εfun R) ∧ Tendsto εfun atTop (𝓝 0) ∧
        ∀ R : ℝ, ∀ i j : ℕ,
          (i : ℝ) ≤ (⌊R ^ 2 * T⌋₊ : ℝ) - δ * R ^ 2 → (j : ℝ) ≤ (⌊R ^ 2 * T⌋₊ : ℝ) - δ * R ^ 2 →
          ∀ X Y : ℕ → Sandpile.Site d,
            Sandpile.Frozen.DGT4LinearizationFromSurvival.IsNNPath i X →
            Sandpile.Frozen.DGT4LinearizationFromSurvival.IsNNPath j Y →
            |(∫ σ, Sandpile.Frozen.DGT4LinearizationFromSurvival.survival σ ⌊R ^ 2 * T⌋₊ i X *
                  Sandpile.Frozen.DGT4LinearizationFromSurvival.survival σ ⌊R ^ 2 * T⌋₊ j Y
                  ∂(Sandpile.centeredMassLaw d ν)) -
                (∫ σ, Sandpile.Frozen.DGT4LinearizationFromSurvival.survival σ
                    ⌊R ^ 2 * T⌋₊ i X ∂(Sandpile.centeredMassLaw d ν)) *
                (∫ σ, Sandpile.Frozen.DGT4LinearizationFromSurvival.survival σ
                    ⌊R ^ 2 * T⌋₊ j Y ∂(Sandpile.centeredMassLaw d ν))| ≤
              C / (δ * R ^ 2) *
                (∑ r ∈ Finset.range (i + 1), ∑ h ∈ Finset.range (j + 1),
                  Set.indicator {p : ℕ × ℕ | X p.1 = Y p.2} (fun _ => (1 : ℝ)) (r, h)) +
                εfun R) :
    let Z : ℝ → (Sandpile.Site d → ℝ) → (Sandpile.Continuum.Space d → ℝ) → ℝ :=
      fun R σ φ => R ^ (((d : ℝ) - 4) / 2) *
        Sandpile.Continuum.latticePairing R
          (fun x => Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
            Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
            ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
              q R j * (Sandpile.avg^[j] (Sandpile.scenery d σ)) x) φ
    (∀ φ : Sandpile.Continuum.Space d → ℝ, Sandpile.Continuum.IsTestFn Set.univ φ →
      (∀ R : ℝ, MemLp (fun σ => Z R σ φ) 2 (Sandpile.centeredMassLaw d ν)) ∧
      Tendsto (fun R : ℝ => ∫ σ, (Z R σ φ) ^ 2 ∂(Sandpile.centeredMassLaw d ν))
        atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ => eLpNorm (fun σ => Z R σ φ) 2 (Sandpile.centeredMassLaw d ν))
        atTop (𝓝 0)) ∧
    ∀ s : ℝ, ((d : ℝ) - 4) / 2 < s →
      ∀ D : Set (Sandpile.Continuum.Space d), Sandpile.Continuum.IsDomain D →
        ∀ ε : ℝ, 0 < ε →
          (∀ R : ℝ, MeasurableSet {σ | ENNReal.ofReal ε <
            Sandpile.Continuum.negSobolevNorm d s D (Z R σ)}) ∧
          Tendsto (fun R : ℝ => ((Sandpile.centeredMassLaw d ν)
            {σ | ENNReal.ofReal ε < Sandpile.Continuum.negSobolevNorm d s D (Z R σ)}).toReal)
            atTop (𝓝 0) := by
  dsimp only
  have hLp : MemLp (id : ℝ → ℝ) 2 ν :=
    (evariance_lt_top_iff_memLp measurable_id.aestronglyMeasurable).mp hvar'
  have hd1 : 1 ≤ d := by omega
  obtain ⟨htest, htail⟩ := Sandpile.dgt4_linearization_from_survival d hd ν hatom hmean
    hvar hvar' T hT q hq hsurvival hcov
  constructor
  · intro φ hφ
    have hmem := fun R : ℝ =>
      Sandpile.Support.memLp_two_odometer_error_pairing d hd1 ν hLp T R (q R) φ hφ
    refine ⟨hmem, htest φ hφ, ?_⟩
    exact Sandpile.Support.tendsto_eLpNorm_of_tendsto_integral_sq _ _
      (fun R => (hmem R).aestronglyMeasurable) (fun R => (hmem R).integrable_sq) (htest φ hφ)
  · intro s hs D hD ε hε
    exact ⟨fun R => Sandpile.Support.measurableSet_negSobolevNorm_odometer_error_gt
      ν T R s ε q D, htail s hs D hD ε hε⟩
