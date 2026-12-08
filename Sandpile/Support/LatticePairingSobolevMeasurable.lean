module

public import Sandpile.Support.ContWeightedLimit
public import Sandpile.Support.TightWeightedMembrane
public import Sandpile.Support.LinStationary
public import Sandpile.Support.SceneryBridge

@[expose] public section

/-!
# Measurability of lattice-pairing Sobolev norms

A lattice pairing against a compactly supported test function depends continuously on finitely
many field coordinates. Its negative Sobolev norm is consequently lower semicontinuous on the
product space, and the norm of the rescaled odometer error is measurable.
-/

open MeasureTheory Topology
open scoped ENNReal

namespace Sandpile.Support

open Sandpile.Continuum

variable {d : ℕ}

/-- Pairing against a test function is continuous on the product of lattice coordinates. -/
theorem continuous_latticePairing (R : ℝ) {D : Set (Space d)} {φ : Space d → ℝ}
    (hφ : IsTestFn D φ) :
    Continuous (fun f : Site d → ℝ => latticePairing R f φ) := by
  have hφ' : IsTestFn Set.univ φ := ⟨hφ.1, hφ.2.1, Set.subset_univ _⟩
  obtain ⟨_, L, _, _, _, hL, hint⟩ := exists_bound_of_isTestFn hφ'
  have hs : ∀ z : Space d, φ z ≠ 0 →
      (fun i => ⌊R * z i⌋) ∈ supportBox d R L :=
    fun z hz => floor_mem_boxFinset R z (hL z hz)
  have heq : (fun f : Site d → ℝ => latticePairing R f φ) =
      fun f => ∑ x ∈ supportBox d R L, f x * cellMass R φ x :=
    funext fun f => latticePairing_eq_sum R f φ hint _ hs
  rw [heq]
  exact continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const

/-- The negative Sobolev norm of a scaled lattice pairing is lower semicontinuous. -/
theorem lowerSemicontinuous_negSobolevNorm_latticePairing
    (R s c : ℝ) (D : Set (Space d)) :
    LowerSemicontinuous (fun f : Site d → ℝ =>
      negSobolevNorm d s D (fun φ => c * latticePairing R f φ)) := by
  let A := {φ : Space d → ℝ // IsTestFn D φ ∧ sobolevNormSq d s φ ≤ 1}
  have heq : ∀ f : Site d → ℝ,
      negSobolevNorm d s D (fun φ => c * latticePairing R f φ) =
        ⨆ φ : A, ENNReal.ofReal |c * latticePairing R f φ.1| := by
    intro f
    apply le_antisymm
    · apply sSup_le
      rintro v ⟨φ, ht, hn, rfl⟩
      exact le_iSup (fun φ : A => ENNReal.ofReal |c * latticePairing R f φ.1|) ⟨φ, ht, hn⟩
    · apply iSup_le
      rintro ⟨φ, ht, hn⟩
      exact le_sSup ⟨φ, ht, hn, rfl⟩
  simp_rw [heq]
  refine lowerSemicontinuous_iSup fun φ => ?_
  exact (ENNReal.continuous_ofReal.comp
    ((continuous_latticePairing R φ.2.1).const_mul c).abs).lowerSemicontinuous

/-- The negative Sobolev norm of a scaled lattice pairing is product measurable. -/
theorem measurable_negSobolevNorm_latticePairing (R s c : ℝ) (D : Set (Space d)) :
    Measurable (fun f : Site d → ℝ =>
      negSobolevNorm d s D (fun φ => c * latticePairing R f φ)) :=
  (lowerSemicontinuous_negSobolevNorm_latticePairing R s c D).measurable

/-- The rescaled odometer-minus-weighted-scenery error has a measurable Sobolev norm. -/
theorem measurable_negSobolevNorm_odometer_error
    (ν : Measure ℝ) (T R s : ℝ) (q : ℝ → ℕ → ℝ) (D : Set (Space d)) :
    Measurable (fun σ : Site d → ℝ =>
      negSobolevNorm d s D (fun φ => R ^ (((d : ℝ) - 4) / 2) *
        latticePairing R
          (fun x => odometer σ ⌊R ^ 2 * T⌋₊ x -
            meanOdometer (centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
            ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
              q R j * (avg^[j] (scenery d σ)) x) φ)) := by
  apply (measurable_negSobolevNorm_latticePairing R s _ D).comp
  apply measurable_pi_iff.mpr
  intro x
  exact ((Sandpile.measurable_odometer _ x).sub measurable_const).sub
    ((measurable_weightedField (q R) ⌊R ^ 2 * T⌋₊ x).comp (measurable_scenery d))

/-- The strict norm threshold event in the linearization theorem is measurable. -/
theorem measurableSet_negSobolevNorm_odometer_error_gt
    (ν : Measure ℝ) (T R s ε : ℝ) (q : ℝ → ℕ → ℝ) (D : Set (Space d)) :
    MeasurableSet {σ : Site d → ℝ | ENNReal.ofReal ε <
      negSobolevNorm d s D (fun φ => R ^ (((d : ℝ) - 4) / 2) *
        latticePairing R
          (fun x => odometer σ ⌊R ^ 2 * T⌋₊ x -
            meanOdometer (centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
            ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
              q R j * (avg^[j] (scenery d σ)) x) φ)} :=
  measurableSet_lt measurable_const (measurable_negSobolevNorm_odometer_error ν T R s q D)

end Sandpile.Support
