module

public import Sandpile.Support.ContCovKappa
public import Sandpile.Continuum.DomainSobolev.Domain
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Sandpile.Support.ContHighNonconvergence

@[expose] public section

/-! # Covariance of the weighted membrane law -/

section

/-! # Mass and positivity of the time-weighted membrane kernel -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- The two-time kernel used literally in the paper's weighted covariance. -/
noncomputable def weightedMembraneKernel (d : ℕ) (κ T : ℝ) (x y : Space d) : ℝ :=
  ∫ r in Ioo (0 : ℝ) T, ∫ r' in Ioo (0 : ℝ) T,
    (1 - r / T) ^ κ * (1 - r' / T) ^ κ * heatKernelBM d (r + r') x y

theorem measurable_weightedMembraneKernel (d : ℕ) (κ T : ℝ) :
    Measurable (Function.uncurry (weightedMembraneKernel d κ T)) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  have h :
      Measurable (fun p : ((Space d × Space d) × ℝ) × ℝ =>
        (1 - p.1.2 / T) ^ κ * (1 - p.2 / T) ^ κ *
          heatKernelBM d (p.1.2 + p.2) p.1.1.1 p.1.1.2) := by
    unfold heatKernelBM
    fun_prop
  exact ((h.stronglyMeasurable.integral_prod_right' (ν := ν)).integral_prod_right' (ν := ν)).measurable

theorem weightedMembraneKernel_nonneg {d : ℕ} {κ T : ℝ} (hT : 0 < T)
    (x y : Space d) : 0 ≤ weightedMembraneKernel d κ T x y := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r' hr'
  have hbase₁ := (Sandpile.Support.membraneWeight_base_mem hT hr.1 hr.2).1
  have hbase₂ := (Sandpile.Support.membraneWeight_base_mem hT hr'.1 hr'.2).1
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hbase₁.le _) (Real.rpow_nonneg hbase₂.le _))
    (Sandpile.Support.heatKernelBM_nonneg d (by linarith [hr.1, hr'.1]) x y)

theorem weightedMembraneKernel_comm {d : ℕ} (κ T : ℝ) (x y : Space d) :
    weightedMembraneKernel d κ T x y = weightedMembraneKernel d κ T y x := by
  unfold weightedMembraneKernel
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun r' => ?_
  dsimp only
  rw [Sandpile.Support.heatKernelBM_symm d _ x y]

private theorem ofReal_integral_le_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (h : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hf h).le
  · rw [integral_undef hf, ENNReal.ofReal_zero]
    exact zero_le

/-- The row mass of the literal time-weighted kernel is at most T². -/
theorem lintegral_weightedMembraneKernel_le {d : ℕ} (hd : 1 ≤ d) {κ T : ℝ}
    (hT : 0 < T) (hκ : 0 ≤ κ) (x : Space d) :
    (∫⁻ y : Space d, ENNReal.ofReal (weightedMembraneKernel d κ T x y)) ≤
      ENNReal.ofReal T ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  let w (r : ℝ) := (1 - r / T) ^ κ
  let F (y : Space d) (r r' : ℝ) :=
    ENNReal.ofReal (w r * w r' * heatKernelBM d (r + r') x y)
  have hF : Measurable (fun p : ((Space d × ℝ) × ℝ) => F p.1.1 p.1.2 p.2) := by
    unfold F w heatKernelBM
    fun_prop
  have hdom (y : Space d) : ENNReal.ofReal (weightedMembraneKernel d κ T x y) ≤
      ∫⁻ r, (∫⁻ r', F y r r' ∂ν) ∂ν := by
    have hinner (r : ℝ) (hr : r ∈ Ioo 0 T) :
        ∀ᵐ r' ∂ν, 0 ≤ w r * w r' * heatKernelBM d (r + r') x y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r' hr'
      have h₁ := (Sandpile.Support.membraneWeight_base_mem hT hr.1 hr.2).1
      have h₂ := (Sandpile.Support.membraneWeight_base_mem hT hr'.1 hr'.2).1
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h₁.le _) (Real.rpow_nonneg h₂.le _))
        (Sandpile.Support.heatKernelBM_nonneg d (by linarith [hr.1, hr'.1]) x y)
    refine (ofReal_integral_le_lintegral ν _ ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact integral_nonneg_of_ae (hinner r hr)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact ofReal_integral_le_lintegral ν _ (hinner r hr)
  have hswap₁ : (∫⁻ y : Space d, ∫⁻ r, (∫⁻ r', F y r r' ∂ν) ∂ν) =
      ∫⁻ r, (∫⁻ y : Space d, ∫⁻ r', F y r r' ∂ν) ∂ν :=
    lintegral_lintegral_swap (f := fun y r => ∫⁻ r', F y r r' ∂ν)
      (hF.lintegral_prod_right' (ν := ν)).aemeasurable
  have hswap₂ (r : ℝ) : (∫⁻ y : Space d, ∫⁻ r', F y r r' ∂ν) =
      ∫⁻ r', (∫⁻ y : Space d, F y r r') ∂ν := by
    apply lintegral_lintegral_swap
    have hmap : Measurable (fun q : Space d × ℝ => ((q.1, r), q.2)) := by fun_prop
    exact (hF.comp hmap).aemeasurable
  have hrow (r r' : ℝ) (hr : r ∈ Ioo 0 T) (hr' : r' ∈ Ioo 0 T) :
      (∫⁻ y : Space d, F y r r') ≤ 1 := by
    have hb₁ := Sandpile.Support.membraneWeight_base_mem hT hr.1 hr.2
    have hb₂ := Sandpile.Support.membraneWeight_base_mem hT hr'.1 hr'.2
    have hp : 0 < r + r' := by linarith [hr.1, hr'.1]
    have hle : w r * w r' ≤ 1 := by
      have h₁ := Real.rpow_le_one hb₁.1.le hb₁.2.le hκ
      have h₂ := Real.rpow_le_one hb₂.1.le hb₂.2.le hκ
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hb₂.1.le _) h₁).trans h₂
    calc
      _ ≤ ∫⁻ y : Space d, ENNReal.ofReal (heatKernelBM d (r + r') x y) := by
        apply lintegral_mono
        intro y
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
          (Sandpile.Support.heatKernelBM_nonneg d hp.le x y) hle)
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (Sandpile.Support.integrable_heatKernelBM hd hp x)
          (Filter.Eventually.of_forall fun y => Sandpile.Support.heatKernelBM_nonneg d hp.le x y),
          Sandpile.Support.integral_heatKernelBM_eq_one hd hp x, ENNReal.ofReal_one]
  calc
    _ ≤ ∫⁻ y : Space d, ∫⁻ r, (∫⁻ r', F y r r' ∂ν) ∂ν := lintegral_mono hdom
    _ = ∫⁻ r, (∫⁻ r', (∫⁻ y : Space d, F y r r') ∂ν) ∂ν :=
      hswap₁.trans (lintegral_congr hswap₂)
    _ ≤ ∫⁻ r, (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂ν) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r' hr'
      exact hrow r r' hr hr'
    _ = _ := by simp [ν, Real.volume_Ioo, pow_two]

end Sandpile.Continuum

end

section

/-! # Polarization of the actual membrane covariance on test functions -/

open MeasureTheory Set LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

private noncomputable def membraneCovIntegrand {d : ℕ} (κ T : ℝ)
    (φ ψ : Space d → ℝ) (p : Space d × Space d) : ℝ :=
  φ p.1 * ψ p.2 * weightedMembraneKernel d κ T p.1 p.2

/-- Products of two compact tests with the literal weighted kernel are absolutely integrable. -/
private theorem integrable_membraneCovIntegrand {d : ℕ} (hd : 1 ≤ d) {T κ : ℝ}
    (hT : 0 < T) (hκ : 0 ≤ κ) {D : Set (Space d)} (φ ψ : testFnSubmodule D) :
    Integrable (membraneCovIntegrand κ T φ.1 ψ.1)
      ((volume : Measure (Space d)).prod volume) := by
  have hφ : Integrable φ.1 (volume : Measure (Space d)) :=
    φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
  obtain ⟨C, hC⟩ := ψ.property.1.continuous.bounded_above_of_compact_support ψ.property.2.1
  have hK := measurable_weightedMembraneKernel d κ T
  have ht : Measurable (membraneCovIntegrand κ T φ.1 ψ.1) :=
    ((φ.property.1.continuous.measurable.comp measurable_fst).mul
      (ψ.property.1.continuous.measurable.comp measurable_snd)).mul hK
  refine ⟨ht.aestronglyMeasurable, ?_⟩
  let F : Space d × Space d → ℝ≥0∞ := fun p =>
    ‖φ.1 p.1‖ₑ * ENNReal.ofReal C * ENNReal.ofReal (weightedMembraneKernel d κ T p.1 p.2)
  have hF : Measurable F :=
    (((φ.property.1.continuous.measurable.comp measurable_fst).enorm).mul measurable_const).mul
      (ENNReal.measurable_ofReal.comp hK)
  have hle (p : Space d × Space d) : ‖membraneCovIntegrand κ T φ.1 ψ.1 p‖ₑ ≤ F p := by
    dsimp only [membraneCovIntegrand, F]
    rw [← ofReal_norm, norm_mul, norm_mul,
      Real.norm_of_nonneg (weightedMembraneKernel_nonneg hT p.1 p.2),
      ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hC p.2)) _) _
  let M := ENNReal.ofReal T ^ 2
  have hbound : (∫⁻ p, F p ∂(volume : Measure (Space d)).prod volume) ≤
      (∫⁻ x : Space d, ‖φ.1 x‖ₑ) * (ENNReal.ofReal C * M) := by
    rw [lintegral_prod _ hF.aemeasurable, ← lintegral_mul_const' _ _ (by finiteness)]
    apply lintegral_mono
    intro x
    have hv : ‖φ.1 x‖ₑ * ENNReal.ofReal C ≠ ∞ :=
      ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top
    change (∫⁻ y : Space d, (‖φ.1 x‖ₑ * ENNReal.ofReal C) *
      ENNReal.ofReal (weightedMembraneKernel d κ T x y)) ≤ ‖φ.1 x‖ₑ * (ENNReal.ofReal C * M)
    rw [lintegral_const_mul' _ _ hv, ← mul_assoc]
    exact mul_le_mul_right (lintegral_weightedMembraneKernel_le hd hT hκ x) _
  refine ((lintegral_mono hle).trans hbound).trans_lt ?_
  exact ENNReal.mul_lt_top hφ.hasFiniteIntegral (by finiteness)

/-- On actual tests the printed iterated integrals equal one joint absolutely integrable integral. -/
private theorem weightedMembraneCov_eq_integral_prod {d : ℕ} (hd : 1 ≤ d) {T κ : ℝ}
    (hT : 0 < T) (hκ : 0 ≤ κ) {D : Set (Space d)}
    (v : ℝ) (φ ψ : testFnSubmodule D) :
    weightedMembraneCov d v κ T φ.1 ψ.1 =
      v * ∫ p, membraneCovIntegrand κ T φ.1 ψ.1 p
        ∂(volume : Measure (Space d)).prod volume := by
  unfold weightedMembraneCov
  simp only [Sandpile.Support.intervalIntegral_to_Ioo hT.le]
  congr 1
  exact (integral_prod _ (integrable_membraneCovIntegrand hd hT hκ φ ψ)).symm

/-- The printed weighted covariance polarizes on the same compact test space. -/
theorem weightedMembraneCov_add_self {d : ℕ} (hd : 1 ≤ d) {T κ : ℝ}
    (hT : 0 < T) (hκ : 0 ≤ κ) {D : Set (Space d)}
    (v : ℝ) (φ ψ : testFnSubmodule D) :
    weightedMembraneCov d v κ T (φ + ψ).1 (φ + ψ).1 =
      weightedMembraneCov d v κ T φ.1 φ.1 +
        2 * weightedMembraneCov d v κ T φ.1 ψ.1 +
        weightedMembraneCov d v κ T ψ.1 ψ.1 := by
  let μ : Measure (Space d × Space d) := volume.prod volume
  let K (f g : testFnSubmodule D) := membraneCovIntegrand κ T f.1 g.1
  have hint (f g : testFnSubmodule D) : Integrable (K f g) μ :=
    integrable_membraneCovIntegrand hd hT hκ f g
  have hsymm : (∫ p, K ψ φ p ∂μ) = ∫ p, K φ ψ p ∂μ := by
    calc
      _ = ∫ p : Space d × Space d, K φ ψ p.swap ∂μ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun p => ?_
        change ψ.1 p.1 * φ.1 p.2 * weightedMembraneKernel d κ T p.1 p.2 =
          φ.1 p.2 * ψ.1 p.1 * weightedMembraneKernel d κ T p.2 p.1
        rw [weightedMembraneKernel_comm κ T p.1 p.2, mul_comm (ψ.1 p.1)]
      _ = _ := integral_prod_swap (K φ ψ)
  have hsplit : (∫ p, K (φ + ψ) (φ + ψ) p ∂μ) =
      (∫ p, K φ φ p ∂μ) + 2 * (∫ p, K φ ψ p ∂μ) + ∫ p, K ψ ψ p ∂μ := by
    calc
      _ = ∫ p, ((K φ φ p + K φ ψ p) + K ψ φ p) + K ψ ψ p ∂μ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun p => ?_
        simp only [K, membraneCovIntegrand, Submodule.coe_add, Pi.add_apply]
        ring
      _ = (∫ p, (K φ φ + K φ ψ + K ψ φ) p ∂μ) + ∫ p, K ψ ψ p ∂μ :=
        integral_add (((hint φ φ).add (hint φ ψ)).add (hint ψ φ)) (hint ψ ψ)
      _ = ((∫ p, (K φ φ + K φ ψ) p ∂μ) + ∫ p, K ψ φ p ∂μ) + ∫ p, K ψ ψ p ∂μ :=
        congrArg (· + ∫ p, K ψ ψ p ∂μ) (integral_add ((hint φ φ).add (hint φ ψ)) (hint ψ φ))
      _ = _ := by
        have hfirst : (∫ p, (K φ φ + K φ ψ) p ∂μ) = (∫ p, K φ φ p ∂μ) + ∫ p, K φ ψ p ∂μ :=
          integral_add (hint φ φ) (hint φ ψ)
        rw [hfirst, hsymm]
        ring
  simp only [weightedMembraneCov_eq_integral_prod hd hT hκ v]
  change v * (∫ p, K (φ + ψ) (φ + ψ) p ∂μ) = _
  rw [hsplit]
  dsimp [μ, K]
  ring

end Sandpile.Continuum

end

section

/-! # Gaussian laws of finite Sobolev test evaluations -/

open MeasureTheory ProbabilityTheory LatticeProb.Sobolev
open scoped BigOperators NNReal

namespace Sandpile.Continuum

variable {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))

noncomputable local instance : MeasurableSpace (domainSobolevZero hs D →L[ℝ] ℝ) := borel _
local instance : BorelSpace (domainSobolevZero hs D →L[ℝ] ℝ) := ⟨rfl⟩

/-- A finite family of test evaluations is continuous on the strong dual. -/
theorem continuous_domain_test_evaluations {n : ℕ} (ψ : Fin n → testFnSubmodule D) :
    Continuous (fun U : domainSobolevZero hs D →L[ℝ] ℝ =>
      fun i => U (domainTestMapZero hs D (ψ i))) := by
  apply continuous_pi
  intro i
  exact (ContinuousLinearMap.apply ℝ ℝ (domainTestMapZero hs D (ψ i))).continuous

/-- Scalar Gaussian test laws imply the joint Gaussian law of any finite evaluations. -/
theorem isGaussian_map_domain_test_evaluations
    (μ : Measure (domainSobolevZero hs D →L[ℝ] ℝ))
    (v : testFnSubmodule D → ℝ≥0)
    (hμ : ∀ φ, μ.map (fun U => U (domainTestMapZero hs D φ)) = gaussianReal 0 (v φ))
    {n : ℕ} (ψ : Fin n → testFnSubmodule D) :
    IsGaussian (μ.map (fun U => fun i => U (domainTestMapZero hs D (ψ i)))) := by
  classical
  let X := fun U : domainSobolevZero hs D →L[ℝ] ℝ =>
    fun i => U (domainTestMapZero hs D (ψ i))
  have hX : Measurable X := (continuous_domain_test_evaluations hs D ψ).measurable
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  let φ : testFnSubmodule D := ∑ i, (L (Pi.single i 1)) • ψ i
  refine ⟨0, v φ, ?_⟩
  rw [Measure.map_map L.continuous.measurable hX]
  have heq : (fun U => L (X U)) =
      (fun U => U (domainTestMapZero hs D φ)) := by
    funext U
    have hx : X U = ∑ i, (X U i) • Pi.single i (1 : ℝ) := by
      simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
        (Finset.univ_sum_single (X U)).symm
    rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul, φ]
    simp only [X]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  change Measure.map (fun U => L (X U)) μ = _
  rw [heq, hμ φ]

/-- Every coordinate of the finite evaluation law has mean zero. -/
theorem integral_domain_test_coordinate
    (μ : Measure (domainSobolevZero hs D →L[ℝ] ℝ))
    (v : testFnSubmodule D → ℝ≥0)
    (hμ : ∀ φ, μ.map (fun U => U (domainTestMapZero hs D φ)) = gaussianReal 0 (v φ))
    {n : ℕ} (ψ : Fin n → testFnSubmodule D) (i : Fin n) :
    ∫ x, x i ∂(μ.map (fun U => fun j => U (domainTestMapZero hs D (ψ j)))) = 0 := by
  let X := fun U : domainSobolevZero hs D →L[ℝ] ℝ =>
    fun j => U (domainTestMapZero hs D (ψ j))
  have hX : Measurable X := (continuous_domain_test_evaluations hs D ψ).measurable
  have hi : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
  rw [integral_map hX.aemeasurable hi.aestronglyMeasurable]
  have heval : Measurable (fun U : domainSobolevZero hs D →L[ℝ] ℝ =>
      U (domainTestMapZero hs D (ψ i))) :=
    (ContinuousLinearMap.apply ℝ ℝ (domainTestMapZero hs D (ψ i))).continuous.measurable
  change (∫ U, U (domainTestMapZero hs D (ψ i)) ∂μ) = 0
  calc
    _ = ∫ x : ℝ, x ∂(μ.map (fun U => U (domainTestMapZero hs D (ψ i)))) := by
      symm
      simpa only [id_eq] using
        (integral_map heval.aemeasurable (stronglyMeasurable_id.aestronglyMeasurable))
    _ = 0 := by rw [hμ (ψ i), integral_id_gaussianReal]

end Sandpile.Continuum

end

section

/-! # The original covariance of the actual domain Gaussian law -/

open MeasureTheory ProbabilityTheory LatticeProb.Sobolev
open scoped ENNReal NNReal

namespace Sandpile.Continuum

variable {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))

noncomputable local instance : MeasurableSpace (domainSobolevZero hs D →L[ℝ] ℝ) := borel _
local instance : BorelSpace (domainSobolevZero hs D →L[ℝ] ℝ) := ⟨rfl⟩

/-- For every pair of compact tests, the covariance of the actual limiting
evaluations is the printed two-space, two-time weighted membrane kernel. -/
theorem covariance_domain_test_evaluations
    (hd : 1 ≤ d) {T κ v : ℝ} (hT : 0 < T) (hκ : 0 ≤ κ) (hv : 0 ≤ v)
    (hLCLT : Sandpile.External.LocalCLT) (hHK : Sandpile.External.HeatKernelBounds)
    (μ : Measure (domainSobolevZero hs D →L[ℝ] ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ φ : testFnSubmodule D, μ.map (fun U => U (domainTestMapZero hs D φ)) =
      gaussianReal 0 (Real.toNNReal (weightedMembraneCov d v κ T φ.1 φ.1)))
    (φ ψ : testFnSubmodule D) :
    covariance (fun U => U (domainTestMapZero hs D φ))
      (fun U => U (domainTestMapZero hs D ψ)) μ = weightedMembraneCov d v κ T φ.1 ψ.1 := by
  let X (f : testFnSubmodule D) : (domainSobolevZero hs D →L[ℝ] ℝ) → ℝ :=
    fun U => U (domainTestMapZero hs D f)
  have hX (f : testFnSubmodule D) : Measurable (X f) :=
    (ContinuousLinearMap.apply ℝ ℝ (domainTestMapZero hs D f)).continuous.measurable
  have hmem (f : testFnSubmodule D) : MemLp (X f) 2 μ := by
    have h : MemLp (id : ℝ → ℝ) 2 (μ.map (X f)) := by
      rw [hμ f]
      exact memLp_id_gaussianReal' 2 (by norm_num)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hX f).aemeasurable).mp h
  have hvar (f : testFnSubmodule D) : variance (X f) μ = weightedMembraneCov d v κ T f.1 f.1 := by
    have ht : IsTestFn Set.univ f.1 := ⟨f.property.1, f.property.2.1, Set.subset_univ _⟩
    have hn := Sandpile.Support.weightedMembraneCov_nonneg hLCLT hHK hd hκ hT hv f.1 ht
    rw [← variance_id_map (hX f).aemeasurable, hμ f, variance_id_gaussianReal,
      Real.coe_toNNReal _ hn]
  have hsum : X (φ + ψ) = X φ + X ψ := by
    funext U
    simp only [X, Pi.add_apply, map_add]
  have hp := weightedMembraneCov_add_self hd hT hκ v φ ψ
  have h := hvar (φ + ψ)
  rw [hsum, variance_add (hmem φ) (hmem ψ), hvar φ, hvar ψ, hp] at h
  linarith

end Sandpile.Continuum

end
