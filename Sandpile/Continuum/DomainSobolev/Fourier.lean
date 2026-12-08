module

public import LatticeProb.Analysis.Sobolev.DualityAssembly
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import LatticeProb.Analysis.Sobolev.TestFn
public import LatticeProb.Analysis.Sobolev.TestFnSub
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.InnerProductSpace.Subspace

@[expose] public section

/-! # Weighted Fourier Sobolev spaces -/

section

/-! Compactly supported smooth functions have finite Fourier Sobolev norm. -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal NNReal FourierTransform SchwartzMap

/-- Every compactly supported smooth function has finite Fourier Sobolev norm. -/
theorem isTestFn_sobolevNormSq_lt_top {d : ℕ} {D : Set (Space d)}
    {φ : Space d → ℝ} (hφ : IsTestFn D φ) (s : ℝ) :
    sobolevNormSq d s φ < ⊤ := by
  let f : 𝓢(Space d, ℂ) := (hφ.2.1.comp_left (show Complex.ofRealCLM 0 = 0 from rfl)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ.1)
  let a : Space d →L[ℝ] Space d := (2 * Real.pi) • ContinuousLinearMap.id ℝ (Space d)
  let w : Space d → ℝ := fun ξ => (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2)
  have hw : w.HasTemperateGrowth := by
    have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space d) (s / 2)).comp a.hasTemperateGrowth
    simpa only [Function.comp_def, a, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using h
  let g : 𝓢(Space d, ℂ) := SchwartzMap.smulLeftCLM ℂ w (𝓕 f)
  have hg (ξ : Space d) : g ξ = w ξ • 𝓕 (fun x => (φ x : ℂ)) ξ := by
    rw [show g = SchwartzMap.smulLeftCLM ℂ w (𝓕 f) from rfl,
      SchwartzMap.smulLeftCLM_apply_apply hw, SchwartzMap.fourier_coe]
    rfl
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (Space d)))
    (p := (2 : ℝ≥0)) (by norm_num) g.continuous.aestronglyMeasurable
  have heq : sobolevNormSq d s φ = (eLpNorm g 2 volume) ^ 2 := by
    unfold sobolevNormSq
    calc
      _ = ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun ξ => ?_
        have hW : w ξ * w ξ = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s := by
          dsimp [w]
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (2 * Real.pi * ‖ξ‖) ^ 2)]
          congr 1
          ring
        rw [hg, ENNReal.rpow_two, ← ofReal_norm, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ w ξ),
          ← ENNReal.ofReal_pow (by positivity : 0 ≤ w ξ * ‖𝓕 (fun x => (φ x : ℂ)) ξ‖)]
        congr 1
        simp only [mul_pow] at hW ⊢
        rw [← hW]
        ring
      _ = _ := by
        simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using he.symm
  rw [heq]
  exact ENNReal.pow_lt_top (g.eLpNorm_lt_top 2 volume)

end

section

/-! The finite global Sobolev norm as the norm of a weighted Fourier vector. -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal NNReal FourierTransform

namespace Sandpile.Continuum

/-- A finite Sobolev norm gives the actual weighted Fourier vector in complex L². -/
theorem exists_weightedFourier_L2 {d : ℕ} (s : ℝ) {f : Space d → ℝ}
    (hint : Integrable f) (hfin : sobolevNormSq d s f < ⊤) :
    ∃ u : Lp ℂ 2 (volume : Measure (Space d)),
      (u : Space d → ℂ) =ᵐ[volume]
        (fun ξ => (Real.sqrt (sobolevWeight s ξ) : ℂ) * 𝓕 (fun x => (f x : ℂ)) ξ) ∧
      ‖u‖ ^ 2 = (sobolevNormSq d s f).toReal := by
  let g : Space d → ℂ := fun ξ =>
    (Real.sqrt (sobolevWeight s ξ) : ℂ) * 𝓕 (fun x => (f x : ℂ)) ξ
  have hg : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_sobolevWeight s).sqrt).mul
      (continuous_fourier_lift hint)
  have hnorm (ξ : Space d) :
      ‖g ξ‖ = Real.sqrt (sobolevWeight s ξ) * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ := by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : (eLpNorm g 2 volume) ^ 2 = sobolevNormSq d s f := by
    have heLp := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := (2 : ℝ≥0))
      (by norm_num) hg.aestronglyMeasurable
    rw [sobolevNormSq_eq_lintegral_weight s]
    calc
      (eLpNorm g 2 volume) ^ 2 = ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) := by
        simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using heLp
      _ = _ := by
        refine lintegral_congr fun ξ => ?_
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
          hnorm, mul_pow, Real.sq_sqrt (sobolevWeight_nonneg s ξ)]
  have hgLp : MemLp g 2 volume := by
    apply memLp_iff.2
    apply lt_top_iff_ne_top.2
    intro htop
    apply hfin.ne
    simpa [htop] using hsq.symm
  refine ⟨hgLp.toLp g, hgLp.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp g hgLp, pow_two, ← ENNReal.toReal_mul, ← pow_two, hsq]

end Sandpile.Continuum

end

section

/-! The weighted Fourier transform of compactly supported smooth real functions. -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform

namespace Sandpile.Continuum

/-- The real vector space of test functions supported in the given set. -/
def testFnSubmodule {d : ℕ} (D : Set (Space d)) : Submodule ℝ (Space d → ℝ) where
  carrier := {φ | IsTestFn D φ}
  zero_mem' := by
    refine ⟨contDiff_const, ?_, ?_⟩
    · simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Space d → ℝ))
    · simp
  add_mem' := by
    intro f g hf hg
    change IsTestFn D (fun x => f x + g x)
    simpa only [sub_neg_eq_add, neg_one_mul] using hf.sub (hg.const_mul (-1))
  smul_mem' := by
    intro c f hf
    exact hf.const_mul c

@[simp] theorem mem_testFnSubmodule {d : ℕ} {D : Set (Space d)} {φ : Space d → ℝ} :
    φ ∈ testFnSubmodule D ↔ IsTestFn D φ := Iff.rfl

private theorem test_integrable {d : ℕ} {D : Set (Space d)} {φ : Space d → ℝ}
    (h : IsTestFn D φ) : Integrable φ :=
  h.1.continuous.integrable_of_hasCompactSupport h.2.1

private noncomputable def weightedFourierVector {d : ℕ} {D : Set (Space d)}
    (s : ℝ) (φ : testFnSubmodule D) : Lp ℂ 2 (volume : Measure (Space d)) :=
  Classical.choose (exists_weightedFourier_L2 s (test_integrable φ.property)
    (isTestFn_sobolevNormSq_lt_top φ.property s))

private theorem weightedFourierVector_spec {d : ℕ} {D : Set (Space d)}
    (s : ℝ) (φ : testFnSubmodule D) :
    (weightedFourierVector s φ : Space d → ℂ) =ᵐ[volume]
      (fun ξ => (Real.sqrt (sobolevWeight s ξ) : ℂ) * 𝓕 (fun x => (φ.1 x : ℂ)) ξ) ∧
    ‖weightedFourierVector s φ‖ ^ 2 = (sobolevNormSq d s φ.1).toReal :=
  Classical.choose_spec (exists_weightedFourier_L2 s (test_integrable φ.property)
    (isTestFn_sobolevNormSq_lt_top φ.property s))

/-- The weighted Fourier transform as a real-linear map into complex L². -/
noncomputable def weightedFourierTestMap {d : ℕ} (D : Set (Space d)) (s : ℝ) :
    testFnSubmodule D →ₗ[ℝ] Lp ℂ 2 (volume : Measure (Space d)) where
  toFun := weightedFourierVector s
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [(weightedFourierVector_spec s (f + g)).1,
      (weightedFourierVector_spec s f).1, (weightedFourierVector_spec s g).1,
      Lp.coeFn_add (weightedFourierVector s f) (weightedFourierVector s g)] with ξ hfg hf hg ha
    rw [hfg, ha]
    simp only [Pi.add_apply]
    rw [hf, hg]
    have hfint : Integrable (fun x => (f.1 x : ℂ)) := (test_integrable f.property).ofReal
    have hgint : Integrable (fun x => (g.1 x : ℂ)) := (test_integrable g.property).ofReal
    have h : 𝓕 ((fun x => (f.1 x : ℂ)) + (fun x => (g.1 x : ℂ))) =
        𝓕 (fun x => (f.1 x : ℂ)) + 𝓕 (fun x => (g.1 x : ℂ)) :=
      VectorFourier.fourierIntegral_add (μ := volume) (L := innerₗ (Space d))
        Real.continuous_fourierChar continuous_inner hfint hgint
    have heq : (fun x => (((f + g).1 x : ℝ) : ℂ)) =
        (fun x => (f.1 x : ℂ)) + (fun x => (g.1 x : ℂ)) := by
      ext x
      simp
    rw [heq, h]
    simp only [Pi.add_apply, mul_add]
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [(weightedFourierVector_spec s (c • f)).1,
      (weightedFourierVector_spec s f).1,
      Lp.coeFn_smul c (weightedFourierVector s f)] with ξ hcf hf hc
    simp only [RingHom.id_apply]
    rw [hcf, hc]
    simp only [Pi.smul_apply]
    rw [hf]
    have heq : (fun x => (((c • f).1 x : ℝ) : ℂ)) =
        (c : ℂ) • (fun x => (f.1 x : ℂ)) := by
      ext x
      simp [smul_eq_mul]
    rw [heq]
    change _ = c • _
    have h : 𝓕 ((c : ℂ) • (fun x => (f.1 x : ℂ))) =
        (c : ℂ) • 𝓕 (fun x => (f.1 x : ℂ)) :=
      VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
        (innerₗ (Space d)) (fun x => (f.1 x : ℂ)) (c : ℂ)
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring

/-- The representative of the weighted Fourier map is the expected Fourier multiplier. -/
theorem weightedFourierTestMap_ae {d : ℕ} (D : Set (Space d)) (s : ℝ)
    (φ : testFnSubmodule D) :
    (weightedFourierTestMap D s φ : Space d → ℂ) =ᵐ[volume]
      (fun ξ => (Real.sqrt (sobolevWeight s ξ) : ℂ) * 𝓕 (fun x => (φ.1 x : ℂ)) ξ) :=
  (weightedFourierVector_spec s φ).1

/-- The squared L² norm equals the finite Fourier Sobolev norm. -/
theorem weightedFourierTestMap_norm_sq {d : ℕ} (D : Set (Space d)) (s : ℝ)
    (φ : testFnSubmodule D) :
    ‖weightedFourierTestMap D s φ‖ ^ 2 = (sobolevNormSq d s φ.1).toReal :=
  (weightedFourierVector_spec s φ).2


end Sandpile.Continuum

end

section

/-! # Physical-space representation of Fourier Sobolev vectors -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform

namespace Sandpile.Continuum

private theorem norm_inverseWeight_le_one {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ξ : Space d) : ‖(sobolevWeight (-s / 2) ξ : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sobolevWeight_nonneg _ _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (sq_nonneg (2 * Real.pi * ‖ξ‖))) (by linarith)

private theorem memLp_inverseWeight (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ξ : Space d => (sobolevWeight (-s / 2) ξ : ℂ)) ∞ volume := by
  exact memLp_top_of_bound
    (Complex.continuous_ofReal.comp (continuous_sobolevWeight (-s / 2))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_inverseWeight_le_one hs))

/-- Remove the Fourier weight and apply the inverse (L²) Fourier transform. -/
noncomputable def physicalL2 (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Space d)) :=
  (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
      ((memLp_inverseWeight d hs).toLp _))

/-- The physical L² norm is bounded by the nonnegative-order Fourier norm. -/
theorem norm_physicalL2_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) : ‖physicalL2 d hs u‖ ≤ ‖u‖ := by
  let w := (memLp_inverseWeight d hs).toLp
    (fun ξ : Space d => (sobolevWeight (-s / 2) ξ : ℂ))
  let M := ContinuousLinearMap.mul ℂ ℂ
  have hw : ‖w‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top (memLp_inverseWeight d hs).aestronglyMeasurable]
    have h := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure (Space d)))
      (Filter.Eventually.of_forall (norm_inverseWeight_le_one hs))
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  change ‖(Lp.fourierTransformₗᵢ (Space d) ℂ).symm (M.holder 2 w u)‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  calc
    ‖M.holder 2 w u‖ ≤ ‖M‖ * ‖w‖ * ‖u‖ := M.norm_holder_apply_apply_le (r := (2 : ℝ≥0∞)) w u
    _ ≤ 1 * 1 * ‖u‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le ℂ ℂ
    _ = ‖u‖ := by simp

/-- Decoding the weighted Fourier transform of an integrable square-integrable
function restores its physical-space (L²) equivalence class. -/
theorem physicalL2_eq_toLp {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {f : Space d → ℂ}
    (h1 : Integrable f) (h2 : MemLp f 2 volume)
    (u : Lp ℂ 2 (volume : Measure (Space d)))
    (hu : (u : Space d → ℂ) =ᵐ[volume]
      (fun ξ => (Real.sqrt (sobolevWeight s ξ) : ℂ) * 𝓕 f ξ)) :
    physicalL2 d hs u = h2.toLp f := by
  let w := (memLp_inverseWeight d hs).toLp
    (fun ξ : Space d => (sobolevWeight (-s / 2) ξ : ℂ))
  let M := ContinuousLinearMap.mul ℂ ℂ
  have hmul : M.holder 2 w u = 𝓕 (h2.toLp f) := by
    apply Lp.ext
    filter_upwards [M.coeFn_holder (r := (2 : ℝ≥0∞)) w u, (memLp_inverseWeight d hs).coeFn_toLp, hu,
      fourier_toLp_ae_eq h2 h1] with ξ hprod hw hξ hf
    rw [hprod, hf, ContinuousLinearMap.mul_apply']
    change w ξ * u ξ = 𝓕 f ξ
    rw [hw, hξ, ← mul_assoc, ← Complex.ofReal_mul]
    have hwcancel : sobolevWeight (-s / 2) ξ * Real.sqrt (sobolevWeight s ξ) = 1 := by
      unfold sobolevWeight
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      ring_nf
      simp
    rw [hwcancel, Complex.ofReal_one, one_mul]
  change 𝓕⁻ (M.holder 2 w u) = h2.toLp f
  rw [hmul]
  exact (Lp.fourierTransformₗᵢ (Space d) ℂ).symm_apply_apply _

end Sandpile.Continuum

end

section

/-! # The real Fourier Hilbert space -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform

namespace Sandpile.Continuum

/-- The imaginary part of the physical-space decoder. -/
noncomputable def physicalIm (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  (Complex.imCLM.compLpL 2 volume).comp ((physicalL2 d hs).restrictScalars ℝ)

/-- Fourier vectors whose decoded physical representative is real almost everywhere. -/
noncomputable def realFourierSpace (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Submodule ℝ (Lp ℂ 2 (volume : Measure (Space d))) := (physicalIm d hs).ker

theorem mem_realFourierSpace_iff {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    u ∈ realFourierSpace d hs ↔ ∀ᵐ x ∂(volume : Measure (Space d)),
      (physicalL2 d hs u x).im = 0 := by
  change physicalIm d hs u = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have h := Complex.imCLM.coeFn_compLpL (physicalL2 d hs u)
  change (physicalIm d hs u : Space d → ℝ) =ᵐ[volume] _ at h
  constructor
  · intro hz
    filter_upwards [h, hz] with x hx hzero
    simpa only [Pi.zero_apply, Complex.imCLM_apply] using hx.symm.trans hzero
  · intro hz
    filter_upwards [h, hz] with x hx hzero
    simpa only [Pi.zero_apply, Complex.imCLM_apply] using hx.trans hzero

theorem isClosed_realFourierSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    IsClosed (realFourierSpace d hs : Set (Lp ℂ 2 (volume : Measure (Space d)))) :=
  (physicalIm d hs).isClosed_ker

noncomputable instance realFourierSpace_innerProductSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    InnerProductSpace ℝ (realFourierSpace d hs) := by
  letI : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure (Space d))) :=
    InnerProductSpace.rclikeToReal ℂ _
  exact Submodule.innerProductSpace (realFourierSpace d hs)

instance realFourierSpace_completeSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    CompleteSpace (realFourierSpace d hs) := (isClosed_realFourierSpace hs).completeSpace_coe

instance realFourierSpace_secondCountable {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    SecondCountableTopology (realFourierSpace d hs) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℂ 2 (volume : Measure (Space d))) :=
    Lp.SecondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology (realFourierSpace d hs : Set (Lp ℂ 2 (volume : Measure (Space d))))

theorem weightedFourierTestMap_mem_realFourierSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (φ : testFnSubmodule D) :
    weightedFourierTestMap D s φ ∈ realFourierSpace d hs := by
  have h1 : Integrable (fun x => (φ.1 x : ℂ)) :=
    (φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1).ofReal
  have h2 : MemLp (fun x => (φ.1 x : ℂ)) 2 volume :=
    (φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1).ofReal
  rw [mem_realFourierSpace_iff]
  rw [physicalL2_eq_toLp hs h1 h2 _ (weightedFourierTestMap_ae D s φ)]
  filter_upwards [h2.coeFn_toLp] with x hx
  rw [hx]
  exact Complex.ofReal_im _

/-- The weighted test transform with values in the real Fourier Hilbert space. -/
noncomputable def realWeightedFourierTestMap {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) : testFnSubmodule D →ₗ[ℝ] realFourierSpace d hs :=
  (weightedFourierTestMap D s).codRestrict _ (weightedFourierTestMap_mem_realFourierSpace hs D)

theorem realWeightedFourierTestMap_norm_sq {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (φ : testFnSubmodule D) :
    ‖realWeightedFourierTestMap hs D φ‖ ^ 2 = (sobolevNormSq d s φ.1).toReal :=
  weightedFourierTestMap_norm_sq D s φ

end Sandpile.Continuum

end
