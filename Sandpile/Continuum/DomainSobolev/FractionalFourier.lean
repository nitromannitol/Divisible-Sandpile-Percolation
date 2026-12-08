module

public import Sandpile.Continuum.DomainSobolev.FractionalExterior
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import LatticeProb.Analysis.Sobolev.PlancherelPackaging
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-! # Fourier identities for fractional seminorms -/

section

/-! # The Fourier multiplier for the fractional difference seminorm -/

open MeasureTheory LatticeProb.Sobolev

namespace Sandpile.Continuum

/-- The multiplier integrand for the squared norm of a Fourier-transformed
translation difference. -/
noncomputable def fractionalFourierKernel {d : ℕ} (θ : ℝ) (ξ z : Space d) : ℝ :=
  ‖Complex.exp (Complex.I * ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ)) - 1‖ ^ 2 *
    ‖z‖ ^ (-(d : ℝ) - 2 * θ)

private theorem norm_expI_sub_one_le (a : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - 1‖ ≤ |a| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * |a / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- The Fourier multiplier integrand is integrable for a fractional order in
the open unit interval. -/
theorem integrable_fractionalFourierKernel {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (ξ : Space d) :
    Integrable (fractionalFourierKernel θ ξ) := by
  have hd' : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hmeas : AEStronglyMeasurable (fractionalFourierKernel θ ξ)
      (volume : Measure (Space d)) := by
    apply Measurable.aestronglyMeasurable
    unfold fractionalFourierKernel
    fun_prop
  have hn (z : Space d) : 0 ≤ fractionalFourierKernel θ ξ z := by
    unfold fractionalFourierKernel
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hnear : IntegrableOn (fractionalFourierKernel θ ξ) (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume)
      (by simpa only [hd'] using hd) (C := (2 * Real.pi * ‖ξ‖) ^ 2)
      (α := (d : ℝ) + 2 * θ - 2) (by rw [hd']; linarith) ?_ hmeas
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
    by_cases hz : z = 0
    · subst z
      simp only [fractionalFourierKernel, inner_zero_left, mul_zero, neg_zero,
        Complex.ofReal_zero, Complex.exp_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have hzpos := norm_pos_iff.mpr hz
      have hp := norm_expI_sub_one_le (-(2 * Real.pi * inner ℝ z ξ))
      have hp' : ‖Complex.exp (Complex.I * ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ)) - 1‖ ≤
          2 * Real.pi * ‖ξ‖ * ‖z‖ := by
        apply hp.trans
        rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        calc
          _ ≤ (2 * Real.pi) * (‖z‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z ξ) (by positivity)
          _ = _ := by ring
      unfold fractionalFourierKernel
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp' 2)
        (Real.rpow_nonneg (norm_nonneg z) _)).trans
      have he : (2 : ℝ) + (-(d : ℝ) - 2 * θ) = -((d : ℝ) + 2 * θ - 2) := by ring
      rw [mul_pow, mul_assoc, ← Real.rpow_two ‖z‖, ← Real.rpow_add hzpos, he]
  have hout : IntegrableOn (fractionalFourierKernel θ ξ) {z | 1 ≤ ‖z‖} := by
    apply ((integrableOn_fractionalKernel_exterior (d := d) hθ).const_mul (2 ^ 2)).mono'
      hmeas.restrict
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
    unfold fractionalFourierKernel
    have hp : ‖Complex.exp (Complex.I * ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ)) - 1‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans_eq
      rw [Complex.norm_exp_I_mul_ofReal, norm_one]
      norm_num
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2)
      (Real.rpow_nonneg (norm_nonneg z) _)
  have hunion : Metric.ball (0 : Space d) 1 ∪ {z | 1 ≤ ‖z‖} = Set.univ := by
    ext z
    simp [Metric.mem_ball, dist_zero_right, lt_or_ge]
  simpa only [hunion, integrableOn_univ] using hnear.union hout

end Sandpile.Continuum

end

section

/-! # Positivity of the fractional Fourier multiplier -/

open MeasureTheory Filter LatticeProb.Sobolev
open scoped Topology

namespace Sandpile.Continuum

/-- The integrated Fourier multiplier is strictly positive at a nonzero
frequency. -/
theorem integral_fractionalFourierKernel_pos {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) {ξ : Space d} (hξ : ξ ≠ 0) :
    0 < ∫ z, fractionalFourierKernel θ ξ z := by
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u : Space d := (2 * ‖ξ‖ ^ 2)⁻¹ • ξ
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) hξ
  have huinner : inner ℝ u ξ = 1 / 2 := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hphase : -(2 * Real.pi * inner ℝ u ξ) = -Real.pi := by rw [huinner]; ring
  have hexp : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm Complex.I, Complex.exp_pi_mul_I]
    norm_num
  have hpos : 0 < fractionalFourierKernel θ ξ u := by
    rw [fractionalFourierKernel, hphase, hexp]
    apply mul_pos
    · apply pow_pos
      exact norm_pos_iff.mpr (by norm_num)
    · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _
  have hcont : ContinuousAt (fractionalFourierKernel θ ξ) u := by
    unfold fractionalFourierKernel
    apply ContinuousAt.mul (by fun_prop)
    exact (continuous_norm.continuousAt (x := u)).rpow_const (Or.inl (norm_pos_iff.mpr hu).ne')
  have hnhds : Function.support (fractionalFourierKernel θ ξ) ∈ 𝓝 u :=
    mem_of_superset (hcont (Ioi_mem_nhds hpos)) (fun _ hz => ne_of_gt hz)
  rw [integral_pos_iff_support_of_nonneg _ (integrable_fractionalFourierKernel hd hθ hθ' ξ)]
  · exact volume.measure_pos_of_mem_nhds hnhds
  · intro z
    unfold fractionalFourierKernel
    positivity

end Sandpile.Continuum

end

section

/-! # Radial form of the integrated fractional Fourier multiplier -/

open MeasureTheory LatticeProb.Sobolev
open scoped Topology

namespace Sandpile.Continuum

private theorem integral_fractionalFourierKernel_smul {d : ℕ} (θ : ℝ) (ξ : Space d)
    {a : ℝ} (ha : 0 < a) :
    (∫ z, fractionalFourierKernel θ (a • ξ) z)
      = a ^ (2 * θ) * ∫ z, fractionalFourierKernel θ ξ z := by
  let p := (d : ℝ) + 2 * θ
  have hpoint (z : Space d) : fractionalFourierKernel θ (a • ξ) z =
      a ^ p * fractionalFourierKernel θ ξ (a • z) := by
    unfold fractionalFourierKernel
    have hin : inner ℝ z (a • ξ) = inner ℝ (a • z) ξ := by
      rw [real_inner_smul_right, real_inner_smul_left]
    rw [hin, norm_smul, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg z)]
    have hc : a ^ p * a ^ (-(d : ℝ) - 2 * θ) = 1 := by
      rw [← Real.rpow_add ha]
      have he : p + (-(d : ℝ) - 2 * θ) = 0 := by dsimp [p]; ring
      rw [he, Real.rpow_zero]
    calc
      _ = (a ^ p * a ^ (-(d : ℝ) - 2 * θ)) *
          (‖Complex.exp (Complex.I * ↑(-(2 * Real.pi * inner ℝ (a • z) ξ))) - 1‖ ^ 2 *
            ‖z‖ ^ (-(d : ℝ) - 2 * θ)) := by rw [hc, one_mul]
      _ = _ := by ring
  simp_rw [hpoint]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ a (hR := ha.le),
    smul_eq_mul, ← mul_assoc, show Module.finrank ℝ (Space d) = d by simp [Space],
    ← Real.rpow_natCast, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
  congr 2
  dsimp [p]
  ring

private theorem integral_fractionalFourierKernel_isometry {d : ℕ} (θ : ℝ)
    (T : Space d ≃ₗᵢ[ℝ] Space d) (ξ : Space d) :
    (∫ z, fractionalFourierKernel θ (T ξ) z) = ∫ z, fractionalFourierKernel θ ξ z := by
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  simp only [fractionalFourierKernel, LinearIsometryEquiv.inner_map_map, T.norm_map]

/-- The integrated fractional Fourier multiplier is a positive constant times
the squared fractional power of the frequency norm. -/
theorem integral_fractionalFourierKernel_eq {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : Space d,
      (∫ z, fractionalFourierKernel θ ξ z) = C * ‖ξ‖ ^ (2 * θ) := by
  let : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos
    (R := ℝ) (by rw [show Module.finrank ℝ (Space d) = d by simp [Space]]; omega)
  obtain ⟨v, hv⟩ := exists_norm_eq (Space d) (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hvne : v ≠ 0 := by intro h; simp [h] at hv
  refine ⟨_, integral_fractionalFourierKernel_pos hd hθ hθ' hvne, ?_⟩
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    simp [fractionalFourierKernel, Real.zero_rpow (by positivity : 2 * θ ≠ 0)]
  · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let w : Space d := ‖ξ‖⁻¹ • ξ
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξpos.le), hξpos.ne']
    have hξw : ‖ξ‖ • w = ξ := by simp [w, smul_smul, hξpos.ne']
    let T : Space d ≃ₗᵢ[ℝ] Space d := (ℝ ∙ (v - w))ᗮ.reflection
    have hT : T v = w := Submodule.reflection_sub (hv.trans hw.symm)
    calc
      _ = ∫ z, fractionalFourierKernel θ (‖ξ‖ • w) z := by rw [hξw]
      _ = ‖ξ‖ ^ (2 * θ) * ∫ z, fractionalFourierKernel θ w z :=
        integral_fractionalFourierKernel_smul θ w hξpos
      _ = _ := by
        rw [← hT, integral_fractionalFourierKernel_isometry θ T v, mul_comm]

end Sandpile.Continuum

end

section

/-! # The fractional Fourier phase in one real dimension -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- The one-dimensional phase integral is a positive constant times the
fractional power of the real frequency. -/
theorem exists_lintegral_fractionalPhase_real_eq {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ,
      (∫⁻ z : ℝ, ENNReal.ofReal
        (‖Complex.exp (Complex.I * ((-(2 * Real.pi * (z * k)) : ℝ) : ℂ)) - 1‖ ^ 2 *
          |z| ^ (-1 - 2 * θ))) = ENNReal.ofReal (C * |k| ^ (2 * θ)) := by
  obtain ⟨C, hC, hrad⟩ := integral_fractionalFourierKernel_eq
    (d := 1) (by norm_num) hθ hθ'
  refine ⟨C, hC, ?_⟩
  intro k
  let e : ℝ ≃ₗᵢ[ℝ] Space 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hmeas : Measurable
      (fun z : Space 1 => ENNReal.ofReal (fractionalFourierKernel θ (e k) z)) := by
    unfold fractionalFourierKernel
    fun_prop
  calc
    _ = ∫⁻ z : ℝ, ENNReal.ofReal (fractionalFourierKernel θ (e k) (e z)) := by
      apply lintegral_congr
      intro z
      simp [fractionalFourierKernel, LinearIsometryEquiv.inner_map_map,
        Real.norm_eq_abs, mul_comm z k]
    _ = ∫⁻ z : Space 1, ENNReal.ofReal (fractionalFourierKernel θ (e k) z) :=
      e.measurePreserving.lintegral_comp hmeas
    _ = ENNReal.ofReal (∫ z : Space 1, fractionalFourierKernel θ (e k) z) :=
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_fractionalFourierKernel (by norm_num) hθ hθ' (e k))
        (Filter.Eventually.of_forall fun z => by unfold fractionalFourierKernel; positivity)).symm
    _ = _ := by rw [hrad, e.norm_map, Real.norm_eq_abs]

end Sandpile.Continuum

end

section

/-! # Fourier transform of a translation difference -/

open MeasureTheory LatticeProb.Sobolev
open scoped FourierTransform

namespace Sandpile.Continuum

/-- Under Mathlib's Fourier convention, a backwards translation difference is
multiplication by the negative phase difference. -/
theorem fourier_translation_sub {d : ℕ} {f : Space d → ℂ} (hf : Integrable f)
    (z ξ : Space d) :
    𝓕 (fun x => f (x - z) - f x) ξ =
      (Complex.exp (Complex.I * ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ)) - 1) * 𝓕 f ξ := by
  let g : Space d → ℂ := f ∘ fun x => x + -z
  have hg : Integrable g :=
    (measurePreserving_add_right volume (-z)).integrable_comp_of_integrable hf
  have hsub : 𝓕 (fun x => g x - f x) ξ = 𝓕 g ξ - 𝓕 f ξ := by
    simp only [Real.fourier_eq, smul_sub]
    rw [integral_sub]
    · exact (Real.fourierIntegral_convergent_iff ξ).2 hg
    · exact (Real.fourierIntegral_convergent_iff ξ).2 hf
  have h := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure (Space d)) (innerₗ (Space d)) f (-z)
  have hg' : 𝓕 g ξ = (Real.fourierChar (inner ℝ (-z) ξ) : ℂ) * 𝓕 f ξ := by
    have h' : 𝓕 g ξ = Real.fourierChar (inner ℝ (-z) ξ) • 𝓕 f ξ := congrFun h ξ
    simpa only [Circle.smul_def, smul_eq_mul] using h'
  have heq : (fun x => f (x - z) - f x) = (fun x => g x - f x) := by
    funext x
    simp only [g, Function.comp_apply, sub_eq_add_neg]
  have hphase : (↑(2 * Real.pi * -inner ℝ z ξ) : ℂ) * Complex.I =
      Complex.I * ↑(-(2 * Real.pi * inner ℝ z ξ)) := by rw [mul_neg, mul_comm]
  rw [heq, hsub, hg', inner_neg_left, Real.fourierChar_apply, hphase, sub_mul, one_mul]

end Sandpile.Continuum

end

section

/-! # Fourier transforms of translation differences in L² -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform

namespace Sandpile.Continuum

/-- Backward translation of an L² class. -/
noncomputable def translationL2 {d : ℕ} (z : Space d) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Space d)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Space d => x + -z)
    (measurePreserving_add_right volume (-z))).toContinuousLinearMap

/-- Backward translation preserves the L² norm. -/
theorem norm_translationL2 {d : ℕ} (z : Space d)
    (u : Lp ℂ 2 (volume : Measure (Space d))) : ‖translationL2 z u‖ = ‖u‖ := by
  exact Lp.norm_compMeasurePreserving u (measurePreserving_add_right volume (-z))

/-- Backward translation acts on representatives almost everywhere. -/
theorem translationL2_ae {d : ℕ} (z : Space d)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    translationL2 z u =ᵐ[volume] fun x => u (x - z) := by
  change Lp.compMeasurePreserving (fun x : Space d => x + -z)
    (measurePreserving_add_right volume (-z)) u =ᵐ[volume] fun x => u (x - z)
  simpa only [Function.comp_def, sub_eq_add_neg] using
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (-z))

/-- The Fourier multiplier associated to a backward translation difference. -/
noncomputable def translationPhase {d : ℕ} (z ξ : Space d) : ℂ :=
  Complex.exp (Complex.I * ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ)) - 1

private theorem translationPhase_memLp {d : ℕ} (z : Space d) :
    MemLp (translationPhase z) ∞ (volume : Measure (Space d)) := by
  apply memLp_top_of_bound _ 2
  · filter_upwards with ξ
    calc
      ‖translationPhase z ξ‖ ≤ ‖Complex.exp (Complex.I * ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num
  · unfold translationPhase
    fun_prop

/-- The bounded L² multiplier for the phase difference. -/
noncomputable def translationMultiplier {d : ℕ} (z : Space d) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Space d)) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    ((translationPhase_memLp z).toLp (translationPhase z))

/-- The multiplier has its expected pointwise action almost everywhere. -/
theorem translationMultiplier_ae {d : ℕ} (z : Space d)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    translationMultiplier z u =ᵐ[volume] fun ξ => translationPhase z ξ * u ξ := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (2 : ℝ≥0∞))
    ((translationPhase_memLp z).toLp (translationPhase z)) u,
    (translationPhase_memLp z).coeFn_toLp] with ξ hmul hphase
  change (ContinuousLinearMap.mul ℂ ℂ).holder 2
    ((translationPhase_memLp z).toLp (translationPhase z)) u ξ = _
  simpa only [ContinuousLinearMap.mul_apply', hphase] using hmul

/-- Fourier transform converts the backward translation difference into the phase multiplier. -/
theorem fourier_translationL2_sub {d : ℕ} (z : Space d)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    𝓕 (translationL2 z u - u) = translationMultiplier z (𝓕 u) := by
  apply DenseRange.induction_on (p := fun u =>
    𝓕 (translationL2 z u - u) = translationMultiplier z (𝓕 u))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
  · apply isClosed_eq
    · exact (Lp.fourierTransformₗᵢ (Space d) ℂ).continuous.comp
        ((translationL2 z).continuous.sub continuous_id)
    · exact (translationMultiplier z).continuous.comp
        (Lp.fourierTransformₗᵢ (Space d) ℂ).continuous
  intro f
  simp only [SchwartzMap.toLpCLM_apply]
  let t : Space d → Space d := fun x => x + -z
  have ht : MeasurePreserving t volume volume := measurePreserving_add_right volume (-z)
  have h2 : MemLp (fun x => f (x - z) - f x) 2 volume := by
    change MemLp (((f : Space d → ℂ) ∘ t) - (f : Space d → ℂ)) 2 volume
    exact ((f.memLp 2 volume).comp_measurePreserving ht).sub (f.memLp 2 volume)
  have h1 : Integrable (fun x => f (x - z) - f x) := by
    change Integrable (((f : Space d → ℂ) ∘ t) - (f : Space d → ℂ))
    exact (ht.integrable_comp_of_integrable f.integrable).sub f.integrable
  have heq : translationL2 z (f.toLp 2 volume) - f.toLp 2 volume = h2.toLp _ := by
    change Lp.compMeasurePreserving t ht (f.toLp 2 volume) - f.toLp 2 volume = h2.toLp _
    change Lp.compMeasurePreserving t ht ((f.memLp 2 volume).toLp f) -
      (f.memLp 2 volume).toLp f = h2.toLp _
    rw [Lp.toLp_compMeasurePreserving]
    rfl
  rw [heq]
  apply Lp.ext
  filter_upwards [fourier_toLp_ae_eq h2 h1,
    translationMultiplier_ae z (𝓕 (f.toLp 2 volume)),
    fourier_toLp_ae_eq (f.memLp 2 volume) f.integrable] with ξ hd hm hf
  change (𝓕 (f.toLp 2 volume) : Lp ℂ 2 (volume : Measure (Space d))) ξ = 𝓕 (f : Space d → ℂ) ξ at hf
  rw [hd, hm, hf]
  exact fourier_translation_sub f.integrable z ξ

/-- The L² Fourier transform of the translation difference has the negative phase pointwise. -/
theorem fourier_translationL2_sub_ae {d : ℕ} (z : Space d)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    (𝓕 (translationL2 z u - u) : Lp ℂ 2 (volume : Measure (Space d))) =ᵐ[volume]
      fun ξ => (Complex.exp (Complex.I * ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ)) - 1) *
        (𝓕 u : Lp ℂ 2 (volume : Measure (Space d))) ξ := by
  rw [fourier_translationL2_sub]
  exact translationMultiplier_ae z (𝓕 u)

end Sandpile.Continuum

end

section

/-! # Plancherel for nonnegative squared-norm integrals -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal NNReal FourierTransform

namespace Sandpile.Continuum

/-- The square of the extended L² norm is the integral of the squared
pointwise norm. -/
theorem lintegral_sq_norm_L2 {d : ℕ} (v : Lp ℂ 2 (volume : Measure (Space d))) :
    (∫⁻ x : Space d, ENNReal.ofReal (‖v x‖ ^ 2)) = ‖v‖ₑ ^ 2 := by
  rw [Lp.enorm_def]
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (Space d)))
    (p := (2 : ℝ≥0)) (by norm_num) (Lp.aestronglyMeasurable v)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using he.symm

/-- Plancherel agrees with the pointwise Fourier integral on integrable
square-integrable functions. -/
theorem lintegral_sq_norm_fourier_eq {d : ℕ} {f : Space d → ℂ}
    (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    (∫⁻ ξ : Space d, ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2))
      = ∫⁻ x : Space d, ENNReal.ofReal (‖f x‖ ^ 2) := by
  let u : Lp ℂ 2 (volume : Measure (Space d)) := h2.toLp f
  have hu : (u : Space d → ℂ) =ᵐ[volume] f := h2.coeFn_toLp
  have hf : (𝓕 u : Lp ℂ 2 (volume : Measure (Space d))) =ᵐ[volume] 𝓕 f :=
    fourier_toLp_ae_eq h2 h1
  have hnorm : ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Space d)))‖ = ‖u‖ :=
    (Lp.fourierTransformₗᵢ (Space d) ℂ).norm_map u
  calc
    _ = ∫⁻ ξ : Space d, ENNReal.ofReal (‖(𝓕 u : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2) :=
      lintegral_congr_ae (hf.symm.mono fun x hx => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hx)
    _ = ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Space d)))‖ₑ ^ 2 := lintegral_sq_norm_L2 _
    _ = ‖u‖ₑ ^ 2 := by rw [← ofReal_norm, ← ofReal_norm, hnorm]
    _ = ∫⁻ x : Space d, ENNReal.ofReal (‖u x‖ ^ 2) := (lintegral_sq_norm_L2 u).symm
    _ = _ := lintegral_congr_ae
      (hu.mono fun x hx => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hx)

end Sandpile.Continuum

end

section

/-! # The fractional difference seminorm in the exact Fourier convention -/

open MeasureTheory LatticeProb.Sobolev
open scoped FourierTransform ENNReal

namespace Sandpile.Continuum

/-- For every L² class the whole-space squared fractional difference seminorm
is the homogeneous Fourier integral. -/
theorem exists_fractionalSeminorm_L2_fourier_eq {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Lp ℂ 2 (volume : Measure (Space d))),
        (∫⁻ x : Space d, ∫⁻ y : Space d, ENNReal.ofReal (‖f y - f x‖ ^ 2) *
          ENNReal.ofReal (‖x - y‖ ^ (-(d : ℝ) - 2 * θ))) =
          ENNReal.ofReal C *
            ∫⁻ ξ : Space d, ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2 * ‖ξ‖ ^ (2 * θ)) := by
  obtain ⟨C, hC, hradial⟩ := integral_fractionalFourierKernel_eq hd hθ hθ'
  refine ⟨C, hC, ?_⟩
  intro f
  have hf : Measurable (f : Space d → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hFourier : Measurable ((𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) :=
    (Lp.stronglyMeasurable (𝓕 f : Lp ℂ 2 (volume : Measure (Space d)))).measurable
  let w : Space d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ (-(d : ℝ) - 2 * θ))
  let A : Space d → Space d → ℝ≥0∞ := fun x z =>
    ENNReal.ofReal (‖f (x - z) - f x‖ ^ 2) * w z
  let B : Space d → Space d → ℝ≥0∞ := fun z ξ =>
    ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2) * ENNReal.ofReal (fractionalFourierKernel θ ξ z)
  have hA : Measurable (Function.uncurry A) := by
    unfold A w Function.uncurry
    fun_prop
  have hB : Measurable (Function.uncurry B) := by
    unfold B Function.uncurry fractionalFourierKernel
    fun_prop
  have hchange (x : Space d) :
      (∫⁻ y : Space d, ENNReal.ofReal (‖f y - f x‖ ^ 2) * w (x - y)) =
        ∫⁻ z : Space d, A x z := by
    have hmeas : Measurable (A x) := by
      unfold A w
      fun_prop
    rw [← (volume.measurePreserving_sub_left x).lintegral_comp hmeas]
    apply lintegral_congr
    intro y
    simp [A]
  have hswap (z : Space d) : (∫⁻ x : Space d, A x z) = ∫⁻ ξ : Space d, B z ξ := by
    let v := translationL2 z f - f
    have hv : (v : Space d → ℂ) =ᵐ[volume] fun x => f (x - z) - f x := by
      filter_upwards [Lp.coeFn_sub (translationL2 z f) f, translationL2_ae z f] with x hs ht
      simpa only [Pi.sub_apply, ht] using hs
    have hfv := fourier_translationL2_sub_ae z f
    have hnorm : ‖(𝓕 v : Lp ℂ 2 (volume : Measure (Space d)))‖ = ‖v‖ :=
      (Lp.fourierTransformₗᵢ (Space d) ℂ).norm_map v
    have hsq : (∫⁻ x : Space d, ENNReal.ofReal (‖f (x - z) - f x‖ ^ 2)) =
        ∫⁻ ξ : Space d, ENNReal.ofReal (‖translationPhase z ξ *
          (𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2) := by
      calc
        _ = ∫⁻ x : Space d, ENNReal.ofReal (‖v x‖ ^ 2) := by
          apply lintegral_congr_ae
          filter_upwards [hv] with x hx
          rw [hx]
        _ = ‖v‖ₑ ^ 2 := lintegral_sq_norm_L2 v
        _ = ‖(𝓕 v : Lp ℂ 2 (volume : Measure (Space d)))‖ₑ ^ 2 := by
          rw [← ofReal_norm, ← ofReal_norm, hnorm]
        _ = ∫⁻ ξ : Space d, ENNReal.ofReal
            (‖(𝓕 v : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2) :=
          (lintegral_sq_norm_L2 _).symm
        _ = _ := by
          apply lintegral_congr_ae
          filter_upwards [hfv] with ξ hξ
          rw [hξ]
          rfl
    have hweight : w z ≠ ∞ := ENNReal.ofReal_ne_top
    simp only [A]
    rw [lintegral_mul_const' _ _ hweight, hsq, ← lintegral_mul_const' _ _ hweight]
    apply lintegral_congr
    intro ξ
    rw [norm_mul, mul_pow]
    simp only [B, w, fractionalFourierKernel, translationPhase,
      ENNReal.ofReal_mul (sq_nonneg _)]
    ac_rfl
  have hK (ξ : Space d) :
      (∫⁻ z : Space d, ENNReal.ofReal (fractionalFourierKernel θ ξ z)) =
        ENNReal.ofReal (C * ‖ξ‖ ^ (2 * θ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fractionalFourierKernel hd hθ hθ' ξ)
      (Filter.Eventually.of_forall fun z => by unfold fractionalFourierKernel; positivity),
      hradial]
  change (∫⁻ x : Space d, ∫⁻ y : Space d, ENNReal.ofReal (‖f y - f x‖ ^ 2) * w (x - y)) = _
  simp_rw [hchange]
  rw [lintegral_lintegral_swap hA.aemeasurable]
  simp_rw [hswap]
  rw [lintegral_lintegral_swap hB.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ξ
  simp only [B]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK,
    ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (sq_nonneg _)]
  ac_rfl

end Sandpile.Continuum

end

section

/-! # Directional fractional differences in L² -/

open MeasureTheory LatticeProb.Sobolev
open scoped FourierTransform ENNReal

namespace Sandpile.Continuum

/-- The squared directional fractional difference integral equals its Fourier expression. -/
theorem exists_directionalFractionalSeminorm_L2_fourier_eq {d : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d) (f : Lp ℂ 2 (volume : Measure (Space d))),
      (∫⁻ z : ℝ, ∫⁻ x : Space d, ENNReal.ofReal (‖f (x - z • v) - f x‖ ^ 2) *
        ENNReal.ofReal (|z| ^ (-1 - 2 * θ))) =
      ENNReal.ofReal C * ∫⁻ ξ : Space d, ENNReal.ofReal
        (‖(𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2 *
          |inner ℝ v ξ| ^ (2 * θ)) := by
  obtain ⟨C, hC, hphase⟩ := exists_lintegral_fractionalPhase_real_eq hθ hθ'
  refine ⟨C, hC, ?_⟩
  intro v f
  have hFourier : Measurable ((𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) :=
    (Lp.stronglyMeasurable (𝓕 f : Lp ℂ 2 (volume : Measure (Space d)))).measurable
  let w : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (|z| ^ (-1 - 2 * θ))
  let B : ℝ → Space d → ℝ≥0∞ := fun z ξ =>
    ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2) *
      ENNReal.ofReal (‖Complex.exp (Complex.I * ((-(2 * Real.pi * (z * inner ℝ v ξ)) : ℝ) : ℂ)) - 1‖ ^ 2 * |z| ^ (-1 - 2 * θ))
  have hB : Measurable (Function.uncurry B) := by
    unfold B Function.uncurry
    fun_prop
  have hswap (z : ℝ) :
      (∫⁻ x : Space d, ENNReal.ofReal (‖f (x - z • v) - f x‖ ^ 2) * w z) =
        ∫⁻ ξ : Space d, B z ξ := by
    let u := translationL2 (z • v) f - f
    have hu : (u : Space d → ℂ) =ᵐ[volume] fun x => f (x - z • v) - f x := by
      filter_upwards [Lp.coeFn_sub (translationL2 (z • v) f) f, translationL2_ae (z • v) f] with x hs ht
      simpa only [Pi.sub_apply, ht] using hs
    have hfu := fourier_translationL2_sub_ae (z • v) f
    have hnorm : ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Space d)))‖ = ‖u‖ :=
      (Lp.fourierTransformₗᵢ (Space d) ℂ).norm_map u
    have hsq : (∫⁻ x : Space d, ENNReal.ofReal (‖f (x - z • v) - f x‖ ^ 2)) =
        ∫⁻ ξ : Space d, ENNReal.ofReal (‖translationPhase (z • v) ξ *
          (𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2) := by
      calc
        _ = ∫⁻ x : Space d, ENNReal.ofReal (‖u x‖ ^ 2) := by
          apply lintegral_congr_ae
          filter_upwards [hu] with x hx
          rw [hx]
        _ = ‖u‖ₑ ^ 2 := lintegral_sq_norm_L2 u
        _ = ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Space d)))‖ₑ ^ 2 := by
          rw [← ofReal_norm, ← ofReal_norm, hnorm]
        _ = ∫⁻ ξ : Space d, ENNReal.ofReal
            (‖(𝓕 u : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2) :=
          (lintegral_sq_norm_L2 _).symm
        _ = _ := by
          apply lintegral_congr_ae
          filter_upwards [hfu] with ξ hξ
          rw [hξ]
          rfl
    have hweight : w z ≠ ∞ := ENNReal.ofReal_ne_top
    rw [lintegral_mul_const' _ _ hweight, hsq, ← lintegral_mul_const' _ _ hweight]
    apply lintegral_congr
    intro ξ
    rw [norm_mul, mul_pow]
    simp only [B, w, translationPhase, real_inner_smul_left,
      ENNReal.ofReal_mul (sq_nonneg _)]
    ac_rfl
  change (∫⁻ z : ℝ, ∫⁻ x : Space d, ENNReal.ofReal (‖f (x - z • v) - f x‖ ^ 2) * w z) = _
  simp_rw [hswap]
  rw [lintegral_lintegral_swap hB.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ξ
  simp only [B]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hphase,
    ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (sq_nonneg _)]
  ac_rfl

end Sandpile.Continuum

end
