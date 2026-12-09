module

public import Sandpile.Continuum.DomainSobolev.Fourier
public import LatticeProb.Analysis.Sobolev.Defs
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.Support
public import Sandpile.Continuum.DomainSobolev.FractionalFourier
public import Sandpile.Continuum.DomainSobolev.FractionalExterior
public import Sandpile.Continuum.DomainSobolev.HardyDomain

@[expose] public section

/-! # Fractional control and locality of weak derivatives -/

section

/-! # Bounded directional Fourier multipliers -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform BigOperators

namespace Sandpile.Continuum

/-- The Fourier multiplier for a finite family of directional derivatives. -/
noncomputable def derivativeMultiplier {d m : ℕ} (e : Fin m → Space d) (s : ℝ)
    (ξ : Space d) : ℂ :=
  (∏ j, ((2 * Real.pi * inner ℝ (e j) ξ : ℝ) : ℂ) * Complex.I) *
    (sobolevWeight (-s / 2) ξ : ℂ)

/-- The directional multiplier is bounded by one at every frequency. -/
theorem norm_derivativeMultiplier_le_one {d m : ℕ} (e : Fin m → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) ≤ s) (ξ : Space d) :
    ‖derivativeMultiplier e s ξ‖ ≤ 1 := by
  let a : ℝ := 1 + (2 * Real.pi * ‖ξ‖) ^ 2
  have ha : 1 ≤ a := by dsimp [a]; nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖)]
  have ha0 : 0 ≤ a := by linarith
  have hsqrt : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0
  have hfactor (j : Fin m) :
      ‖((2 * Real.pi * inner ℝ (e j) ξ : ℝ) : ℂ) * Complex.I‖ ≤ Real.sqrt a := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hi : |inner ℝ (e j) ξ| ≤ ‖ξ‖ := by
      calc
        _ ≤ ‖e j‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right (he j) (norm_nonneg ξ)
        _ = ‖ξ‖ := one_mul _
    have ht : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
    have hr : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
    have hsq : 2 * Real.pi * ‖ξ‖ ≤ Real.sqrt a := by
      dsimp [a] at hsqrt
      nlinarith
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans hsq
  have hp : ‖∏ j, ((2 * Real.pi * inner ℝ (e j) ξ : ℝ) : ℂ) * Complex.I‖ ≤
      (Real.sqrt a) ^ m := by
    calc
      _ ≤ ∏ j : Fin m, ‖((2 * Real.pi * inner ℝ (e j) ξ : ℝ) : ℂ) * Complex.I‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ _j : Fin m, Real.sqrt a := Finset.prod_le_prod₀ (by intros; positivity) (by intros; exact hfactor _)
      _ = _ := by simp
  have hp' : (Real.sqrt a) ^ m = a ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
    congr 1; ring
  have hw : ‖(sobolevWeight (-s / 2) ξ : ℂ)‖ = a ^ (-s / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sobolevWeight_nonneg _ _)]
    rfl
  rw [derivativeMultiplier, norm_mul, hw]
  calc
    _ ≤ (Real.sqrt a) ^ m * a ^ (-s / 2) :=
      mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg ha0 _)
    _ = a ^ (((m : ℝ) - s) / 2) := by
      rw [hp', ← Real.rpow_add (by linarith : 0 < a)]
      congr 1; ring
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)

theorem memLp_derivativeMultiplier {d m : ℕ} (e : Fin m → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) ≤ s) :
    MemLp (derivativeMultiplier e s) ∞ (volume : Measure (Space d)) := by
  apply memLp_top_of_bound _ 1 (Filter.Eventually.of_forall (norm_derivativeMultiplier_le_one e he hs))
  have hp : Continuous (fun ξ : Space d =>
      ∏ j, ((2 * Real.pi * inner ℝ (e j) ξ : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  exact (hp.mul (Complex.continuous_ofReal.comp (continuous_sobolevWeight (-s / 2)))).aestronglyMeasurable

/-- The physical L² vector corresponding to a bounded derivative multiplier. -/
noncomputable def derivativePhysicalL2 {d m : ℕ} (e : Fin m → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) ≤ s) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Space d)) :=
  (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
      ((memLp_derivativeMultiplier e he hs).toLp _))

/-- The physical derivative carrier is a contraction. -/
theorem norm_derivativePhysicalL2_le {d m : ℕ} (e : Fin m → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) : ‖derivativePhysicalL2 e he hs u‖ ≤ ‖u‖ := by
  let w := (memLp_derivativeMultiplier e he hs).toLp (derivativeMultiplier e s)
  let M := ContinuousLinearMap.mul ℂ ℂ
  have hw : ‖w‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top (memLp_derivativeMultiplier e he hs).aestronglyMeasurable]
    have h := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure (Space d)))
      (Filter.Eventually.of_forall (norm_derivativeMultiplier_le_one e he hs))
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  change ‖(Lp.fourierTransformₗᵢ (Space d) ℂ).symm (M.holder 2 w u)‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  calc
    ‖M.holder 2 w u‖ ≤ ‖M‖ * ‖w‖ * ‖u‖ := M.norm_holder_apply_apply_le (r := (2 : ℝ≥0∞)) w u
    _ ≤ 1 * 1 * ‖u‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le ℂ ℂ
    _ = ‖u‖ := by simp

/-- The operator norm of the derivative carrier is at most one. -/
theorem opNorm_derivativePhysicalL2_le_one {d m : ℕ} (e : Fin m → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) ≤ s) :
    ‖derivativePhysicalL2 e he hs‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  simpa using norm_derivativePhysicalL2_le e he hs u

/-- The Fourier transform of the carrier has the stated multiplier representative. -/
theorem fourier_derivativePhysicalL2_ae {d m : ℕ} (e : Fin m → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    ((𝓕 (derivativePhysicalL2 e he hs u) : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ)
      =ᵐ[volume] fun ξ => derivativeMultiplier e s ξ * u ξ := by
  let w := (memLp_derivativeMultiplier e he hs).toLp (derivativeMultiplier e s)
  let M := ContinuousLinearMap.mul ℂ ℂ
  change ((Lp.fourierTransformₗᵢ (Space d) ℂ) ((Lp.fourierTransformₗᵢ (Space d) ℂ).symm
    (M.holder 2 w u)) : Space d → ℂ) =ᵐ[volume] _
  rw [(Lp.fourierTransformₗᵢ (Space d) ℂ).apply_symm_apply]
  filter_upwards [M.coeFn_holder (r := (2 : ℝ≥0∞)) w u,
    (memLp_derivativeMultiplier e he hs).coeFn_toLp] with ξ hprod hw
  rw [hprod, ContinuousLinearMap.mul_apply']
  change w ξ * u ξ = _
  rw [hw]

end Sandpile.Continuum

end

section

/-! # Directional derivatives from Fourier multipliers -/

open MeasureTheory LatticeProb.Sobolev LineDeriv
open scoped FourierTransform SchwartzMap

namespace Sandpile.Continuum

/-- An L² function whose Fourier transform is the directional multiplier of another
L² function represents its distributional directional derivative. -/
theorem toTemperedDistribution_eq_lineDerivOp {d : ℕ}
    (u w : Lp ℂ 2 (volume : Measure (Space d))) (e : Space d)
    (h : ∀ᵐ ξ ∂(volume : Measure (Space d)),
      (𝓕 w : Lp ℂ 2 (volume : Measure (Space d))) ξ =
        (((2 * Real.pi * inner ℝ e ξ : ℝ) : ℂ) * Complex.I) *
          (𝓕 u : Lp ℂ 2 (volume : Measure (Space d))) ξ) :
    (w : 𝓢'(Space d, ℂ)) = lineDerivOp e (u : 𝓢'(Space d, ℂ)) := by
  have hg : (fun ξ : Space d => (inner ℝ ξ e : ℂ)).HasTemperateGrowth := by fun_prop
  have heq : 𝓕 (w : 𝓢'(Space d, ℂ)) =
      𝓕 (lineDerivOp e (u : 𝓢'(Space d, ℂ))) := by
    rw [Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq]
    ext φ
    change Lp.toTemperedDistribution (𝓕 w) φ =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (TemperedDistribution.smulLeftCLM ℂ (fun ξ : Space d => (inner ℝ ξ e : ℂ))
          (Lp.toTemperedDistribution (𝓕 u))) φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    simp only [SchwartzMap.smulLeftCLM_apply_apply hg]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h] with ξ hξ
    rw [hξ]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [real_inner_comm e ξ]
    ring
  have := congrArg (fun T : 𝓢'(Space d, ℂ) => 𝓕⁻ T) heq
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

end Sandpile.Continuum

end

section

/-! # Recursive directional derivatives of weighted Fourier inputs -/

open MeasureTheory LatticeProb.Sobolev
open scoped FourierTransform SchwartzMap BigOperators

namespace Sandpile.Continuum

set_option backward.proofsInPublic true in
/-- Taking one more directional derivative corresponds to prepending its direction. -/
theorem derivativePhysicalL2_succ_toTemperedDistribution {d m : ℕ}
    (e : Fin (m + 1) → Space d) (he : ∀ j, ‖e j‖ ≤ 1)
    {s : ℝ} (hs : ((m + 1 : ℕ) : ℝ) ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    (derivativePhysicalL2 e he hs u : 𝓢'(Space d, ℂ)) =
      LineDeriv.lineDerivOp (e 0)
        (derivativePhysicalL2 (Fin.tail e) (fun j => he j.succ)
          (by push_cast at hs; linarith) u : 𝓢'(Space d, ℂ)) := by
  apply toTemperedDistribution_eq_lineDerivOp
  filter_upwards [fourier_derivativePhysicalL2_ae e he hs u,
    fourier_derivativePhysicalL2_ae (Fin.tail e) (fun j => he j.succ)
      (by push_cast at hs; linarith : (m : ℝ) ≤ s) u] with ξ hfull htail
  rw [hfull, htail]
  simp only [derivativeMultiplier, Fin.prod_univ_succ]
  dsimp only [Fin.tail]
  ring

set_option backward.proofsInPublic true in
/-- The empty family produces the original physical L² representative. -/
theorem derivativePhysicalL2_zero {d : ℕ} (e : Fin 0 → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    derivativePhysicalL2 e he (by simpa using hs) u = physicalL2 d hs u := by
  have hfun : derivativeMultiplier e s =
      fun ξ => (sobolevWeight (-s / 2) ξ : ℂ) := by
    funext ξ
    simp [derivativeMultiplier]
  simp only [derivativePhysicalL2, physicalL2, hfun]

end Sandpile.Continuum

end

section

/-! # Fourier transforms of iterated Schwartz derivatives -/

open MeasureTheory LatticeProb.Sobolev
open scoped FourierTransform SchwartzMap BigOperators

namespace Sandpile.Continuum

/-- The Fourier transform of iterated directional derivatives is the product of their symbols. -/
theorem fourier_iteratedLineDerivOp_apply {d m : ℕ} (e : Fin m → Space d)
    (f : 𝓢(Space d, ℂ)) (ξ : Space d) :
    𝓕 (LineDeriv.iteratedLineDerivOp e f) ξ =
      (∏ j, (((2 * Real.pi * inner ℝ (e j) ξ : ℝ) : ℂ) * Complex.I)) * 𝓕 f ξ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.fourier_lineDerivOp_eq]
    have hg : (fun x : Space d => inner ℝ x (e 0)).HasTemperateGrowth := by fun_prop
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
      Complex.real_smul, smul_eq_mul, ih, Fin.prod_univ_succ, Fin.tail]
    rw [real_inner_comm ξ (e 0)]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

/-- The same formula holds almost everywhere for the Fourier transforms of the L² representatives. -/
theorem fourier_iteratedLineDerivOp_toLp_ae {d m : ℕ} (e : Fin m → Space d)
    (f : 𝓢(Space d, ℂ)) :
    ∀ᵐ ξ ∂(volume : Measure (Space d)),
      (𝓕 ((LineDeriv.iteratedLineDerivOp e f).toLp 2) :
          Lp ℂ 2 (volume : Measure (Space d))) ξ =
        (∏ j, (((2 * Real.pi * inner ℝ (e j) ξ : ℝ) : ℂ) * Complex.I)) *
          (𝓕 (f.toLp 2) : Lp ℂ 2 (volume : Measure (Space d))) ξ := by
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (LineDeriv.iteratedLineDerivOp e f)).coeFn_toLp 2,
    (𝓕 f).coeFn_toLp 2] with ξ h₁ h₂
  rw [h₁, h₂, fourier_iteratedLineDerivOp_apply]

end Sandpile.Continuum

end

section

/-! # Locality of the L² weak derivative -/

open MeasureTheory LatticeProb.Sobolev LineDeriv
open scoped ContDiff SchwartzMap Topology

namespace Sandpile.Continuum

/-- The canonical distribution of an L² class vanishes on an open set exactly
when the class is zero almost everywhere there. -/
theorem lp_isVanishingOn_iff_ae_eq_zero {d : ℕ} {D : Set (Space d)}
    (hD : IsOpen D) (u : Lp ℂ 2 (volume : Measure (Space d))) :
    Distribution.IsVanishingOn ((u : 𝓢'(Space d, ℂ)) : 𝓢(Space d, ℂ) → ℂ) D ↔
      (u : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict D] 0 := by
  constructor
  · intro hvanish
    have hu : LocallyIntegrableOn (u : Space d → ℂ) D volume :=
      ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn D
    apply (ae_restrict_iff' hD.measurableSet).2
    refine hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hu ?_
    intro g hg hgC hgD
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgC.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    have hs : tsupport (hg₁.toSchwartzMap hg₂) ⊆ D := by
      change tsupport (Complex.ofRealCLM ∘ g) ⊆ D
      exact (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) g).trans hgD
    have hv := hvanish (hg₁.toSchwartzMap hg₂) hs
    rw [Lp.toTemperedDistribution_apply] at hv
    change (∫ x, (↑(g x) : ℂ) • u x ∂(volume : Measure (Space d))) = 0 at hv
    simpa only [Complex.real_smul, smul_eq_mul] using hv
  · intro hzero φ hφ
    rw [Lp.toTemperedDistribution_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [(ae_restrict_iff' hD.measurableSet).1 hzero] with x hx
    by_cases hxD : x ∈ D
    · simpa using show φ x • u x = 0 by rw [hx hxD, Pi.zero_apply, smul_zero]
    · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxD (hφ h))
      simp [hφx]

/-- L² representatives of iterated weak derivatives agree on an open set
where the original L² classes agree. -/
theorem ae_eq_iteratedLineDeriv_of_ae_eqOn_open {d m : ℕ} {D : Set (Space d)}
    (hD : IsOpen D) (e : Fin m → Space d)
    {u u' w w' : Lp ℂ 2 (volume : Measure (Space d))}
    (hu : (u : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict D] u')
    (hw : (w : 𝓢'(Space d, ℂ)) = iteratedLineDerivOp e (u : 𝓢'(Space d, ℂ)))
    (hw' : (w' : 𝓢'(Space d, ℂ)) = iteratedLineDerivOp e (u' : 𝓢'(Space d, ℂ))) :
    (w : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict D] w' := by
  let μ : Measure (Space d) := volume
  let emb := Lp.toTemperedDistributionCLM ℂ μ 2
  have hu0 : ((u - u' : Lp ℂ 2 μ) : Space d → ℂ) =ᵐ[μ.restrict D] 0 := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub u u'), hu]
      with x hsub hx
    rw [hsub, Pi.sub_apply, hx, sub_self, Pi.zero_apply]
  have huv := (lp_isVanishingOn_iff_ae_eq_zero hD (u - u')).2 hu0
  have hwv := Distribution.TemperedDistribution.IsVanishingOn.iteratedLineDerivOp huv e
  have hdiff : ((w - w' : Lp ℂ 2 μ) : 𝓢'(Space d, ℂ)) =
      iteratedLineDerivOp e ((u - u' : Lp ℂ 2 μ) : 𝓢'(Space d, ℂ)) := by
    let J := iteratedLineDerivOpCLM ℝ (𝓢'(Space d, ℂ)) e
    change emb (w - w') = J (emb (u - u'))
    change emb w = J (emb u) at hw
    change emb w' = J (emb u') at hw'
    rw [map_sub, map_sub, map_sub, hw, hw']
  have hres := (lp_isVanishingOn_iff_ae_eq_zero hD (w - w')).1 (hdiff ▸ hwv)
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub w w'), hres]
    with x hsub hx
  exact sub_eq_zero.mp (by simpa only [hsub, Pi.sub_apply, Pi.zero_apply] using hx)

end Sandpile.Continuum

end

section

/-! # Actual finite directional derivatives of the Sobolev carrier -/

open MeasureTheory LatticeProb.Sobolev LineDeriv
open scoped SchwartzMap

namespace Sandpile.Continuum

set_option backward.proofsInPublic true in
/-- The Fourier derivative representative is the actual iterated weak
derivative of the original physical function. -/
theorem toTemperedDistribution_derivativePhysicalL2 {d m : ℕ}
    (e : Fin m → Space d) (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    (derivativePhysicalL2 e he hs u : 𝓢'(Space d, ℂ)) =
      iteratedLineDerivOp e (physicalL2 d (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
        u : 𝓢'(Space d, ℂ)) := by
  induction m with
  | zero =>
    rw [derivativePhysicalL2_zero e he (by simpa using hs) u]
    rfl
  | succ m IH =>
    rw [derivativePhysicalL2_succ_toTemperedDistribution e he hs u,
      iteratedLineDerivOp_succ_left, IH (Fin.tail e) (fun j => he j.succ)
        (by push_cast at hs; linarith)]

/-- The usual Schwartz directional derivative represents the same weak
derivative under the canonical embedding. -/
theorem toTemperedDistribution_iteratedLineDeriv_Schwartz {d m : ℕ}
    (e : Fin m → Space d) (f : 𝓢(Space d, ℂ)) :
    (((iteratedLineDerivOp e f : 𝓢(Space d, ℂ)) :
      Lp ℂ 2 (volume : Measure (Space d))) : 𝓢'(Space d, ℂ)) =
      iteratedLineDerivOp e ((f : Lp ℂ 2 (volume : Measure (Space d))) : 𝓢'(Space d, ℂ)) := by
  simp only [Lp.toTemperedDistribution_toLp_eq]
  induction m with
  | zero => rfl
  | succ m IH =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ← IH (Fin.tail e)]
    exact (TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq
      (μ := (volume : Measure (Space d))) (iteratedLineDerivOp (Fin.tail e) f) (e 0)).symm

/-- The Fourier derivative representative agrees with the usual derivative of
a Schwartz test on every open set on which the original functions agree. -/
theorem derivativePhysicalL2_ae_eqOn_Schwartz {d m : ℕ} {D : Set (Space d)}
    (hD : IsOpen D) (e : Fin m → Space d) (he : ∀ j, ‖e j‖ ≤ 1)
    {s : ℝ} (hs : (m : ℝ) ≤ s) (hs0 : 0 ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) (f : 𝓢(Space d, ℂ))
    (hu : (physicalL2 d hs0 u : Space d → ℂ)
      =ᵐ[(volume : Measure (Space d)).restrict D] f) :
    (derivativePhysicalL2 e he hs u : Space d → ℂ)
      =ᵐ[(volume : Measure (Space d)).restrict D] (iteratedLineDerivOp e f : 𝓢(Space d, ℂ)) := by
  have hf : ((f : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ)
      =ᵐ[(volume : Measure (Space d)).restrict D] f :=
    ae_restrict_of_ae (f.coeFn_toLp 2 (volume : Measure (Space d)))
  have h := ae_eq_iteratedLineDeriv_of_ae_eqOn_open hD e (hu.trans hf.symm)
    (toTemperedDistribution_derivativePhysicalL2 e he hs u)
    (toTemperedDistribution_iteratedLineDeriv_Schwartz e f)
  exact h.trans (ae_restrict_of_ae ((iteratedLineDerivOp e f).coeFn_toLp 2
    (volume : Measure (Space d))))

end Sandpile.Continuum

end

section

/-! # Fractional Fourier moments of weighted derivative representatives -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform BigOperators

namespace Sandpile.Continuum

/-- The derivative symbol uses at most its integer order from the input weight,
leaving a bounded fractional Fourier moment whenever that total order is admissible. -/
theorem derivativeMultiplier_sq_mul_rpow_le_one {d m : ℕ} (e : Fin m → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s θ : ℝ} (hθ : 0 ≤ θ) (hs : (m : ℝ) + θ ≤ s)
    (ξ : Space d) : ‖derivativeMultiplier e s ξ‖ ^ 2 * ‖ξ‖ ^ (2 * θ) ≤ 1 := by
  let B : ℝ := 1 + (2 * Real.pi * ‖ξ‖) ^ 2
  have hB : 1 ≤ B := le_add_of_nonneg_right (sq_nonneg _)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hB0 : 0 ≤ B := hBpos.le
  have hsplit : derivativeMultiplier e s ξ =
      derivativeMultiplier e m ξ * (sobolevWeight (((m : ℝ) - s) / 2) ξ : ℂ) := by
    unfold derivativeMultiplier
    rw [mul_assoc, ← Complex.ofReal_mul]
    congr 2
    change B ^ (-s / 2) = B ^ (-(m : ℝ) / 2) * B ^ (((m : ℝ) - s) / 2)
    rw [← Real.rpow_add hBpos]
    congr 1
    ring
  have hn : ‖derivativeMultiplier e s ξ‖ ≤ B ^ (((m : ℝ) - s) / 2) := by
    rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sobolevWeight_nonneg _ _)]
    exact mul_le_of_le_one_left (sobolevWeight_nonneg _ _)
      (norm_derivativeMultiplier_le_one e he le_rfl ξ)
  have hn2 : ‖derivativeMultiplier e s ξ‖ ^ 2 ≤ B ^ ((m : ℝ) - s) := by
    calc
      _ ≤ (B ^ (((m : ℝ) - s) / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn _
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]
        norm_num
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hξB : ‖ξ‖ ^ 2 ≤ B := by
    have hnorm : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (norm_nonneg ξ)
    exact (pow_le_pow_left₀ (norm_nonneg ξ) hnorm 2).trans
      (le_add_of_nonneg_left (by norm_num))
  have hξ : ‖ξ‖ ^ (2 * θ) ≤ B ^ θ := by
    rw [Real.rpow_mul (norm_nonneg ξ), Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) hξB hθ
  calc
    _ ≤ B ^ ((m : ℝ) - s) * B ^ θ := mul_le_mul hn2 hξ (by positivity) (by positivity)
    _ = B ^ ((m : ℝ) - s + θ) := (Real.rpow_add hBpos _ _).symm
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith)

/-- The literal isotropic Fourier moment is bounded by the squared input L² norm. -/
theorem lintegral_derivativeFourierMoment_le {d m : ℕ} (e : Fin m → Space d)
    (he : ∀ j, ‖e j‖ ≤ 1) {s θ : ℝ} (hθ : 0 ≤ θ) (hs : (m : ℝ) + θ ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Space d))) :
    (∫⁻ ξ : Space d, ENNReal.ofReal
        (‖(𝓕 (derivativePhysicalL2 e he (by linarith : (m : ℝ) ≤ s) u) :
          Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2 * ‖ξ‖ ^ (2 * θ))) ≤ ‖u‖ₑ ^ 2 := by
  rw [← lintegral_sq_norm_L2 u]
  apply lintegral_mono_ae
  filter_upwards [fourier_derivativePhysicalL2_ae e he (by linarith : (m : ℝ) ≤ s) u]
    with ξ hξ
  apply ENNReal.ofReal_le_ofReal
  rw [hξ, norm_mul, mul_pow, mul_right_comm]
  exact mul_le_of_le_one_left (sq_nonneg _) (derivativeMultiplier_sq_mul_rpow_le_one e he hθ hs ξ)

end Sandpile.Continuum

end

section

/-! # Fractional energies of derivative representatives -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform

namespace Sandpile.Continuum

/-- The isotropic fractional energy of every weighted derivative representative
is bounded uniformly in its order and its unit-bounded directions. -/
theorem exists_fractionalEnergy_derivativePhysicalL2_le {d : ℕ} (hd : 1 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (e : Fin m → Space d)
      (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) + θ ≤ s)
      (u : Lp ℂ 2 (volume : Measure (Space d))),
      fractionalEnergy θ (derivativePhysicalL2 e he (by linarith : (m : ℝ) ≤ s) u) ≤
        ENNReal.ofReal C * ‖u‖ₑ ^ 2 := by
  obtain ⟨C, hC, hfourier⟩ := exists_fractionalSeminorm_L2_fourier_eq hd hθ hθ'
  refine ⟨C, hC, ?_⟩
  intro m e he s hs u
  rw [fractionalEnergy, hfourier]
  exact mul_le_mul_right (lintegral_derivativeFourierMoment_le e he hθ.le hs u) _

/-- The fractional energy along any unit-bounded direction obeys the same
uniform bound on weighted derivative representatives. -/
theorem exists_directionalEnergy_derivativePhysicalL2_le {d : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (e : Fin m → Space d)
      (he : ∀ j, ‖e j‖ ≤ 1) {s : ℝ} (hs : (m : ℝ) + θ ≤ s)
      (u : Lp ℂ 2 (volume : Measure (Space d))) (v : Space d) (hv : ‖v‖ ≤ 1),
      directionalEnergy θ v (derivativePhysicalL2 e he (by linarith : (m : ℝ) ≤ s) u) ≤
        ENNReal.ofReal C * ‖u‖ₑ ^ 2 := by
  obtain ⟨C, hC, hfourier⟩ := exists_directionalFractionalSeminorm_L2_fourier_eq (d := d) hθ hθ'
  refine ⟨C, hC, ?_⟩
  intro m e he s hs u v hv
  let w := derivativePhysicalL2 e he (by linarith : (m : ℝ) ≤ s) u
  have hmoment : (∫⁻ ξ : Space d, ENNReal.ofReal
      (‖(𝓕 w : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2 * ‖ξ‖ ^ (2 * θ))) ≤ ‖u‖ₑ ^ 2 :=
    lintegral_derivativeFourierMoment_le e he hθ.le hs u
  change directionalEnergy θ v w ≤ _
  rw [directionalEnergy, hfourier]
  apply mul_le_mul_right
  refine (lintegral_mono fun ξ => ?_).trans hmoment
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
  have hvξ : ‖v‖ * ‖ξ‖ ≤ ‖ξ‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (norm_nonneg ξ)
  exact (abs_real_inner_le_norm v ξ).trans hvξ

end Sandpile.Continuum

end

section

/-! # Physical mass of a supported test -/

open MeasureTheory LatticeProb.Sobolev Set
open scoped ENNReal SchwartzMap

namespace Sandpile.Continuum

/-- A supported test has no more physical mass than any extension of its restriction. -/
theorem enorm_sq_toLp_le_of_ae_eqOn {d : ℕ} {D : Set (Space d)} (hD : IsOpen D)
    (f : 𝓢(Space d, ℂ)) (hf : tsupport f ⊆ D)
    (u : Lp ℂ 2 (volume : Measure (Space d)))
    (hu : (f : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict D] u) :
    ‖f.toLp 2‖ₑ ^ 2 ≤ ‖u‖ₑ ^ 2 := by
  have hu' : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ D → f x = u x :=
    (ae_restrict_iff' hD.measurableSet).1 hu
  rw [← lintegral_sq_norm_L2 (f.toLp 2 (volume : Measure (Space d))), ← lintegral_sq_norm_L2 u]
  apply lintegral_mono_ae
  filter_upwards [f.coeFn_toLp 2 (volume : Measure (Space d)), hu'] with x hfx hux
  rw [hfx]
  by_cases hx : x ∈ D
  · rw [hux hx]
  · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hf h))
    simp [hz]

/-- Fractional energy depends only on the almost-everywhere class of its representative. -/
theorem fractionalEnergy_congr_ae {d : ℕ} {θ : ℝ} {f g : Space d → ℂ}
    (h : f =ᵐ[(volume : Measure (Space d))] g) :
    fractionalEnergy θ f = fractionalEnergy θ g := by
  unfold fractionalEnergy
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  rw [hx, hy]

end Sandpile.Continuum

end
