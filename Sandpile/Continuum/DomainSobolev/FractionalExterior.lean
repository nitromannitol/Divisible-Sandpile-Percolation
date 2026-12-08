module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import LatticeProb.Analysis.Sobolev.Defs

@[expose] public section

/-! # Fractional kernels outside a domain -/

section

/-! # Integrability of the fractional kernel away from the origin -/

open MeasureTheory LatticeProb.Sobolev

namespace Sandpile.Continuum

/-- The fractional Sobolev kernel has finite integral outside the unit ball. -/
theorem integrableOn_fractionalKernel_exterior {d : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun z : Space d => ‖z‖ ^ (-(d : ℝ) - 2 * θ)) {z | 1 ≤ ‖z‖} := by
  let r : ℝ := d + 2 * θ
  have hr : 0 < r := by dsimp [r]; positivity
  have hdr : (Module.finrank ℝ (Space d) : ℝ) < r := by
    rw [show Module.finrank ℝ (Space d) = d by simp [Space]]
    dsimp [r]
    linarith
  have hbound := (integrable_one_add_norm (μ := (volume : Measure (Space d))) hdr).const_mul
    ((2 : ℝ) ^ r)
  apply hbound.integrableOn.mono'
  · exact (measurable_norm.pow_const _).aestronglyMeasurable
  · apply (ae_restrict_iff' (measurableSet_le measurable_const measurable_norm)).2
    apply Filter.Eventually.of_forall
    intro z hz
    change 1 ≤ ‖z‖ at hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖z‖)
      (show 1 + ‖z‖ ≤ 2 * ‖z‖ by linarith) (show -r ≤ 0 by linarith)
    rw [Real.mul_rpow (by norm_num) (norm_nonneg z)] at hpow
    have hpower : (2 : ℝ) ^ r * (2 : ℝ) ^ (-r) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hh := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) r)
    rw [← mul_assoc, hpower, one_mul] at hh
    convert hh using 1
    congr 2
    dsimp [r]
    ring

end Sandpile.Continuum

end

section

/-! # Scaling of the fractional kernel outside a ball -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- The fractional kernel integral outside radius δ scales by δ⁻²ᶿ. -/
theorem lintegral_fractionalKernel_exterior_scale (d : ℕ) (θ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    (∫⁻ z : Space d in {z | δ ≤ ‖z‖}, ENNReal.ofReal (‖z‖ ^ (-(d : ℝ) - 2 * θ))) =
      ENNReal.ofReal (δ ^ (-2 * θ)) *
        ∫⁻ z : Space d in {z | 1 ≤ ‖z‖}, ENNReal.ofReal (‖z‖ ^ (-(d : ℝ) - 2 * θ)) := by
  let μ : Measure (Space d) := volume
  let e : ℝ := -(d : ℝ) - 2 * θ
  let f : Space d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ e)
  let S : Set (Space d) := {z | 1 ≤ ‖z‖}
  let g : Space d → Space d := fun z => δ⁻¹ • z
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hg : Measurable g := measurable_const_smul _
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
  have hgS : g ⁻¹' S = {z | δ ≤ ‖z‖} := by
    ext z
    change (1 ≤ ‖δ⁻¹ • z‖) ↔ δ ≤ ‖z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), ← div_eq_inv_mul,
      le_div_iff₀ hδ, one_mul]
  have hpoint (z : Space d) : f z = ENNReal.ofReal (δ ^ e) * f (g z) := by
    have hz : ‖z‖ = δ * ‖g z‖ := by
      change ‖z‖ = δ * ‖δ⁻¹ • z‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ),
        ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    change ENNReal.ofReal (‖z‖ ^ e) = ENNReal.ofReal (δ ^ e) * ENNReal.ofReal (‖g z‖ ^ e)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
    conv_lhs => rw [hz, Real.mul_rpow hδ.le (norm_nonneg _)]
  have hmap : Measure.map g μ = ENNReal.ofReal (δ ^ d) • μ := by
    change Measure.map (δ⁻¹ • ·) μ = _
    rw [Measure.map_addHaar_smul μ (inv_ne_zero hδ.ne')]
    rw [show Module.finrank ℝ (Space d) = d by simp [Space]]
    rw [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hδ.le _)]
  have hweight : ENNReal.ofReal (δ ^ e) * ENNReal.ofReal (δ ^ d) =
      ENNReal.ofReal (δ ^ (-2 * θ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ← Real.rpow_natCast,
      ← Real.rpow_add hδ]
    congr 2
    dsimp [e]
    ring
  change (∫⁻ z in {z | δ ≤ ‖z‖}, f z ∂μ) =
    ENNReal.ofReal (δ ^ (-2 * θ)) * ∫⁻ z in S, f z ∂μ
  calc
    _ = ∫⁻ z in {z | δ ≤ ‖z‖}, ENNReal.ofReal (δ ^ e) * f (g z) ∂μ :=
      lintegral_congr hpoint
    _ = ENNReal.ofReal (δ ^ e) * ∫⁻ z in {z | δ ≤ ‖z‖}, f (g z) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (δ ^ e) * ∫⁻ y in S, f y ∂Measure.map g μ := by
      rw [setLIntegral_map hS hf hg, hgS]
    _ = _ := by
      rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hweight]

end Sandpile.Continuum

end

section

/-! # Exterior fractional kernel near the boundary -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- Integrating the fractional kernel outside a domain gives at most a constant
times the inverse fractional power of the distance to its complement. -/
theorem lintegral_fractionalKernel_compl_le {d : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ {D : Set (Space d)}, IsOpen D → Dᶜ.Nonempty → ∀ ⦃x⦄, x ∈ D →
        (∫⁻ y in Dᶜ, ENNReal.ofReal (‖x - y‖ ^ (-(d : ℝ) - 2 * θ))) ≤
          ENNReal.ofReal (Metric.infDist x Dᶜ ^ (-2 * θ)) * C := by
  let f : Space d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ (-(d : ℝ) - 2 * θ))
  refine ⟨(∫⁻ z : Space d in {z | 1 ≤ ‖z‖}, f z),
    (integrableOn_fractionalKernel_exterior hθ).lintegral_lt_top, ?_⟩
  intro D hD hn x hx
  let δ := Metric.infDist x Dᶜ
  have hδ : 0 < δ := (hD.isClosed_compl.notMem_iff_infDist_pos hn).mp (by simpa using hx)
  let S : Set (Space d) := {z | δ ≤ ‖z‖}
  let g : Space d → Space d := fun y => x - y
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
  have hsub : Dᶜ ⊆ g ⁻¹' S := by
    intro y hy
    change δ ≤ ‖x - y‖
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hy
  have hg : MeasurePreserving g volume volume := volume.measurePreserving_sub_left x
  calc
    _ ≤ ∫⁻ y in g ⁻¹' S, f (g y) := lintegral_mono_set hsub
    _ = ∫⁻ z in S, f z := hg.setLIntegral_comp_preimage hS hf
    _ = _ := lintegral_fractionalKernel_exterior_scale d θ hδ

end Sandpile.Continuum

end

section

/-! # Fractional energy of a zero-extended test -/

open MeasureTheory LatticeProb.Sobolev Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- The squared whole-space difference seminorm with the fractional kernel. -/
noncomputable def fractionalEnergy {d : ℕ} (θ : ℝ) (f : Space d → ℂ) : ℝ≥0∞ :=
  ∫⁻ x : Space d, ∫⁻ y : Space d, ENNReal.ofReal (‖f y - f x‖ ^ 2) *
    ENNReal.ofReal (‖x - y‖ ^ (-(d : ℝ) - 2 * θ))

/-- The boundary-weight term arising from jumps to the complement. -/
noncomputable def fractionalBoundaryEnergy {d : ℕ} (θ : ℝ) (D : Set (Space d))
    (f : Space d → ℂ) : ℝ≥0∞ :=
  ∫⁻ x in D, ENNReal.ofReal (‖f x‖ ^ 2 * Metric.infDist x Dᶜ ^ (-2 * θ))

/-- A test that is zero off D has fractional energy bounded by the energy of
any extension on D plus twice the weighted boundary correction. -/
theorem exists_fractionalEnergy_le_of_ae_eqOn_open {d : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {D : Set (Space d)}, IsOpen D → Dᶜ.Nonempty →
      ∀ {f u : Space d → ℂ}, Measurable f →
      (∀ x ∉ D, f x = 0) → f =ᵐ[(volume : Measure (Space d)).restrict D] u →
        fractionalEnergy θ f ≤ fractionalEnergy θ u + (2 * C) * fractionalBoundaryEnergy θ D f := by
  obtain ⟨C, hC, hexterior⟩ := lintegral_fractionalKernel_compl_le (d := d) hθ
  refine ⟨C, hC, ?_⟩
  intro D hD hne f u hf hzero heq
  let K₀ : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (‖x - y‖ ^ (-(d : ℝ) - 2 * θ))
  let K : Space d → Space d → ℝ≥0∞ := fun x y => ENNReal.ofReal (‖f y - f x‖ ^ 2) * K₀ x y
  have hK : Measurable (Function.uncurry K) := by
    unfold K K₀ Function.uncurry
    fun_prop
  have hsplit (S : Set (Space d)) :
      (∫⁻ x in S, ∫⁻ y, K x y) =
        (∫⁻ x in S, ∫⁻ y in D, K x y) + ∫⁻ x in S, ∫⁻ y in Dᶜ, K x y := by
    calc
      _ = ∫⁻ x in S, ((∫⁻ y in D, K x y) + ∫⁻ y in Dᶜ, K x y) :=
        lintegral_congr fun x => (lintegral_add_compl (K x) hD.measurableSet).symm
      _ = _ := lintegral_add_left (hK.lintegral_prod_right (ν := volume.restrict D)) _
  have hsymm : (∫⁻ x in Dᶜ, ∫⁻ y in D, K x y) = ∫⁻ x in D, ∫⁻ y in Dᶜ, K x y := by
    rw [lintegral_lintegral_swap (f := K) hK.aemeasurable]
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    unfold K K₀
    rw [norm_sub_rev (f x) (f y), norm_sub_rev y x]
  have hcc : (∫⁻ x in Dᶜ, ∫⁻ y in Dᶜ, K x y) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hD.measurableSet.compl] with x hx
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hD.measurableSet.compl] with y hy
    simp [K, hzero x hx, hzero y hy]
  have hdd : (∫⁻ x in D, ∫⁻ y in D, K x y) ≤ fractionalEnergy θ u := by
    let J : Space d → Space d → ℝ≥0∞ := fun x y => ENNReal.ofReal (‖u y - u x‖ ^ 2) * K₀ x y
    calc
      _ = ∫⁻ x in D, ∫⁻ y in D, J x y := by
        apply lintegral_congr_ae
        filter_upwards [heq] with x hx
        apply lintegral_congr_ae
        filter_upwards [heq] with y hy
        simp only [K, J, hx, hy]
      _ ≤ ∫⁻ x in D, ∫⁻ y, J x y := lintegral_mono fun x => setLIntegral_le_lintegral _ _
      _ ≤ fractionalEnergy θ u := setLIntegral_le_lintegral _ _
  have hdc : (∫⁻ x in D, ∫⁻ y in Dᶜ, K x y) ≤ C * fractionalBoundaryEnergy θ D f := by
    rw [fractionalBoundaryEnergy, ← lintegral_const_mul' _ _ hC.ne]
    apply setLIntegral_mono' hD.measurableSet
    intro x hx
    have hmul : (∫⁻ y in Dᶜ, K x y) =
        ENNReal.ofReal (‖f x‖ ^ 2) * ∫⁻ y in Dᶜ, K₀ x y := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hD.measurableSet.compl] with y hy
      simp [K, hzero y hy]
    rw [hmul]
    calc
      _ ≤ ENNReal.ofReal (‖f x‖ ^ 2) *
          (ENNReal.ofReal (Metric.infDist x Dᶜ ^ (-2 * θ)) * C) :=
        mul_le_mul_right (hexterior hD hne hx) _
      _ = _ := by rw [ENNReal.ofReal_mul (sq_nonneg _)]; ac_rfl
  have hall : fractionalEnergy θ f =
      (∫⁻ x in D, ∫⁻ y in D, K x y) + 2 * (∫⁻ x in D, ∫⁻ y in Dᶜ, K x y) := by
    change (∫⁻ x, ∫⁻ y, K x y) = _
    rw [← lintegral_add_compl (fun x => ∫⁻ y, K x y) hD.measurableSet,
      hsplit D, hsplit Dᶜ, hsymm, hcc, add_zero, two_mul, ← add_assoc]
  rw [hall, mul_assoc]
  exact add_le_add hdd (mul_le_mul_right hdc _)

end Sandpile.Continuum

end
