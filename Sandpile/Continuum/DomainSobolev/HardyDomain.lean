module

public import Sandpile.Continuum.DomainSobolev.HardyInterval
public import Sandpile.Continuum.DomainSobolev.GraphCharts
public import LatticeProb.Analysis.Sobolev.DualityAssembly
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Sandpile.Continuum.DomainSobolev.FractionalExterior

@[expose] public section

/-! # Fractional Hardy estimates on bounded domains -/

section

/-! # Fractional Hardy bounds on vertical graph cylinders -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- Integrate the one-dimensional bound over the horizontal coordinate of a
graph cylinder, keeping the whole-line energies of the given extension. -/
theorem exists_lintegral_graphBoundaryWeight_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {θ L : ℝ} (hθ : 0 < θ) (hcritical : 2 * θ ≠ 1) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Set X) (b : X → ℝ)
      {g u : X × ℝ → ℝ}, MeasurableSet A → Measurable g → Measurable u →
      (∀ᵐ p ∂μ.prod volume,
        p.1 ∈ A → p.2 - b p.1 ∈ Ioo 0 L → g p = u p) →
      (∀ a ∈ A,
        (∫⁻ t in Ioo 0 L, ENNReal.ofReal (g (a, t + b a) ^ 2 * t ^ (-2 * θ))) ≠ ∞) →
      (∫⁻ a in A, (∫⁻ t in Ioo 0 L,
        ENNReal.ofReal (g (a, t + b a) ^ 2 * t ^ (-2 * θ))) ∂μ) ≤
        ENNReal.ofReal C * ((∫⁻ a, (∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((u (a, x) - u (a, y)) ^ 2 * |x - y| ^ (-1 - 2 * θ))) ∂μ) +
          ∫⁻ a, (∫⁻ x : ℝ, ENNReal.ofReal (u (a, x) ^ 2)) ∂μ) := by
  obtain ⟨C, hC, hline⟩ := exists_lintegral_boundaryWeight_le_line_extension hθ hcritical hL
  refine ⟨C, hC, ?_⟩
  intro A b g u hA hg hu heq hfin
  let J : X → ℝ≥0∞ := fun a => ∫⁻ x : ℝ, ∫⁻ y : ℝ,
    ENNReal.ofReal ((u (a, x) - u (a, y)) ^ 2 * |x - y| ^ (-1 - 2 * θ))
  let N : X → ℝ≥0∞ := fun a => ∫⁻ x : ℝ, ENNReal.ofReal (u (a, x) ^ 2)
  have hN : Measurable N := by
    exact Measurable.lintegral_prod_right' (by fun_prop : Measurable
      (fun p : X × ℝ => ENNReal.ofReal (u p ^ 2)))
  have hJ : Measurable J := by
    have hKernel : Measurable (fun p : (X × ℝ) × ℝ => ENNReal.ofReal
        ((u p.1 - u (p.1.1, p.2)) ^ 2 * |p.1.2 - p.2| ^ (-1 - 2 * θ))) := by fun_prop
    exact (hKernel.lintegral_prod_right' (ν := (volume : Measure ℝ))).lintegral_prod_right'
  have hslices := Measure.ae_ae_of_ae_prod heq
  have hbound : ∀ᵐ a ∂μ, a ∈ A →
      (∫⁻ t in Ioo 0 L, ENNReal.ofReal (g (a, t + b a) ^ 2 * t ^ (-2 * θ))) ≤
        ENNReal.ofReal C * (J a + N a) := by
    filter_upwards [hslices] with a ha haA
    have htranslated : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 L →
        g (a, t + b a) = u (a, t + b a) := by
      have hadd := measurePreserving_add_right (volume : Measure ℝ) (b a)
      have hab := hadd.quasiMeasurePreserving.ae ha
      filter_upwards [hab] with t ht hmem
      exact ht haA (by simpa only [add_sub_cancel_right] using hmem)
    have hslice : (fun t => g (a, t + b a)) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 L)]
        (fun t => u (a, t + b a)) := (ae_restrict_iff' measurableSet_Ioo).2 htranslated
    exact hline (hg.comp (by fun_prop)) (hu.comp (by fun_prop)) (b a) hslice (hfin a haA)
  calc
    _ ≤ ∫⁻ a in A, ENNReal.ofReal C * (J a + N a) ∂μ := by
      apply lintegral_mono_ae
      exact (ae_restrict_iff' hA).2 hbound
    _ ≤ ∫⁻ a, ENNReal.ofReal C * (J a + N a) ∂μ := setLIntegral_le_lintegral _ _
    _ = _ := by
      change (∫⁻ a, ENNReal.ofReal C * (J + N) a ∂μ) =
        ENNReal.ofReal C * ((∫⁻ a, J a ∂μ) + ∫⁻ a, N a ∂μ)
      rw [lintegral_const_mul _ (hJ.add hN)]
      exact congrArg (ENNReal.ofReal C * ·) (lintegral_add_left hJ N)

end Sandpile.Continuum

end

section

/-! # The actual compact test is admissible on every interior vertical slice -/

open MeasureTheory Set Metric
open scoped ENNReal Topology

namespace Sandpile.Continuum.LocalBoundaryGraph

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D : Set E} {c : E} (G : LocalBoundaryGraph X E D c)

/-- A compactly supported test inside D is bounded and vanishes near the graph
point on each vertical line. Its weighted integral on that line is finite. -/
theorem lintegral_graphLineWeight_lt_top {θ : ℝ} (hθ : 0 ≤ θ)
    {g : E → ℝ} (hg : Continuous g) (hC : HasCompactSupport g) (hD : tsupport g ⊆ D)
    {a : X} (ha : a ∈ ball 0 G.stripRadius) :
    (∫⁻ t in Ioo 0 (G.radius / 4), ENNReal.ofReal
      (g (rigidChart G.coordinates c (a, G.height a + t)) ^ 2 * t ^ (-2 * θ))) < ∞ := by
  let T := rigidChart G.coordinates c
  let p := T (a, G.height a)
  let v := G.coordinates (WithLp.toLp 2 (0, 1))
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hC
  have hp : p ∉ tsupport g := fun hp => (G.graphPoint_mem_compl ha) (hD hp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport g).isOpen_compl p hp
  refine lintegral_boundaryWeight_lt_top (M := M) hθ hε (fun t _ => ?_) ?_
  · simpa only [← Real.norm_eq_abs] using hM (T (a, G.height a + t))
  · intro t ht htε
    apply image_eq_zero_of_notMem_tsupport
    apply hball
    apply mem_ball.mpr
    have heq := rigidChart_vertical G.coordinates c a (G.height a + t) t
    rw [add_sub_cancel_right] at heq
    change p = T (a, G.height a + t) - t • v at heq
    rw [dist_eq_norm, heq, sub_sub_cancel, norm_smul, norm_rigidChart_direction,
      mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
    exact htε

end Sandpile.Continuum.LocalBoundaryGraph

end

section

/-! # Directional fractional energy in product coordinates -/

open MeasureTheory
open scoped ENNReal

namespace Sandpile.Continuum

/-- In coordinates that intertwine vertical and ambient translations and
preserve volume, the integrated line energy is the ambient directional energy. -/
theorem lintegral_fractionalLine_eq_directional
    {X E F : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (ν : Measure E) [SFinite ν]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (T : X × ℝ ≃ᵐ E) (hT : MeasurePreserving T (μ.prod volume) ν)
    (v : E) (hvertical : ∀ a x z, T (a, x - z) = T (a, x) - z • v)
    {u : E → F} (hu : Measurable u) (θ : ℝ) :
    (∫⁻ a, (∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ENNReal.ofReal (‖u (T (a, x)) - u (T (a, y))‖ ^ 2 * |x - y| ^ (-1 - 2 * θ))) ∂μ) =
      ∫⁻ z : ℝ, (∫⁻ p, ENNReal.ofReal (‖u (p - z • v) - u p‖ ^ 2) *
        ENNReal.ofReal (|z| ^ (-1 - 2 * θ)) ∂ν) := by
  let K : E → ℝ → ℝ≥0∞ := fun p z =>
    ENNReal.ofReal (‖u (p - z • v) - u p‖ ^ 2) * ENNReal.ofReal (|z| ^ (-1 - 2 * θ))
  have hK : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    fun_prop
  have hsort (a : X) (x : ℝ) :
      (∫⁻ y : ℝ, ENNReal.ofReal
        (‖u (T (a, x)) - u (T (a, y))‖ ^ 2 * |x - y| ^ (-1 - 2 * θ))) =
        ∫⁻ z : ℝ, K (T (a, x)) z := by
    have hsec : Measurable (K (T (a, x))) := by
      unfold K
      fun_prop
    rw [← ((volume : Measure ℝ).measurePreserving_sub_left x).lintegral_comp hsec]
    apply lintegral_congr
    intro y
    have hxy : x - (x - y) = y := by ring
    change ENNReal.ofReal
      (‖u (T (a, x)) - u (T (a, y))‖ ^ 2 * |x - y| ^ (-1 - 2 * θ)) =
        ENNReal.ofReal (‖u (T (a, x) - (x - y) • v) - u (T (a, x))‖ ^ 2) *
          ENNReal.ofReal (|x - y| ^ (-1 - 2 * θ))
    rw [← hvertical a x (x - y), hxy, norm_sub_rev, ENNReal.ofReal_mul (sq_nonneg _)]
  have hmKernel : Measurable (fun p : E => ∫⁻ z : ℝ, K p z) :=
    Measurable.lintegral_prod_right (ν := (volume : Measure ℝ)) (f := K) hK
  have hmInner : Measurable (fun q : X × ℝ => ∫⁻ z : ℝ, K (T q) z) := by
    change Measurable ((fun p : E => ∫⁻ z : ℝ, K p z) ∘ T)
    exact hmKernel.comp T.measurable
  calc
    _ = ∫⁻ a, (∫⁻ x : ℝ, ∫⁻ z : ℝ, K (T (a, x)) z) ∂μ := by
      apply lintegral_congr
      intro a
      exact lintegral_congr (hsort a)
    _ = ∫⁻ q, (∫⁻ z : ℝ, K (T q) z) ∂μ.prod volume :=
      (lintegral_prod _ hmInner.aemeasurable).symm
    _ = ∫⁻ p, (∫⁻ z : ℝ, K p z) ∂ν := hT.lintegral_comp hmKernel
    _ = _ := lintegral_lintegral_swap (f := K) hK.aemeasurable

end Sandpile.Continuum

end

section

/-! # Comparing the ambient boundary weight and the normal-line weight -/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Sandpile.Continuum.LocalBoundaryGraph

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {D : Set E} {c : E} (G : LocalBoundaryGraph X E D c)

/-- In a small boundary ball, the weighted integral of a physical test is
controlled by the vertical weighted integral on the containing graph strip. -/
theorem exists_lintegral_boundaryBall_le_graphStrip (hD : IsOpen D)
    (hne : Dᶜ.Nonempty) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, Measurable g →
      (∫⁻ p in D ∩ ball c ρ, ENNReal.ofReal (g p ^ 2 * infDist p Dᶜ ^ (-2 * θ))) ≤
        ENNReal.ofReal C * ∫⁻ a in ball 0 G.stripRadius,
          ∫⁻ t in Ioo 0 (G.radius / 4),
            ENNReal.ofReal
              (g (rigidChart G.coordinates c (a, G.height a + t)) ^ 2 * t ^ (-2 * θ)) := by
  classical
  obtain ⟨ρ, hρ, hcover⟩ := G.exists_neighbourhood_subset_strip
  let A := ball (0 : X) G.stripRadius
  let I := Ioo 0 (G.radius / 4)
  let U := D ∩ ball c ρ
  let T := rigidChart G.coordinates c
  let B : ℝ := 1 + G.slope
  let C : ℝ := B ^ (2 * θ)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨ρ, hρ, C, Real.rpow_pos_of_pos hB _, ?_⟩
  intro g hg
  let F : E → ℝ≥0∞ := fun p => ENNReal.ofReal (g p ^ 2 * infDist p Dᶜ ^ (-2 * θ))
  let W : X → ℝ → ℝ≥0∞ := fun a t =>
    ENNReal.ofReal (g (T (a, G.height a + t)) ^ 2 * t ^ (-2 * θ))
  have hF : Measurable F := by
    have hδ : Measurable (fun p : E => infDist p Dᶜ) :=
      (continuous_infDist_pt Dᶜ).measurable
    exact ENNReal.measurable_ofReal.comp ((hg.pow_const 2).mul (hδ.pow_const _))
  have hU : MeasurableSet U := hD.measurableSet.inter measurableSet_ball
  have hA : MeasurableSet A := measurableSet_ball
  have hI : MeasurableSet I := measurableSet_Ioo
  have hUFT : Measurable (U.indicator F ∘ T) := (hF.indicator hU).comp T.measurable
  have huv (a : X) (t : ℝ) (h : T (a, G.height a + t) ∈ U) : a ∈ A ∧ t ∈ I := by
    obtain ⟨a', ha', t', ht', heq⟩ := hcover _ h
    have hpair := T.injective heq
    have haeq : a = a' := congrArg Prod.fst hpair
    have hyeq : G.height a + t = G.height a' + t' := congrArg Prod.snd hpair
    subst a'
    have hteq : t = t' := by linarith
    exact ⟨ha', hteq ▸ ht'⟩
  have hweight (a : X) (ha : a ∈ A) (t : ℝ) (ht : t ∈ I) :
      infDist (T (a, G.height a + t)) Dᶜ ^ (-2 * θ) ≤ C * t ^ (-2 * θ) := by
    have hdist := (G.strip_mem_and_height_le_infDist hne ha ht).2
    have ht0 : 0 < t := ht.1
    calc
      _ ≤ (t / B) ^ (-2 * θ) :=
        Real.rpow_le_rpow_of_nonpos (div_pos ht0 hB) hdist (by linarith)
      _ = _ := by
        rw [Real.div_rpow ht0.le hB.le, show -2 * θ = -(2 * θ) by ring,
          Real.rpow_neg hB.le]
        change t ^ (-(2 * θ)) / (B ^ (2 * θ))⁻¹ = B ^ (2 * θ) * t ^ (-(2 * θ))
        rw [div_inv_eq_mul, mul_comm]
  have hmove (a : X) :
      (∫⁻ y : ℝ, (U.indicator F ∘ T) (a, y)) =
        ∫⁻ t : ℝ, U.indicator F (T (a, G.height a + t)) := by
    have hsection : Measurable (fun y : ℝ => (U.indicator F ∘ T) (a, y)) :=
      hUFT.comp measurable_prodMk_left
    have hpres := measurePreserving_add_left (volume : Measure ℝ) (G.height a)
    exact (hpres.lintegral_comp hsection).symm
  have hpressed (a : X) :
      (∫⁻ t : ℝ, U.indicator F (T (a, G.height a + t))) ≤
        A.indicator (fun a => ENNReal.ofReal C * ∫⁻ t in I, W a t) a := by
    by_cases ha : a ∈ A
    · rw [indicator_of_mem ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator hI]
      apply lintegral_mono
      intro t
      dsimp only
      by_cases hmem : T (a, G.height a + t) ∈ U
      · have ht := (huv a t hmem).2
        rw [indicator_of_mem hmem, indicator_of_mem ht]
        simp only [F, W, ← ENNReal.ofReal_mul (show 0 ≤ C by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [mul_left_comm C]
          exact mul_le_mul_of_nonneg_left (hweight a ha t ht) (sq_nonneg _))
      · simp [indicator_of_notMem hmem]
    · rw [indicator_of_notMem ha]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only
      simp only [indicator_of_notMem (fun h => ha (huv a t h).1), Pi.zero_apply]
  calc
    _ = ∫⁻ p, U.indicator F p := (lintegral_indicator hU F).symm
    _ = ∫⁻ q, (U.indicator F ∘ T) q ∂(volume : Measure X).prod volume :=
      ((measurePreserving_rigidChart G.coordinates c).lintegral_comp (hF.indicator hU)).symm
    _ = ∫⁻ a : X, ∫⁻ y : ℝ, (U.indicator F ∘ T) (a, y) :=
      lintegral_prod _ hUFT.aemeasurable
    _ = ∫⁻ a : X, ∫⁻ t : ℝ, U.indicator F (T (a, G.height a + t)) :=
      lintegral_congr hmove
    _ ≤ ∫⁻ a : X, A.indicator (fun a => ENNReal.ofReal C * ∫⁻ t in I, W a t) a :=
      lintegral_mono hpressed
    _ = _ := by rw [lintegral_indicator hA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Sandpile.Continuum.LocalBoundaryGraph

end

section

/-! # Hardy estimates of actual tests in a boundary ball -/

open MeasureTheory Set Metric
open scoped ENNReal Topology

namespace Sandpile.Continuum

/-- The squared fractional seminorm along one fixed direction, integrated
over the ambient space. -/
noncomputable def directionalEnergy {E F : Type*}
    [MeasureSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (θ : ℝ) (v : E) (u : E → F) : ℝ≥0∞ :=
  ∫⁻ z : ℝ, ∫⁻ p : E, ENNReal.ofReal (‖u (p - z • v) - u p‖ ^ 2) *
    ENNReal.ofReal (|z| ^ (-1 - 2 * θ))

namespace LocalBoundaryGraph

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {D : Set E} {c : E} (G : LocalBoundaryGraph X E D c)

/-- The actual Hardy boundary integral over a boundary ball is bounded by
the directional fractional energy and L² energy of any extension from D. -/
theorem exists_lintegral_boundaryBall_le_directional (hD : IsOpen D)
    (hne : Dᶜ.Nonempty) {θ : ℝ} (hθ : 0 < θ) (hcritical : 2 * θ ≠ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {g u : E → ℝ},
      Continuous g → HasCompactSupport g → tsupport g ⊆ D → Measurable u →
      g =ᵐ[(volume : Measure E).restrict D] u →
      (∫⁻ p in D ∩ ball c ρ, ENNReal.ofReal (g p ^ 2 * infDist p Dᶜ ^ (-2 * θ))) ≤
        ENNReal.ofReal C *
          (directionalEnergy θ (G.coordinates (WithLp.toLp 2 (0, 1))) u +
            ∫⁻ p : E, ENNReal.ofReal (u p ^ 2)) := by
  obtain ⟨ρ, hρ, C₁, hC₁, hball⟩ := G.exists_lintegral_boundaryBall_le_graphStrip hD hne hθ.le
  obtain ⟨C₂, hC₂, hline⟩ := exists_lintegral_graphBoundaryWeight_le (volume : Measure X)
    hθ hcritical (show 0 < G.radius / 4 by linarith [G.radius_pos])
  refine ⟨ρ, hρ, C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro g u hg hcompact hsupp hu heq
  let T := rigidChart G.coordinates c
  let A := ball (0 : X) G.stripRadius
  let L := G.radius / 4
  let v := G.coordinates (WithLp.toLp 2 (0, 1))
  have hT := measurePreserving_rigidChart G.coordinates c
  have hcongr : ∀ᵐ q ∂(volume : Measure X).prod volume,
      q.1 ∈ A → q.2 - G.height q.1 ∈ Ioo 0 L → g (T q) = u (T q) := by
    have hlocal := (ae_restrict_iff' hD.measurableSet).1 heq
    filter_upwards [hT.quasiMeasurePreserving.ae hlocal] with q hq ha ht
    apply hq
    have hm := (G.strip_mem_and_height_le_infDist hne ha ht).1
    have hr : G.height q.1 + (q.2 - G.height q.1) = q.2 := by ring
    rw [hr] at hm
    exact hm
  have hfin (a : X) (ha : a ∈ A) :
      (∫⁻ t in Ioo 0 L, ENNReal.ofReal (g (T (a, t + G.height a)) ^ 2 * t ^ (-2 * θ))) ≠ ∞ := by
    simpa only [add_comm (G.height a)] using (G.lintegral_graphLineWeight_lt_top hθ.le hg hcompact hsupp ha).ne
  have hJ := hline A G.height measurableSet_ball (hg.measurable.comp T.measurable)
      (hu.comp T.measurable) hcongr hfin
  have henergy :
      (∫⁻ a : X, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal ((u (T (a, x)) - u (T (a, y))) ^ 2 * |x - y| ^ (-1 - 2 * θ))) =
      directionalEnergy θ v u := by
    simpa only [directionalEnergy, Real.norm_eq_abs, sq_abs] using
      lintegral_fractionalLine_eq_directional (volume : Measure X) (volume : Measure E)
        T hT v (rigidChart_vertical G.coordinates c) hu θ
  have hmass :
      (∫⁻ a : X, ∫⁻ x : ℝ, ENNReal.ofReal (u (T (a, x)) ^ 2)) =
        ∫⁻ p : E, ENNReal.ofReal (u p ^ 2) := by
    have huw : Measurable (fun p : E => ENNReal.ofReal (u p ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hu.pow_const 2)
    exact (lintegral_prod _ (huw.comp T.measurable).aemeasurable).symm.trans
      (hT.lintegral_comp huw)
  simp only [Function.comp_apply] at hJ
  rw [henergy, hmass] at hJ
  have hB := hball hg.measurable
  have hstrip :
      (∫⁻ a in A, ∫⁻ t in Ioo 0 L,
        ENNReal.ofReal (g (T (a, G.height a + t)) ^ 2 * t ^ (-2 * θ))) =
      ∫⁻ a in A, ∫⁻ t in Ioo 0 L,
        ENNReal.ofReal (g (T (a, t + G.height a)) ^ 2 * t ^ (-2 * θ)) := by
    exact lintegral_congr fun a => lintegral_congr fun t => by rw [add_comm (G.height a) t]
  rw [hstrip] at hB
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  exact hB.trans (mul_le_mul_right hJ _)

end LocalBoundaryGraph

end Sandpile.Continuum

end

section

/-! # Fractional Hardy estimate on domains with locally Lipschitz boundary -/

open MeasureTheory Set Metric
open scoped ENNReal Topology BigOperators

namespace Sandpile.Continuum

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]

/-- A finite collection of normal directions controls the boundary integral
on a bounded domain with local Lipschitz graphs. -/
theorem exists_lintegral_boundaryWeight_le_uniform {D : Set E}
    (hD : IsOpen D) (hbound : Bornology.IsBounded D) (hne : Dᶜ.Nonempty)
    (hgraph : ∀ p ∈ frontier D, Nonempty (LocalBoundaryGraph X E D p))
    {θ : ℝ} (hθ : 0 < θ) (hcritical : 2 * θ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g u : E → ℝ}, Continuous g → HasCompactSupport g → tsupport g ⊆ D →
      Measurable u → g =ᵐ[(volume : Measure E).restrict D] u →
      ∀ M : ℝ≥0∞, (∫⁻ p : E, ENNReal.ofReal (u p ^ 2)) ≤ M →
        (∀ v : E, ‖v‖ ≤ 1 → directionalEnergy θ v u ≤ M) →
        (∫⁻ p in D, ENNReal.ofReal (g p ^ 2 * infDist p Dᶜ ^ (-2 * θ))) ≤
          ENNReal.ofReal C * M := by
  classical
  let G (p : frontier D) := Classical.choice (hgraph p p.property)
  have hward (p : frontier D) :=
    (G p).exists_lintegral_boundaryBall_le_directional hD hne hθ hcritical
  choose r hr C hC hlocal using hward
  let V (p : frontier D) := ball (p : E) (r p)
  have hcover : frontier D ⊆ ⋃ p, V p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr ⟨p, hp⟩)⟩
  obtain ⟨I, _, ε, hε, hsep⟩ := exists_finite_boundary_cover_with_separation hD hbound hne V
    (fun _ => isOpen_ball) hcover
  let U := ⋃ p ∈ I, V p
  have hU : MeasurableSet U := (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet
  let C₀ := ε ^ (-2 * θ)
  let Csum : ℝ := ∑ p : ↥I, 2 * C p
  have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos hε _
  have hsC : 0 ≤ Csum := Finset.sum_nonneg fun p _ => by positivity [hC p]
  refine ⟨C₀ + Csum, add_pos_of_pos_of_nonneg hC₀ hsC, ?_⟩
  intro g u hg hgC hgD hu heq M hnorm hvbound
  let F : E → ℝ≥0∞ := fun p => ENNReal.ofReal (g p ^ 2 * infDist p Dᶜ ^ (-2 * θ))
  have hinside : (∫⁻ p in D \ U, F p) ≤ ENNReal.ofReal C₀ * M := by
    have hrestrict := ae_restrict_of_ae_restrict_of_subset (s := D \ U) sdiff_subset heq
    have hfd : (∫⁻ p in D \ U, F p) ≤ ∫⁻ p in D \ U, ENNReal.ofReal C₀ *
        ENNReal.ofReal (g p ^ 2) := by
      apply setLIntegral_mono' (hD.measurableSet.diff hU)
      intro p hp
      have hδ : infDist p Dᶜ ^ (-2 * θ) ≤ C₀ :=
        Real.rpow_le_rpow_of_nonpos hε (hsep p hp.1 hp.2) (by linarith)
      unfold F
      rw [← ENNReal.ofReal_mul hC₀.le, mul_comm C₀]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hδ (sq_nonneg _))
    refine hfd.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply mul_le_mul_right
    calc
      _ = ∫⁻ p in D \ U, ENNReal.ofReal (u p ^ 2) := by
        apply lintegral_congr_ae
        filter_upwards [hrestrict] with p hp
        rw [hp]
      _ ≤ ∫⁻ p : E, ENNReal.ofReal (u p ^ 2) := setLIntegral_le_lintegral _ _
      _ ≤ _ := hnorm
  have hchart (p : ↥I) : (∫⁻ x in D ∩ V p, F x) ≤ ENNReal.ofReal (2 * C p) * M := by
    let v := (G p).coordinates (WithLp.toLp 2 (0, 1))
    have hvnorm : ‖v‖ = 1 := norm_rigidChart_direction (G p).coordinates
    refine (hlocal p hg hgC hgD hu heq).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (ENNReal.ofReal 2),
      mul_assoc, ENNReal.ofReal_ofNat]
    apply mul_le_mul_right
    rw [two_mul]
    exact add_le_add (hvbound v hvnorm.le) hnorm
  have hUeq : D ∩ U = ⋃ p : ↥I, D ∩ V p := by
    have hUE : U = ⋃ p : ↥I, V p :=
      (iUnion_subtype (fun p => p ∈ I) (fun p => V p)).symm
    rw [hUE, inter_iUnion]
  have hboundary : (∫⁻ p in D ∩ U, F p) ≤ ENNReal.ofReal Csum * M := by
    rw [hUeq]
    refine (lintegral_iUnion_le (fun p : ↥I => D ∩ V p) F).trans ?_
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity [hC p]),
      Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => hchart p
  rw [← lintegral_inter_add_sdiff F D hU, ENNReal.ofReal_add hC₀.le hsC, add_mul]
  simpa only [add_comm] using add_le_add hboundary hinside

end Sandpile.Continuum

end

section

/-! # Fractional Hardy estimates for complex Fourier representatives -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal Topology

namespace Sandpile.Continuum

/-- Scalar projections contract the directional difference integral. -/
private theorem directionalEnergy_comp_le {d : ℕ} (θ : ℝ) (v : Space d)
    (u : Space d → ℂ) (A : ℂ →L[ℝ] ℝ) (hA : ∀ z, ‖A z‖ ≤ ‖z‖) :
    directionalEnergy θ v (A ∘ u) ≤ directionalEnergy θ v u := by
  apply lintegral_mono
  intro z
  apply lintegral_mono
  intro x
  dsimp only
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  simp only [Function.comp_apply, ← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA _) _

/-- The zero-extension boundary correction is bounded by the actual extension
mass and a common bound on its unit-directional fractional energies. -/
theorem exists_fractionalBoundaryEnergy_le_uniform {d : ℕ} {D : Set (Space d)}
    (hD : IsOpen D) (hbound : Bornology.IsBounded D) (hne : Dᶜ.Nonempty)
    (hgraph : ∀ p ∈ frontier D, Nonempty (LocalBoundaryGraph (Space (d - 1)) (Space d) D p))
    {θ : ℝ} (hθ : 0 < θ) (hcritical : 2 * θ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g u : Space d → ℂ}, Continuous g → HasCompactSupport g → tsupport g ⊆ D →
      Measurable u → g =ᵐ[(volume : Measure (Space d)).restrict D] u →
      ∀ M : ℝ≥0∞, (∫⁻ p : Space d, ENNReal.ofReal (‖u p‖ ^ 2)) ≤ M →
        (∀ v : Space d, ‖v‖ ≤ 1 → directionalEnergy θ v u ≤ M) →
        fractionalBoundaryEnergy θ D g ≤ ENNReal.ofReal C * M := by
  obtain ⟨C, hC, hreal⟩ := exists_lintegral_boundaryWeight_le_uniform hD hbound hne hgraph hθ hcritical
  refine ⟨C + C, add_pos hC hC, ?_⟩
  intro g u hg hgC hgD hu heq M hnorm hdir
  have hproject (A : ℂ →L[ℝ] ℝ) (hA : ∀ z, ‖A z‖ ≤ ‖z‖) :
      (∫⁻ p in D, ENNReal.ofReal ((A (g p)) ^ 2 * Metric.infDist p Dᶜ ^ (-2 * θ))) ≤
        ENNReal.ofReal C * M := by
    have hts : tsupport (A ∘ g) ⊆ D := (tsupport_comp_subset (map_zero A) g).trans hgD
    have heqA : (A ∘ g) =ᵐ[(volume : Measure (Space d)).restrict D] (A ∘ u) :=
      heq.fun_comp A
    refine hreal (A.continuous.comp hg) (hgC.comp_left (map_zero A)) hts
      (A.continuous.measurable.comp hu) heqA M ?_ ?_
    · refine le_trans ?_ hnorm
      apply lintegral_mono
      intro p
      apply ENNReal.ofReal_le_ofReal
      simpa only [Function.comp_apply, Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg (A (u p))) (hA (u p)) 2
    · intro v hv
      exact (directionalEnergy_comp_le θ v u A hA).trans (hdir v hv)
  have hre := hproject Complex.reCLM (by simpa only [Real.norm_eq_abs, Complex.reCLM_apply] using Complex.abs_re_le_norm)
  have him := hproject Complex.imCLM (by simpa only [Real.norm_eq_abs, Complex.imCLM_apply] using Complex.abs_im_le_norm)
  let FR : Space d → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((g p).re ^ 2 * Metric.infDist p Dᶜ ^ (-2 * θ))
  let FI : Space d → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((g p).im ^ 2 * Metric.infDist p Dᶜ ^ (-2 * θ))
  have hFR : Measurable FR := by
    have hd := (Metric.continuous_infDist_pt Dᶜ).measurable
    exact ENNReal.measurable_ofReal.comp
      (((Complex.continuous_re.comp hg).measurable.pow_const 2).mul (hd.pow_const _))
  have hadd : fractionalBoundaryEnergy θ D g = ∫⁻ p in D, (FR p + FI p) := by
    apply lintegral_congr
    intro p
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, add_mul]
    have hw : 0 ≤ Metric.infDist p Dᶜ ^ (-2 * θ) :=
      Real.rpow_nonneg Metric.infDist_nonneg _
    exact ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hw) (mul_nonneg (sq_nonneg _) hw)
  rw [hadd, lintegral_add_left hFR, ENNReal.ofReal_add hC.le hC.le, add_mul]
  exact add_le_add hre him

end Sandpile.Continuum

end
