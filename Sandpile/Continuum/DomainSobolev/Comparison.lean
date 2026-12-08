module

public import LatticeProb.Analysis.Sobolev.SobolevYoungConvolution
public import Sandpile.Continuum.DomainSobolev.Derivatives
public import Sandpile.Continuum.DomainSobolev.FractionalFourier
public import Sandpile.Continuum.DomainSobolev.HardyDomain
public import Sandpile.Continuum.DomainSobolev.Domain
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Sandpile.Continuum.DomainSobolev.Fourier
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-! # Global test norms and the domain quotient norm -/

section

/-! Coordinate derivative symbols and the Euclidean Sobolev weight. -/

open scoped BigOperators InnerProductSpace

namespace LatticeProb.Sobolev

/-- The squared coordinate symbols reconstruct the radial derivative weight. -/
theorem sum_coordinate_symbols_sq (m d : ℕ) (ξ : Space d) :
    (∑ α : Fin m → Fin d,
      ‖∏ j, (((2 * Real.pi * ⟪EuclideanSpace.basisFun (Fin d) ℝ (α j), ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      (2 * Real.pi * ‖ξ‖) ^ (2 * m) := by
  classical
  have hcoord : ∑ i : Fin d,
      ‖(((2 * Real.pi * ⟪EuclideanSpace.basisFun (Fin d) ℝ i, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.pi * ‖ξ‖) ^ 2 := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      mul_pow]
    rw [← OrthonormalBasis.sum_sq_norm_inner_right (EuclideanSpace.basisFun (Fin d) ℝ) ξ]
    simp only [Real.norm_eq_abs]
    simp only [abs_of_pos Real.pi_pos, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
      ← Finset.mul_sum]
  let f : Fin d → ℝ := fun i =>
    ‖(((2 * Real.pi * ⟪EuclideanSpace.basisFun (Fin d) ℝ i, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2
  have hpow : (∑ i, f i) ^ m = ∑ α : Fin m → Fin d, ∏ j, f (α j) :=
    Fintype.sum_pow f m
  calc
    _ = ∑ α : Fin m → Fin d, ∏ j, f (α j) := by
          simp only [f, norm_prod, ← Finset.prod_pow]
    _ = (∑ i, f i) ^ m := hpow.symm
    _ = (2 * Real.pi * ‖ξ‖) ^ (2 * m) := by
          rw [show (∑ i, f i) = (2 * Real.pi * ‖ξ‖) ^ 2 from hcoord, ← pow_mul]

/-- A nonnegative power of a quadratic weight is controlled by its leading term. -/
private theorem one_add_sq_rpow_le (x s : ℝ) (hs : 0 ≤ s) :
    (1 + x ^ 2) ^ s ≤ 2 ^ s * (1 + (x ^ 2) ^ s) := by
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  have hb : 1 + x ^ 2 ≤ 2 * max 1 (x ^ 2) := by
    have h₁ := le_max_left (1 : ℝ) (x ^ 2)
    have h₂ := le_max_right (1 : ℝ) (x ^ 2)
    linarith
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + x ^ 2) hb hs
  rw [Real.mul_rpow (by norm_num) (le_trans (by norm_num) (le_max_left _ _)),
    Real.rpow_max (by norm_num) hx hs, Real.one_rpow] at h
  have hmax : max 1 ((x ^ 2) ^ s) ≤ 1 + (x ^ 2) ^ s :=
    max_le (le_add_of_nonneg_right (Real.rpow_nonneg hx s)) (le_add_of_nonneg_left zero_le_one)
  exact h.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) s))

/-- The Sobolev weight is controlled by the coordinate symbols of order `m`. -/
theorem sobolevWeight_le_coordinate_symbols (m : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (d : ℕ) (ξ : Space d) :
    sobolevWeight ((m : ℝ) + θ) ξ ≤
      (2 : ℝ) ^ ((m : ℝ) + θ) * (1 + (2 * Real.pi) ^ (2 * θ)) *
      (1 + ∑ α : Fin m → Fin d,
        ‖∏ j, (((2 * Real.pi * ⟪EuclideanSpace.basisFun (Fin d) ℝ (α j), ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 * ‖ξ‖ ^ (2 * θ)) := by
  have hs : 0 ≤ (m : ℝ) + θ := by positivity
  have hx : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
  have hc : 0 ≤ (2 * Real.pi) ^ (2 * θ) := Real.rpow_nonneg (by positivity) _
  have ha : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * m) * ‖ξ‖ ^ (2 * θ) := by positivity
  have hp : ((2 * Real.pi * ‖ξ‖) ^ 2) ^ ((m : ℝ) + θ) =
      (2 * Real.pi) ^ (2 * θ) *
        ((2 * Real.pi * ‖ξ‖) ^ (2 * m) * ‖ξ‖ ^ (2 * θ)) := by
    rw [Real.rpow_add_of_nonneg (sq_nonneg _) (by positivity) hθ.le,
      Real.rpow_natCast, ← pow_mul, ← Real.rpow_natCast_mul hx 2 θ,
      Real.mul_rpow (by positivity) (norm_nonneg ξ)]
    ring
  rw [← Finset.sum_mul, sum_coordinate_symbols_sq]
  calc
    sobolevWeight ((m : ℝ) + θ) ξ ≤
        2 ^ ((m : ℝ) + θ) * (1 + ((2 * Real.pi * ‖ξ‖) ^ 2) ^ ((m : ℝ) + θ)) :=
      one_add_sq_rpow_le _ _ hs
    _ = 2 ^ ((m : ℝ) + θ) * (1 + (2 * Real.pi) ^ (2 * θ) *
        ((2 * Real.pi * ‖ξ‖) ^ (2 * m) * ‖ξ‖ ^ (2 * θ))) := by rw [hp]
    _ ≤ 2 ^ ((m : ℝ) + θ) * (1 + (2 * Real.pi) ^ (2 * θ)) *
        (1 + (2 * Real.pi * ‖ξ‖) ^ (2 * m) * ‖ξ‖ ^ (2 * θ)) := by
      have h : 1 + (2 * Real.pi) ^ (2 * θ) *
          ((2 * Real.pi * ‖ξ‖) ^ (2 * m) * ‖ξ‖ ^ (2 * θ)) ≤
          (1 + (2 * Real.pi) ^ (2 * θ)) *
          (1 + (2 * Real.pi * ‖ξ‖) ^ (2 * m) * ‖ξ‖ ^ (2 * θ)) := by
        rw [mul_add, mul_one, add_mul, one_mul]
        exact add_le_add (le_add_of_nonneg_right hc) (le_add_of_nonneg_left ha)
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) + θ))


end LatticeProb.Sobolev

end

section

/-! # Integrated coordinate bound for Schwartz functions -/

open MeasureTheory LatticeProb.Sobolev
open scoped FourierTransform SchwartzMap BigOperators ENNReal

namespace Sandpile.Continuum

/-- The ordered derivative indexed by an orthonormal coordinate tuple. -/
noncomputable def schwartzCoordinateDerivative {d m : ℕ}
    (f : 𝓢(Space d, ℂ)) (α : Fin m → Fin d) : 𝓢(Space d, ℂ) :=
  LineDeriv.iteratedLineDerivOp (fun j => EuclideanSpace.basisFun (Fin d) ℝ (α j)) f

/-- The fractional Fourier moment of a Schwartz function's L² class. -/
noncomputable def schwartzFourierMoment {d : ℕ} (θ : ℝ) (f : 𝓢(Space d, ℂ)) : ℝ≥0∞ :=
  ∫⁻ ξ : Space d, ENNReal.ofReal
    (‖(𝓕 (f.toLp 2) : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2 * ‖ξ‖ ^ (2 * θ))

/-- The weighted Fourier integral is bounded by the coordinate derivative moments. -/
theorem lintegral_sobolevWeight_le_coordinate_derivatives {d : ℕ}
    (f : 𝓢(Space d, ℂ)) (m : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    (∫⁻ ξ : Space d, ENNReal.ofReal
      (sobolevWeight ((m : ℝ) + θ) ξ *
        ‖(𝓕 (f.toLp 2) : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) + θ) * (1 + (2 * Real.pi) ^ (2 * θ))) *
      (‖f.toLp 2‖ₑ ^ 2 + ∑ α : Fin m → Fin d,
        schwartzFourierMoment θ (schwartzCoordinateDerivative f α)) := by
  classical
  let u : Lp ℂ 2 (volume : Measure (Space d)) := 𝓕 (f.toLp 2)
  let v (α : Fin m → Fin d) : Lp ℂ 2 (volume : Measure (Space d)) :=
    𝓕 ((schwartzCoordinateDerivative f α).toLp 2)
  let C : ℝ := (2 : ℝ) ^ ((m : ℝ) + θ) * (1 + (2 * Real.pi) ^ (2 * θ))
  let g (α : Fin m → Fin d) (ξ : Space d) : ℝ := ‖v α ξ‖ ^ 2 * ‖ξ‖ ^ (2 * θ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg (α : Fin m → Fin d) : AEMeasurable (fun ξ => ENNReal.ofReal (g α ξ)) volume := by
    have hw : Continuous (fun ξ : Space d => ‖ξ‖ ^ (2 * θ)) :=
      continuous_norm.rpow_const (fun _ => Or.inr (by positivity))
    exact (((Lp.aestronglyMeasurable (v α)).norm.pow 2).aemeasurable.mul
      hw.measurable.aemeasurable).ennreal_ofReal
  have hu : AEMeasurable (fun ξ : Space d => ENNReal.ofReal (‖u ξ‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable u).norm.pow 2).aemeasurable.ennreal_ofReal
  have ha : ∀ᵐ ξ ∂(volume : Measure (Space d)), ∀ α : Fin m → Fin d,
      v α ξ = (∏ j, (((2 * Real.pi * inner ℝ
        (EuclideanSpace.basisFun (Fin d) ℝ (α j)) ξ : ℝ) : ℂ) * Complex.I)) * u ξ := by
    apply ae_all_iff.2
    intro α
    exact fourier_iteratedLineDerivOp_toLp_ae _ f
  have hp : ∀ᵐ ξ ∂(volume : Measure (Space d)),
      ENNReal.ofReal (sobolevWeight ((m : ℝ) + θ) ξ * ‖u ξ‖ ^ 2) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (‖u ξ‖ ^ 2) +
          ∑ α : Fin m → Fin d, ENNReal.ofReal (g α ξ)) := by
    filter_upwards [ha] with ξ hξ
    have hsym : (∑ α : Fin m → Fin d, g α ξ) =
        (∑ α : Fin m → Fin d,
          ‖∏ j, (((2 * Real.pi * inner ℝ
            (EuclideanSpace.basisFun (Fin d) ℝ (α j)) ξ : ℝ) : ℂ) * Complex.I)‖ ^ 2 *
              ‖ξ‖ ^ (2 * θ)) * ‖u ξ‖ ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α _
      dsimp [g]
      rw [hξ α, norm_mul, mul_pow]
      ring
    have hreal := mul_le_mul_of_nonneg_right
      (sobolevWeight_le_coordinate_symbols m θ hθ d ξ) (sq_nonneg ‖u ξ‖)
    have hreal' : sobolevWeight ((m : ℝ) + θ) ξ * ‖u ξ‖ ^ 2 ≤
        C * (‖u ξ‖ ^ 2 + ∑ α : Fin m → Fin d, g α ξ) := by
      rw [hsym]
      simpa only [C, mul_assoc, add_mul, one_mul] using hreal
    calc
      _ ≤ ENNReal.ofReal (C * (‖u ξ‖ ^ 2 + ∑ α : Fin m → Fin d, g α ξ)) :=
        ENNReal.ofReal_le_ofReal hreal'
      _ = _ := by
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => by dsimp [g]; positivity)),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by dsimp [g]; positivity)]
  calc
    _ ≤ ∫⁻ ξ : Space d, ENNReal.ofReal C * (ENNReal.ofReal (‖u ξ‖ ^ 2) +
        ∑ α : Fin m → Fin d, ENNReal.ofReal (g α ξ)) := lintegral_mono_ae hp
    _ = ENNReal.ofReal C * ((∫⁻ ξ : Space d, ENNReal.ofReal (‖u ξ‖ ^ 2)) +
        ∑ α : Fin m → Fin d, ∫⁻ ξ : Space d, ENNReal.ofReal (g α ξ)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hu,
        lintegral_finsetSum' _ (fun α _ => hg α)]
    _ = _ := by
      rw [lintegral_sq_norm_L2]
      have hn : ‖u‖ = ‖f.toLp 2‖ := (Lp.fourierTransformₗᵢ (Space d) ℂ).norm_map _
      rw [← ofReal_norm, ← ofReal_norm, hn]
      rfl


end Sandpile.Continuum

end

section

/-! # Global Fourier norm of a test bounded by any domain extension -/

open MeasureTheory LatticeProb.Sobolev LineDeriv
open scoped ENNReal FourierTransform SchwartzMap Topology BigOperators

namespace Sandpile.Continuum

private theorem weight_from_uniform_moments {ι : Type*} [Fintype ι]
    (W Q R M : ℝ≥0∞) (P : ι → ℝ≥0∞) (hM : M ≤ Q) (hP : ∀ i, P i ≤ R * Q) :
    W * (M + ∑ i, P i) ≤ (W * (1 + ∑ _i : ι, R)) * Q := by
  rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
  exact mul_le_mul_right (add_le_add hM (Finset.sum_le_sum fun i _ => hP i)) W

/-- The global order-(m+θ) Fourier norm of a supported test is bounded by
the order-s norm of every global extension of its values on D. -/
theorem exists_weightedSchwartz_le_extension {d : ℕ} (hd : 1 ≤ d)
    {D : Set (Space d)} (hD : IsOpen D) (hbound : Bornology.IsBounded D) (hne : Dᶜ.Nonempty)
    (hgraph : ∀ p ∈ frontier D, Nonempty (LocalBoundaryGraph (Space (d - 1)) (Space d) D p))
    (m : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hcritical : 2 * θ ≠ 1) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {s : ℝ} (hs : (m : ℝ) + θ ≤ s) (hs0 : 0 ≤ s)
      (f : 𝓢(Space d, ℂ)), HasCompactSupport f → tsupport f ⊆ D →
      ∀ (u : Lp ℂ 2 (volume : Measure (Space d))),
        (f : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict D] (physicalL2 d hs0 u) →
        (∫⁻ ξ : Space d, ENNReal.ofReal
          (sobolevWeight ((m : ℝ) + θ) ξ *
            ‖(𝓕 (f.toLp 2) : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2)) ≤ K * ‖u‖ₑ ^ 2 := by
  classical
  obtain ⟨Ciso, hCiso, hiso⟩ := exists_fractionalEnergy_derivativePhysicalL2_le hd hθ hθ'
  obtain ⟨Cdir, hCdir, hdir⟩ := exists_directionalEnergy_derivativePhysicalL2_le (d := d) hθ hθ'
  obtain ⟨Cb, hCb, hboundary⟩ := exists_fractionalBoundaryEnergy_le_uniform hD hbound hne hgraph hθ hcritical
  obtain ⟨Ce, hCe, hexterior⟩ := exists_fractionalEnergy_le_of_ae_eqOn_open (d := d) hθ
  obtain ⟨Cp, hCp, hPlancherel⟩ := exists_fractionalSeminorm_L2_fourier_eq hd hθ hθ'
  let A : ℝ≥0∞ := 1 + ENNReal.ofReal Cdir
  let B : ℝ≥0∞ := ENNReal.ofReal Ciso + (2 * Ce) * (ENNReal.ofReal Cb * A)
  let R : ℝ≥0∞ := (ENNReal.ofReal Cp)⁻¹ * B
  let W : ℝ := (2 : ℝ) ^ ((m : ℝ) + θ) * (1 + (2 * Real.pi) ^ (2 * θ))
  let K : ℝ≥0∞ := ENNReal.ofReal W * (1 + ∑ _α : Fin m → Fin d, R)
  have hCp₀ : ENNReal.ofReal Cp ≠ 0 := (ENNReal.ofReal_pos.mpr hCp).ne'
  have hR : R ≠ ∞ := by
    unfold R
    apply ENNReal.mul_ne_top (by simpa using hCp₀)
    unfold B A
    have he := hCe.ne
    finiteness
  have hK : K ≠ ∞ := by
    unfold K
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.mpr (fun _ _ => hR)⟩
  refine ⟨K, hK, ?_⟩
  intro s hs hs0 f fcompact fsupport u heq
  let Q := ‖u‖ₑ ^ 2
  let w := physicalL2 d hs0 u
  let M : ℝ≥0∞ := ‖f.toLp 2 (volume : Measure (Space d))‖ₑ ^ 2
  have hmass : M ≤ Q := by
    refine (enorm_sq_toLp_le_of_ae_eqOn hD f fsupport w heq).trans ?_
    apply pow_le_pow_left'
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_physicalL2_le hs0 u)
  let dirs (α : Fin m → Fin d) : Fin m → Space d :=
    fun j => EuclideanSpace.basisFun (Fin d) ℝ (α j)
  let fder (α : Fin m → Fin d) := schwartzCoordinateDerivative f α
  let moments (α : Fin m → Fin d) := schwartzFourierMoment θ (fder α)
  have hmoment (α : Fin m → Fin d) : moments α ≤ R * Q := by
    let e := dirs α
    let g := fder α
    have he (j : Fin m) : ‖e j‖ ≤ 1 :=
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one (α j) |>.le
    have hms : (m : ℝ) ≤ s := by linarith
    let v := derivativePhysicalL2 e he hms u
    have hgfs : tsupport g ⊆ tsupport f := SchwartzMap.tsupport_iteratedLineDerivOp_subset e f
    have hgs : tsupport g ⊆ D := hgfs.trans fsupport
    have hgc : HasCompactSupport g := fcompact.of_isClosed_subset (isClosed_tsupport g) hgfs
    have hgv : (g : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict D] v :=
      (derivativePhysicalL2_ae_eqOn_Schwartz hD e he hms hs0 u f heq.symm).symm
    have hvmeas : Measurable (v : Space d → ℂ) := (Lp.stronglyMeasurable v).measurable
    have hvIso : fractionalEnergy θ v ≤ ENNReal.ofReal Ciso * Q := hiso e he hs u
    have hvDir (v' : Space d) (hv' : ‖v'‖ ≤ 1) :
        directionalEnergy θ v' v ≤ A * Q := by
      refine (hdir e he hs u v' hv').trans (mul_le_mul_left ?_ _)
      exact le_add_left le_rfl
    have hvMass : (∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2)) ≤ A * Q := by
      rw [lintegral_sq_norm_L2]
      calc
        _ ≤ Q := by
          apply pow_le_pow_left'
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal
            (norm_derivativePhysicalL2_le e he hms u)
        _ ≤ A * Q := by
          have hA : (1 : ℝ≥0∞) ≤ A := le_add_right le_rfl
          simpa only [one_mul] using mul_le_mul_left hA Q
    have hb : fractionalBoundaryEnergy θ D g ≤ ENNReal.ofReal Cb * (A * Q) :=
      hboundary g.continuous hgc hgs hvmeas hgv _ hvMass hvDir
    have hz : ∀ x ∉ D, g x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun hg => hx (hgs hg))
    have hG : fractionalEnergy θ g ≤ B * Q := by
      refine (hexterior hD hne g.continuous.measurable hz hgv).trans ?_
      calc
        _ ≤ ENNReal.ofReal Ciso * Q + (2 * Ce) * (ENNReal.ofReal Cb * (A * Q)) :=
          add_le_add hvIso (mul_le_mul_right hb _)
        _ = B * Q := by simp only [B, right_distrib, mul_assoc]
    let v₀ : Lp ℂ 2 (volume : Measure (Space d)) := g.toLp 2
    let F := ∫⁻ ξ : Space d, ENNReal.ofReal
      (‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (Space d))) ξ‖ ^ 2 * ‖ξ‖ ^ (2 * θ))
    have hJ : ENNReal.ofReal Cp * F ≤ B * Q := by
      calc
        _ = fractionalEnergy θ v₀ := (hPlancherel v₀).symm
        _ = fractionalEnergy θ g :=
          fractionalEnergy_congr_ae (g.coeFn_toLp 2 (volume : Measure (Space d)))
        _ ≤ _ := hG
    have hbound' := mul_le_mul_right hJ ((ENNReal.ofReal Cp)⁻¹)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hCp₀ ENNReal.ofReal_ne_top, one_mul,
      ← mul_assoc] at hbound'
    exact hbound'
  have hfinal := weight_from_uniform_moments (ι := Fin m → Fin d) (ENNReal.ofReal W) Q R M
    moments hmass hmoment
  have hbase := lintegral_sobolevWeight_le_coordinate_derivatives f m θ hθ
  exact hbase.trans hfinal

end Sandpile.Continuum

end

section

/-! # Passing an extension bound to the exact quotient norm -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- The quotient norm realizes the best extension bound, including when
only a sequence of extensions with asymptotically minimal norm is used. -/
theorem exists_globalTestNorm_le_domain_of_extensions {d : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (D : Set (Space d)) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (h : ∀ (φ : testFnSubmodule D) (v : realFourierSpace d hs),
      (∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
        (physicalL2 d hs v.1 x).re = φ.1 x) →
      sobolevNormSq d t φ.1 ≤ K * ‖v.1‖ₑ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : testFnSubmodule D,
      (sobolevNormSq d t φ.1) ^ ((2 : ℝ)⁻¹) ≤
        ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖) := by
  let C := Real.sqrt (K.toReal + 1)
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hCsq : C ^ 2 = K.toReal + 1 := Real.sq_sqrt (by positivity)
  refine ⟨C, hC, ?_⟩
  intro φ
  let v₀ := realWeightedFourierTestMap hs D φ
  let φnorm := ‖weightedFourierTestMap D t φ‖
  have h₁ (v : realFourierSpace d hs)
      (hv : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
        (physicalL2 d hs v.1 x).re = φ.1 x) : φnorm ≤ C * ‖v‖ := by
    have hsq := ENNReal.toReal_mono
      (show K * ‖v.1‖ₑ ^ 2 ≠ ∞ from ENNReal.mul_ne_top hK (by finiteness)) (h φ v hv)
    rw [← weightedFourierTestMap_norm_sq D t φ, ENNReal.toReal_mul,
      ENNReal.toReal_pow, toReal_enorm] at hsq
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
    change φnorm ^ 2 ≤ (C * ‖v.1‖) ^ 2
    rw [mul_pow, hCsq]
    exact hsq.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have h₂ : φnorm ≤ C * ‖domainTestMapZero hs D φ‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨v, hvae, hnorm⟩ := exists_domainQuotientMap_norm_lt hs D v₀ (div_pos hε hC)
    have hv : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
        (physicalL2 d hs v.1 x).re = φ.1 x := by
      filter_upwards [hvae, ae_restrict_of_ae (realPhysical_test_ae hs D φ)] with x hx hx'
      exact hx.symm.trans hx'
    have hnorm' : ‖v‖ < ‖domainTestMapZero hs D φ‖ + ε / C := hnorm
    calc
      _ ≤ C * ‖v‖ := h₁ v hv
      _ ≤ C * (‖domainTestMapZero hs D φ‖ + ε / C) :=
        mul_le_mul_of_nonneg_left hnorm'.le hC.le
      _ = _ := by rw [mul_add, mul_div_cancel₀ _ hC.ne']
  apply (ENNReal.rpow_inv_le_iff (show (0 : ℝ) < 2 by norm_num)).2
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg hC.le (norm_nonneg _)),
    ← ENNReal.ofReal_toReal (isTestFn_sobolevNormSq_lt_top φ.property t).ne,
    ← weightedFourierTestMap_norm_sq D t φ]
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg hC.le (norm_nonneg _))).mpr h₂)

end Sandpile.Continuum

end

section

/-! # Noncritical fractional orders inside any positive interval -/

open Set

namespace Sandpile.Continuum

/-- A strict Sobolev exponent gap contains a noninteger, non-half-integer
order. Thus the exceptional orders of the Hardy estimate require no extra
restriction on the target Sobolev order. -/
theorem exists_noncritical_order_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (m : ℕ) (θ : ℝ), 0 < θ ∧ θ < 1 ∧ 2 * θ ≠ 1 ∧ a < (m : ℝ) + θ ∧ (m : ℝ) + θ < b := by
  let S := range (fun n : ℕ => (n : ℝ) / 2)
  have hS : S.Countable := countable_range _
  have hnot : ¬ Ioo a b ⊆ S := by
    intro h
    have hbad : b ≤ a := by simpa using hS.mono h
    exact hab.not_ge hbad
  obtain ⟨t, ht, hnotS⟩ := Set.not_subset.mp hnot
  let m := ⌊t⌋₊
  let θ := t - (m : ℝ)
  have hnonneg : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (ha.trans ht.1.le))
  have hnot0 : θ ≠ 0 := by
    intro hz
    apply hnotS
    refine ⟨2 * m, ?_⟩
    push_cast
    dsimp [θ] at hz
    linarith
  have hnotHalf : 2 * θ ≠ 1 := by
    intro hz
    apply hnotS
    refine ⟨2 * m + 1, ?_⟩
    push_cast
    dsimp [θ] at hz
    linarith
  have htθ : (m : ℝ) + θ = t := by dsimp [θ]; ring
  exact ⟨m, θ, lt_of_le_of_ne hnonneg hnot0.symm,
    sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using Nat.lt_floor_add_one t), hnotHalf,
      by rw [htθ]; exact ht.1, by rw [htθ]; exact ht.2⟩

end Sandpile.Continuum

end

section

/-! # Complex Schwartz representatives of real test functions -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform SchwartzMap

namespace Sandpile.Continuum

/-- A real test function viewed as a complex-valued Schwartz function. -/
noncomputable def testFnComplexSchwartz {d : ℕ} {D : Set (Space d)}
    (φ : testFnSubmodule D) : 𝓢(Space d, ℂ) :=
  (φ.property.2.1.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.property.1)

@[simp] theorem testFnComplexSchwartz_coe {d : ℕ} {D : Set (Space d)}
    (φ : testFnSubmodule D) :
    ⇑(testFnComplexSchwartz φ) = fun x => (φ.1 x : ℂ) := rfl

/-- Complexification preserves compact support. -/
theorem testFnComplexSchwartz_hasCompactSupport {d : ℕ} {D : Set (Space d)}
    (φ : testFnSubmodule D) : HasCompactSupport (testFnComplexSchwartz φ) := by
  rw [testFnComplexSchwartz_coe]
  exact φ.property.2.1.comp_left (g := Complex.ofRealCLM) rfl

/-- The complexified test is supported in the original set. -/
theorem testFnComplexSchwartz_tsupport_subset {d : ℕ} {D : Set (Space d)}
    (φ : testFnSubmodule D) : tsupport (testFnComplexSchwartz φ) ⊆ D := by
  rw [testFnComplexSchwartz_coe]
  exact (tsupport_comp_subset (g := Complex.ofRealCLM) rfl φ.1).trans φ.property.2.2

/-- The Fourier transform of the complex Schwartz representative has the exact Sobolev integral. -/
theorem testFnComplexSchwartz_fourier_lintegral {d : ℕ} {D : Set (Space d)}
    (φ : testFnSubmodule D) (t : ℝ) :
    (∫⁻ ξ : Space d, ENNReal.ofReal (sobolevWeight t ξ *
      ‖(𝓕 ((testFnComplexSchwartz φ).toLp 2) : Lp ℂ 2 volume) ξ‖ ^ 2)) =
        sobolevNormSq d t φ.1 := by
  rw [sobolevNormSq_eq_lintegral_weight t, SchwartzMap.toLp_fourier_eq]
  apply lintegral_congr_ae
  filter_upwards [(𝓕 (testFnComplexSchwartz φ)).coeFn_toLp 2
    (volume : Measure (Space d))] with ξ hξ
  rw [hξ, SchwartzMap.fourier_coe, testFnComplexSchwartz_coe]

end Sandpile.Continuum

end

section

/-! # The global test norm and the exact Sobolev quotient norm -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal FourierTransform SchwartzMap

namespace Sandpile.Continuum

/-- At a noncritical lower order, the zero extension of a compact smooth
test is bounded by the quotient norm of its restriction at the target order. -/
theorem exists_globalTestNorm_le_domain {d : ℕ} (hd : 1 ≤ d)
    {D : Set (Space d)} (hD : IsOpen D) (hbound : Bornology.IsBounded D) (hne : Dᶜ.Nonempty)
    (hgraph : ∀ p ∈ frontier D, Nonempty (LocalBoundaryGraph (Space (d - 1)) (Space d) D p))
    {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hcritical : 2 * θ ≠ 1)
    (hms : (m : ℝ) + θ ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : testFnSubmodule D,
      (sobolevNormSq d ((m : ℝ) + θ) φ.1) ^ ((2 : ℝ)⁻¹) ≤
        ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖) := by
  obtain ⟨K, hK, hTest⟩ := exists_weightedSchwartz_le_extension hd hD hbound hne hgraph
    m hθ hθ' hcritical
  refine exists_globalTestNorm_le_domain_of_extensions hs D K hK ?_
  intro φ u hReal
  have huIm := (mem_realFourierSpace_iff hs u.1).1 u.property
  let f := testFnComplexSchwartz φ
  have hcomp : (f : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict D]
      (physicalL2 d hs u.1) := by
    filter_upwards [hReal, ae_restrict_of_ae huIm] with x hRe hIm
    change (φ.1 x : ℂ) = physicalL2 d hs u.1 x
    exact Complex.ext (by simpa only [Complex.ofReal_re] using hRe.symm)
      (by simpa only [Complex.ofReal_im] using hIm.symm)
  have h := hTest hms hs f (testFnComplexSchwartz_hasCompactSupport φ)
    (testFnComplexSchwartz_tsupport_subset φ) u.1 hcomp
  simpa only [f, testFnComplexSchwartz_fourier_lintegral] using h

/-- Every strict Sobolev exponent gap supplies an intermediate order for
the exact quotient-to-global comparison, even for a critical target order. -/
theorem exists_globalTestNorm_le_domain_at_intermediate_order {d : ℕ} (hd : 1 ≤ d)
    {D : Set (Space d)} (hD : IsOpen D) (hbound : Bornology.IsBounded D) (hne : Dᶜ.Nonempty)
    (hgraph : ∀ p ∈ frontier D, Nonempty (LocalBoundaryGraph (Space (d - 1)) (Space d) D p))
    {a s : ℝ} (ha : 0 ≤ a) (has : a < s) :
    ∃ t : ℝ, a < t ∧ t < s ∧ ∃ C : ℝ, 0 < C ∧ ∀ φ : testFnSubmodule D,
      (sobolevNormSq d t φ.1) ^ ((2 : ℝ)⁻¹) ≤
        ENNReal.ofReal (C * ‖domainTestMapZero (ha.trans has.le) D φ‖) := by
  obtain ⟨m, θ, hθ, hθ', hcritical, hlt, hgt⟩ := exists_noncritical_order_between ha has
  exact ⟨(m : ℝ) + θ, hlt, hgt,
    exists_globalTestNorm_le_domain hd hD hbound hne hgraph (ha.trans has.le)
      m hθ hθ' hcritical hgt.le⟩

end Sandpile.Continuum

end
