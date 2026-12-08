module

public import LatticeProb.Analysis.Sobolev.DualNet
public import LatticeProb.Analysis.Sobolev.RellichConvolvedCompact
public import Sandpile.Continuum.DomainSobolev.Lattice
public import Mathlib
public import Sandpile.Continuum.DomainSobolev.Fourier
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

/-! # Compactness and weak convergence of domain dual laws -/

section

/-! # Finite-coordinate bounds at positive radius -/

open scoped ENNReal

namespace LatticeProb.Sobolev

private theorem unit_bound {d : ℕ} (D : Set (Space d))
    (hD : IsDomain D) {s₀ s : ℝ} (h : s₀ < s) (η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (ψ : Fin N → Space d → ℝ), (∀ i, IsTestFn D (ψ i)) ∧
      ∀ F : (Space d → ℝ) → ℝ,
        (∀ φ ψ : Space d → ℝ, F (φ + ψ) = F φ + F ψ) →
        (∀ (c : ℝ) (φ : Space d → ℝ), F (fun x => c * φ x) = c * F φ) →
        negSobolevNorm d s₀ D F ≤ 1 →
          negSobolevNorm d s D F ≤ (⨆ i, ENNReal.ofReal |F (ψ i)|) + ENNReal.ofReal η := by
  obtain ⟨N, ψ, hψt, hnet⟩ :=
    rellichKondrachovNegSobolev_holds d D hD s₀ s h η hη
  exact ⟨N, ψ, hψt, fun F hadd hsmul hF =>
    negSobolevNorm_le_sup_add D h η hη N ψ hψt hnet F hadd hsmul hF⟩

/-- A bounded negative Sobolev ball is controlled by finitely many test evaluations. -/
theorem negSobolevNorm_le_finset_sup_add_of_le {d : ℕ} (D : Set (Space d))
    (hD : IsDomain D) {s₀ t r ε : ℝ} (hst : s₀ < t) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (N : ℕ) (ψ : Fin N → Space d → ℝ), (∀ i, IsTestFn D (ψ i)) ∧
      ∀ F : (Space d → ℝ) →ₗ[ℝ] ℝ,
        negSobolevNorm d s₀ D F ≤ ENNReal.ofReal r →
        negSobolevNorm d t D F ≤ (⨆ i, ENNReal.ofReal |F (ψ i)|) + ENNReal.ofReal ε := by
  have hrne : r ≠ 0 := ne_of_gt hr
  obtain ⟨N, ψ, hψ, hnet⟩ := unit_bound D hD hst (ε / r) (div_pos hε hr)
  refine ⟨N, ψ, hψ, ?_⟩
  intro F hF
  let G : (Space d → ℝ) → ℝ := fun φ => r⁻¹ * F φ
  have hG : negSobolevNorm d s₀ D G ≤ 1 := by
    calc
      negSobolevNorm d s₀ D G ≤ ENNReal.ofReal |r⁻¹| * negSobolevNorm d s₀ D F :=
        negSobolevNorm_smul_le s₀ D r⁻¹ F
      _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := by
        rw [abs_of_pos (inv_pos.mpr hr)]
        exact mul_le_mul_right hF _
      _ = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hrne,
          ENNReal.ofReal_one]
  have hnetG := hnet G (by intro φ χ; simp [G, map_add, mul_add])
    (by
      intro c φ
      change r⁻¹ * F (c • φ) = c * (r⁻¹ * F φ)
      rw [map_smul]
      simp only [smul_eq_mul]
      ring) hG
  have hscale : negSobolevNorm d t D F ≤ ENNReal.ofReal r * negSobolevNorm d t D G := by
    have h := negSobolevNorm_smul_le t D r G
    have hcancel : (fun φ => r * G φ) = F := by
      funext φ
      simp [G, hrne]
    rw [hcancel, abs_of_pos hr] at h
    exact h
  calc
    negSobolevNorm d t D F ≤ ENNReal.ofReal r * negSobolevNorm d t D G := hscale
    _ ≤ ENNReal.ofReal r * ((⨆ i, ENNReal.ofReal |G (ψ i)|) + ENNReal.ofReal (ε / r)) :=
      mul_le_mul_right hnetG _
    _ = (⨆ i, ENNReal.ofReal |F (ψ i)|) + ENNReal.ofReal ε := by
      rw [mul_add, ENNReal.mul_iSup]
      congr 1
      · apply iSup_congr
        intro i
        rw [show G (ψ i) = r⁻¹ * F (ψ i) from rfl, abs_mul,
          abs_of_pos (inv_pos.mpr hr), ← ENNReal.ofReal_mul hr.le,
          ← mul_assoc, mul_inv_cancel₀ hrne, one_mul]
      · rw [← ENNReal.ofReal_mul hr.le, show r * (ε / r) = ε by field_simp]


end LatticeProb.Sobolev

end

section

/-! # Finite-coordinate control of domain dual distance -/

open LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- A bounded raw dual ball admits a finite-coordinate distance estimate. -/
theorem domain_dual_dist_le_fin_coordinates {d : ℕ} {s s₀ t : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (hD : IsDomain D) (hst : s₀ < t)
    (C : ℝ) (hC : 0 < C)
    (hcompare : ∀ φ : testFnSubmodule D,
      (sobolevNormSq d t φ.1) ^ ((2 : ℝ)⁻¹) ≤
        ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖))
    (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (ψ : Fin N → testFnSubmodule D),
      ∀ (U V : domainSobolevZero hs D →L[ℝ] ℝ),
        (∃ F : (Space d → ℝ) →ₗ[ℝ] ℝ,
          (∀ φ : testFnSubmodule D, F φ.1 = U (domainTestMapZero hs D φ)) ∧
          negSobolevNorm d s₀ D F ≤ ENNReal.ofReal R) →
        (∃ G : (Space d → ℝ) →ₗ[ℝ] ℝ,
          (∀ φ : testFnSubmodule D, G φ.1 = V (domainTestMapZero hs D φ)) ∧
          negSobolevNorm d s₀ D G ≤ ENNReal.ofReal R) →
        dist U V ≤ dist (fun i => C * U (domainTestMapZero hs D (ψ i)))
          (fun i => C * V (domainTestMapZero hs D (ψ i))) + ε := by
  obtain ⟨N, ψ, hψ, hnet⟩ :=
    negSobolevNorm_le_finset_sup_add_of_le D hD hst (show 0 < 2 * R by positivity)
      (div_pos hε hC)
  let ψ' : Fin N → testFnSubmodule D := fun i => ⟨ψ i, hψ i⟩
  refine ⟨N, ψ', ?_⟩
  intro U V ⟨F, hF, hFr⟩ ⟨G, hG, hGr⟩
  let H := F - G
  have hHr : negSobolevNorm d s₀ D H ≤ ENNReal.ofReal (2 * R) := by
    calc
      negSobolevNorm d s₀ D H ≤ negSobolevNorm d s₀ D F + negSobolevNorm d s₀ D G :=
        negSobolevNorm_sub_le s₀ D F G
      _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := add_le_add hFr hGr
      _ = ENNReal.ofReal (2 * R) := by rw [← ENNReal.ofReal_add hR.le hR.le]; congr 1; ring
  let f : Fin N → ℝ := fun i => (U - V) (domainTestMapZero hs D (ψ' i))
  have hsup : (⨆ i, ENNReal.ofReal |H (ψ i)|) ≤ ENNReal.ofReal ‖f‖ := by
    apply iSup_le
    intro i
    apply ENNReal.ofReal_le_ofReal
    have hv : H (ψ i) = f i := by
      change F (ψ i) - G (ψ i) = _
      rw [hF (ψ' i), hG (ψ' i)]
      rfl
    rw [hv, ← Real.norm_eq_abs]
    exact norm_le_pi_norm f i
  have ht : negSobolevNorm d t D H ≤ ENNReal.ofReal (‖f‖ + ε / C) := by
    calc
      negSobolevNorm d t D H ≤ (⨆ i, ENNReal.ofReal |H (ψ i)|) + ENNReal.ofReal (ε / C) :=
        hnet H hHr
      _ ≤ ENNReal.ofReal ‖f‖ + ENNReal.ofReal (ε / C) := add_le_add hsup le_rfl
      _ = ENNReal.ofReal (‖f‖ + ε / C) := (ENNReal.ofReal_add (norm_nonneg _) (div_nonneg hε.le hC.le)).symm
  have htfin : negSobolevNorm d t D H ≠ ∞ := ne_top_of_le_ne_top (by simp) ht
  have htReal : (negSobolevNorm d t D H).toReal ≤ ‖f‖ + ε / C := by
    have h := ENNReal.toReal_mono (show ENNReal.ofReal (‖f‖ + ε / C) ≠ ∞ by simp) ht
    simpa only [ENNReal.toReal_ofReal (add_nonneg (norm_nonneg _) (div_nonneg hε.le hC.le))] using h
  have hdual := domain_dual_norm_le_negSobolevNorm hs D (U - V) H
    (by intro φ; change F φ.1 - G φ.1 = _; rw [hF φ, hG φ]; rfl)
    C hC.le hcompare htfin
  have hcoord : dist (fun i => C * U (domainTestMapZero hs D (ψ' i)))
      (fun i => C * V (domainTestMapZero hs D (ψ' i))) = C * ‖f‖ := by
    rw [dist_eq_norm]
    have heq : (fun i => C * U (domainTestMapZero hs D (ψ' i))) -
        (fun i => C * V (domainTestMapZero hs D (ψ' i))) = C • f := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f, sub_apply]
      ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hC]
  rw [hcoord, dist_eq_norm U V]
  calc
    ‖U - V‖ ≤ C * (negSobolevNorm d t D H).toReal := hdual
    _ ≤ C * (‖f‖ + ε / C) := mul_le_mul_of_nonneg_left htReal hC.le
    _ = C * ‖f‖ + ε := by field_simp


end Sandpile.Continuum

end

section

/-! # Total boundedness from finite-dimensional approximations -/

namespace Sandpile.Continuum

/-- Uniform approximation of distances on a set by bounded finite-dimensional
coordinates gives total boundedness in the original metric. -/
theorem totallyBounded_of_finite_coordinates {X : Type*} [PseudoMetricSpace X]
    {S : Set X}
    (h : ∀ ε > (0 : ℝ), ∃ (n : ℕ) (f : X → (Fin n → ℝ)),
      (∃ M : ℝ, ∀ x ∈ S, ‖f x‖ ≤ M) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist (f x) (f y) + ε) :
    TotallyBounded S := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨n, f, ⟨M, hM⟩, hdist⟩ := h (ε / 2) (by positivity)
  have hsub : f '' S ⊆ Metric.closedBall (0 : Fin n → ℝ) M := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [Metric.mem_closedBall] using hM x hx
  have him := (isCompact_closedBall (0 : Fin n → ℝ) M).totallyBounded.subset hsub
  obtain ⟨T, hTS, hT, hcover⟩ := Metric.finite_approx_of_totallyBounded him
    (ε / 2) (by positivity)
  have hpre (y : T) : ∃ x ∈ S, f x = y := hTS y.property
  choose pick hp hfp using hpre
  let := hT.fintype
  refine ⟨Set.range pick, Set.finite_range pick, ?_⟩
  intro x hx
  have hfx := hcover (Set.mem_image_of_mem f hx)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hfx
  obtain ⟨y, hy, hxy⟩ := hfx
  let z : T := ⟨y, hy⟩
  have hz : dist (f x) (f (pick z)) < ε / 2 := by
    simpa only [hfp z] using hxy
  refine Set.mem_iUnion.2 ⟨pick z, Set.mem_iUnion.2 ⟨Set.mem_range_self z, ?_⟩⟩
  apply Metric.mem_ball.2
  have hle := hdist x hx (pick z) (hp z)
  linarith

end Sandpile.Continuum

end

section

/-! # Compactness of raw negative Sobolev balls in the domain dual -/

open LatticeProb.Sobolev
open scoped ENNReal BigOperators

namespace Sandpile.Continuum

/-- Domain dual functionals represented on tests by a raw bounded functional. -/
def rawDualBall {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))
    (s₀ R : ℝ) : Set (domainSobolevZero hs D →L[ℝ] ℝ) :=
  {U | ∃ F : (Space d → ℝ) →ₗ[ℝ] ℝ,
    (∀ φ : testFnSubmodule D, F φ.1 = U (domainTestMapZero hs D φ)) ∧
    negSobolevNorm d s₀ D F ≤ ENNReal.ofReal R}

/-- The raw ball has compact closure in the norm topology of the domain dual. -/
theorem isCompact_closure_rawDualBall {d : ℕ} {s s₀ t : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (hD : IsDomain D) (hst : s₀ < t)
    (C : ℝ) (hC : 0 < C)
    (hcompare : ∀ φ : testFnSubmodule D,
      (sobolevNormSq d t φ.1) ^ ((2 : ℝ)⁻¹) ≤
        ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖))
    (R : ℝ) (hR : 0 < R) : IsCompact (closure (rawDualBall hs D s₀ R)) := by
  classical
  have htest (φ : testFnSubmodule D) (U : domainSobolevZero hs D →L[ℝ] ℝ)
      (hU : U ∈ rawDualBall hs D s₀ R) :
      |U (domainTestMapZero hs D φ)| ≤
        Real.sqrt ((sobolevNormSq d s₀ φ.1).toReal + 1) * R := by
    obtain ⟨F, hF, hFr⟩ := hU
    let η := Real.sqrt ((sobolevNormSq d s₀ φ.1).toReal + 1)
    have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
    have hηsq : η ^ 2 = (sobolevNormSq d s₀ φ.1).toReal + 1 :=
      Real.sq_sqrt (by positivity)
    have hn : sobolevNormSq d s₀ φ.1 ≤ ENNReal.ofReal (η ^ 2) := by
      rw [← ENNReal.ofReal_toReal (isTestFn_sobolevNormSq_lt_top φ.property s₀).ne,
        hηsq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hsmul : ∀ (c : ℝ) (ψ : Space d → ℝ),
        F (fun x => c * ψ x) = c * F ψ := by
      intro c ψ
      change F (c • ψ) = c * F ψ
      rw [map_smul]
      rfl
    have hb := abs_apply_le_negSobolevNorm D s₀ η hη F hsmul φ.property hn
    have hb' : ENNReal.ofReal |F φ.1| ≤ ENNReal.ofReal η * ENNReal.ofReal R := by
      calc
        _ ≤ ENNReal.ofReal η * negSobolevNorm d s₀ D F := hb
        _ ≤ ENNReal.ofReal η * ENNReal.ofReal R := by gcongr
    have hr := ENNReal.toReal_mono (show ENNReal.ofReal η * ENNReal.ofReal R ≠ ∞ by finiteness) hb'
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hη.le, ENNReal.toReal_ofReal hR.le, hF φ] at hr
    exact hr
  have htotal : TotallyBounded (rawDualBall hs D s₀ R) := by
    refine @totallyBounded_of_finite_coordinates _ ContinuousLinearMap.toPseudoMetricSpace _ ?_
    intro ε hε
    obtain ⟨N, ψ, hdist⟩ := domain_dual_dist_le_fin_coordinates hs D hD hst C hC hcompare R hR ε hε
    let B : Fin N → ℝ := fun i => C * (Real.sqrt ((sobolevNormSq d s₀ (ψ i).1).toReal + 1) * R)
    have hB (i : Fin N) : 0 ≤ B i := by dsimp [B]; positivity
    refine ⟨N, (fun U i => C * U (domainTestMapZero hs D (ψ i))), ?_, ?_⟩
    · refine ⟨∑ i, B i, ?_⟩
      intro U hU
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hB i)).2
      intro i
      calc
        ‖C * U (domainTestMapZero hs D (ψ i))‖ = C * |U (domainTestMapZero hs D (ψ i))| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hC]
        _ ≤ B i := mul_le_mul_of_nonneg_left (htest (ψ i) U hU) hC.le
        _ ≤ ∑ j, B j := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
    · intro U hU V hV
      exact hdist U V hU hV
  exact htotal.closure.isCompact_of_isClosed isClosed_closure


end Sandpile.Continuum

end

section

/-! # Tightness from uniform tails and compact envelopes -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- Uniform control by a scalar tail with compact envelopes makes the actual
pushforward laws tight on the entire indicated range of indices. -/
theorem isTightMeasureSet_map_of_tail {Ω I H : Type*} [MeasurableSpace Ω]
    [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) (A : Set I) (X : I → Ω → H) (hX : ∀ i, Measurable (X i))
    (B : I → Ω → ℝ≥0∞)
    (htail : ∀ ε > (0 : ℝ), ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      ∀ i ∈ A, P {ω | M < B i ω} ≤ ENNReal.ofReal ε)
    (hcompact : ∀ r > (0 : ℝ), ∃ K : Set H, IsCompact K ∧
      ∀ i ∈ A, ∀ ω, B i ω ≤ ENNReal.ofReal r → X i ω ∈ K) :
    IsTightMeasureSet (Set.range (fun i : A => Measure.map (X i) P)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 ?_
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδtop : δ ≠ ∞ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top |>.ne
  obtain ⟨M, hM, htailM⟩ := htail δ.toReal (ENNReal.toReal_pos hδ.ne' hδtop)
  let r := M.toReal + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hMr : M ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hM]
    exact ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith)
  obtain ⟨K, hK, hcont⟩ := hcompact r hr
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [Measure.map_apply (hX i) hK.isClosed.measurableSet.compl]
  calc
    _ ≤ P {ω | M < B i ω} := by
      apply measure_mono
      intro ω hω
      exact lt_of_not_ge fun h => hω (hcont i i.property ω (h.trans hMr))
    _ ≤ ENNReal.ofReal δ.toReal := htailM i i.property
    _ = δ := ENNReal.ofReal_toReal hδtop
    _ ≤ ε := min_le_left _ _

end Sandpile.Continuum

end

section

/-! # Identification of a Hilbert-space law from dense test directions -/

open MeasureTheory

namespace Sandpile.Continuum

/-- The scalar laws of the evaluations in a dense set of directions determine
a finite Borel measure on a separable real Hilbert space. -/
theorem measure_eq_of_dense_scalar_laws {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {S : Set H} (hS : Dense S) {μ ν : Measure H} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v ∈ S, μ.map (InnerProductSpace.toDualMap ℝ H v) =
      ν.map (InnerProductSpace.toDualMap ℝ H v)) : μ = ν := by
  apply Measure.ext_of_charFun
  apply Continuous.ext_on hS (continuous_charFun (μ := μ)) (continuous_charFun (μ := ν))
  intro v hv
  rw [charFun_eq_charFunDual_toDualMap, charFun_eq_charFunDual_toDualMap,
    charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, h v hv]

end Sandpile.Continuum

end

section

/-! # Weak convergence from tightness and dense scalar laws -/

open Filter MeasureTheory
open scoped Topology

namespace Sandpile.Continuum

/-- Eventual tightness and convergence of the scalar laws on dense Hilbert
directions determine a weak limit and all its stated scalar laws. -/
theorem exists_tendsto_of_tight_dense_scalar_laws {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {l : Filter I} [l.NeBot] {S : Set H} (hS : Dense S)
    (P : I → ProbabilityMeasure H) (Q : H → ProbabilityMeasure ℝ)
    {T : Set (ProbabilityMeasure H)}
    (hT : IsTightMeasureSet {((p : ProbabilityMeasure H) : Measure H) | p ∈ T})
    (hPT : ∀ᶠ i in l, P i ∈ T)
    (hQ : ∀ v ∈ S, Tendsto
      (fun i => (P i).map (InnerProductSpace.toDualMap ℝ H v)) l (𝓝 (Q v))) :
    ∃ μ : ProbabilityMeasure H, Tendsto P l (𝓝 μ) ∧
      ∀ v ∈ S, μ.map (InnerProductSpace.toDualMap ℝ H v) = Q v := by
  have hK : IsCompact (closure T) := isCompact_closure_of_isTightMeasureSet hT
  have hPK : ∀ᶠ i in l, P i ∈ closure T := hPT.mono fun _ hi => subset_closure hi
  have hcluster (μ : ProbabilityMeasure H) (hμ : MapClusterPt μ l P) :
      ∀ v ∈ S, μ.map (InnerProductSpace.toDualMap ℝ H v) = Q v := by
    intro v hv
    let pr : ProbabilityMeasure H → ProbabilityMeasure ℝ :=
      fun p => p.map (InnerProductSpace.toDualMap ℝ H v)
    have hpr : Continuous pr := ProbabilityMeasure.continuous_map
      (InnerProductSpace.toDualMap ℝ H v).continuous
    have hc : MapClusterPt (pr μ) l (pr ∘ P) := hμ.continuousAt_comp hpr.continuousAt
    have hc' : ClusterPt (pr μ) (𝓝 (Q v)) := hc.clusterPt.mono (hQ v hv)
    by_contra hn
    exact hc'.ne (disjoint_nhds_nhds.2 hn).eq_bot
  obtain ⟨μ, _, hμ⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr (mem_map.2 hPK))
  refine ⟨μ, hK.tendsto_nhds_of_unique_mapClusterPt hPK ?_, hcluster μ hμ⟩
  intro ν _ hν
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_dense_scalar_laws hS
  intro v hv
  rw [← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.toMeasure_map,
    hcluster ν hν v hv, hcluster μ hμ v hv]

end Sandpile.Continuum

end

section

/-! # Weak convergence on an actual strong dual from its test laws -/

open MeasureTheory Filter
open scoped Topology

namespace Sandpile.Continuum

/-- Tight laws on a real Hilbert strong dual converge when their evaluations
converge on a dense set of directions. The limit has those exact scalar laws. -/
theorem exists_tendsto_strongDual_of_tight_test_laws {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace (H →L[ℝ] ℝ)] [BorelSpace (H →L[ℝ] ℝ)]
    {l : Filter I} [l.NeBot] {S : Set H} (hS : Dense S)
    (P : I → ProbabilityMeasure (H →L[ℝ] ℝ)) (Q : H → ProbabilityMeasure ℝ)
    {T : Set (ProbabilityMeasure (H →L[ℝ] ℝ))}
    (hT : IsTightMeasureSet {((p : ProbabilityMeasure (H →L[ℝ] ℝ)) :
      Measure (H →L[ℝ] ℝ)) | p ∈ T})
    (hPT : ∀ᶠ i in l, P i ∈ T)
    (hQ : ∀ v ∈ S, Tendsto (fun i => (P i).map (fun u : H →L[ℝ] ℝ => u v)) l (𝓝 (Q v))) :
    ∃ μ : ProbabilityMeasure (H →L[ℝ] ℝ), Tendsto P l (𝓝 μ) ∧
      ∀ v ∈ S, μ.map (fun u : H →L[ℝ] ℝ => u v) = Q v := by
  let r := InnerProductSpace.toDual ℝ H
  let e := r.symm
  let P' (i : I) := (P i).map e
  let T' := (fun p : ProbabilityMeasure (H →L[ℝ] ℝ) => p.map e) '' T
  have hT' : IsTightMeasureSet {((p : ProbabilityMeasure H) : Measure H) | p ∈ T'} := by
    refine (hT.map e.continuous).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨(q : Measure (H →L[ℝ] ℝ)), ⟨q, hq, rfl⟩, rfl⟩
  have hPT' : ∀ᶠ i in l, P' i ∈ T' :=
    hPT.mono fun i hi => ⟨P i, hi, rfl⟩
  have hscalar (i : I) (v : H) :
      (P' i).map (InnerProductSpace.toDualMap ℝ H v) =
        (P i).map (fun u : H →L[ℝ] ℝ => u v) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [P', ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (InnerProductSpace.toDualMap ℝ H v).continuous.measurable e.continuous.measurable]
    congr 1
    funext u
    simp only [Function.comp_apply, InnerProductSpace.toDualMap_apply_apply]
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hQ' (v : H) (hv : v ∈ S) :
      Tendsto (fun i => (P' i).map (InnerProductSpace.toDualMap ℝ H v)) l (𝓝 (Q v)) := by
    simpa only [hscalar] using hQ v hv
  obtain ⟨μ, hμ, hμQ⟩ := exists_tendsto_of_tight_dense_scalar_laws hS P' Q hT' hPT' hQ'
  refine ⟨μ.map r, ?_, ?_⟩
  · have hmap := (ProbabilityMeasure.continuous_map r.continuous).tendsto μ |>.comp hμ
    have hmapback (i : I) : (P' i).map r = P i := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [P', ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map r.continuous.measurable e.continuous.measurable]
      convert Measure.map_id using 2
      funext u
      exact r.apply_symm_apply u
    have hback : (fun ν : ProbabilityMeasure H => ν.map r) ∘ P' = P := funext hmapback
    rwa [hback] at hmap
  · intro v hv
    rw [← hμQ v hv]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hev : Continuous (fun u : H →L[ℝ] ℝ => u v) := continuous_eval_const v
    rw [Measure.map_map hev.measurable r.continuous.measurable]
    congr 1
    funext x
    simp only [Function.comp_apply, r, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDualMap_apply_apply, real_inner_comm]

end Sandpile.Continuum

end
