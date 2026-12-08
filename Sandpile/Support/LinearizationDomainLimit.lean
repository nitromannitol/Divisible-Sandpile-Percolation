module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Sandpile.Continuum.DomainSobolev.Lattice
public import Sandpile.Support.Dgt4ALinNegSobolev
public import Sandpile.Continuum.DomainSobolev.Comparison
public import Sandpile.Frozen.DGT4LinearizationFromSurvival
public import Sandpile.Support.LinStep3Core
public import Sandpile.Continuum.DomainSobolev.GraphCharts
public import Sandpile.External.RellichKondrachovNegSobolevProved
public import Sandpile.Support.LatticePairingSobolevMeasurable

@[expose] public section

/-! # The linearization error in the domain Sobolev norm -/

section

/-! # Convergence in measure from an eventual norm comparison -/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Sandpile.Continuum

/-- Strict vanishing tails of an extended-real bound imply convergence to zero
in measure for a norm eventually controlled by its finite real value. -/
theorem tendstoInMeasure_zero_of_norm_bound {Ω I E : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {P : Measure Ω} {l : Filter I} (X : I → Ω → E) (G : I → Ω → ℝ≥0∞)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ i in l, ∀ ω, ‖X i ω‖ ≤ C * (G i ω).toReal)
    (htail : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => P {ω | ENNReal.ofReal δ < G i ω}) l (𝓝 0)) :
    TendstoInMeasure P X l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [sub_zero]
  let B := C + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos hC zero_lt_one
  let δ := ε / (2 * B)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hBδ : B * δ = ε / 2 := by
    dsimp [δ]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htail δ hδ)
    (Filter.Eventually.of_forall fun _ => bot_le)
  filter_upwards [hbound] with i hi
  apply measure_mono
  intro ω hω
  change ε ≤ ‖X i ω‖ at hω
  change ENNReal.ofReal δ < G i ω
  have hreal : δ < (G i ω).toReal := by
    by_contra! h
    have hb := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num) : C ≤ B) (ENNReal.toReal_nonneg (a := G i ω))
    have hb' := mul_le_mul_of_nonneg_left h hB.le
    rw [hBδ] at hb'
    linarith [hi ω]
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).2 hreal).trans_le
    ENNReal.ofReal_toReal_le

end Sandpile.Continuum

end

section

/-! # Transfer of the raw lattice norm tails to the actual domain dual -/

open Filter MeasureTheory LatticeProb.Sobolev
open scoped Topology ENNReal

namespace Sandpile.Continuum

/-- A cross-order test comparison bounds the norm of the actual lattice field
by the finite raw norm on the same evaluations. -/
theorem norm_latticeDomainDual_le_raw {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (C : ℝ) (hC : 0 ≤ C)
    (hcompare : ∀ φ : testFnSubmodule D,
      (sobolevNormSq d t φ.1) ^ ((2 : ℝ)⁻¹) ≤
        ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖))
    (R : ℝ) (f : Site d → ℝ) :
    ‖latticeDomainDual hs hD hDm R f‖ ≤
      C * (negSobolevNorm d t D (latticePairing R f)).toReal := by
  obtain ⟨F, hF, hFbound⟩ := exists_raw_domain_dual_extension ht D
      (latticeDomainDual ht hD hDm R f)
  have htest (φ : testFnSubmodule D) : F φ.1 = latticePairing R f φ.1 :=
    (hF φ).trans (latticeDomainDual_test ht hD hDm R f φ)
  have hnorm : negSobolevNorm d t D F = negSobolevNorm d t D (latticePairing R f) :=
    Sandpile.Support.negSobolevNorm_congr (fun φ hφ => htest ⟨φ, hφ⟩)
  rw [← hnorm]
  refine domain_dual_norm_le_negSobolevNorm hs D _ F ?_ C hC hcompare
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFbound)
  intro φ
  rw [latticeDomainDual_test]
  exact htest φ

/-- The strict raw lattice norm tails imply convergence to zero in probability
of the actual domain random elements under the test comparison. -/
theorem tendstoInMeasure_latticeDomainDual_of_raw_tails {d : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) {D : Set (Space d)}
    (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (C : ℝ) (hC : 0 ≤ C)
    (hcompare : ∀ φ : testFnSubmodule D,
      (sobolevNormSq d t φ.1) ^ ((2 : ℝ)⁻¹) ≤
        ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖))
    {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) (l : Filter I) (R : I → ℝ)
    (f : I → Ω → Site d → ℝ)
    (htail : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i => P {ω | ENNReal.ofReal ε <
        negSobolevNorm d t D (latticePairing (R i) (f i ω))}) l (𝓝 0)) :
    TendstoInMeasure P (fun i ω => latticeDomainDual hs hD hDm (R i) (f i ω)) l (fun _ => 0) := by
  let X : I → Ω → (domainSobolevZero hs D →L[ℝ] ℝ) :=
    fun i ω => latticeDomainDual hs hD hDm (R i) (f i ω)
  let G : I → Ω → ℝ≥0∞ := fun i ω => negSobolevNorm d t D (latticePairing (R i) (f i ω))
  have hnorm : ∀ᶠ i in l, ∀ ω, ‖X i ω‖ ≤ C * (G i ω).toReal :=
    Filter.Eventually.of_forall fun i ω =>
      norm_latticeDomainDual_le_raw hs ht hD hDm C hC hcompare (R i) (f i ω)
  exact @tendstoInMeasure_zero_of_norm_bound Ω I (domainSobolevZero hs D →L[ℝ] ℝ)
    _ _ P l X G C hC hnorm htail

end Sandpile.Continuum

end

section

/-! # Convergence of lattice fields from real-valued raw norm tails -/

open Filter MeasureTheory LatticeProb.Sobolev
open scoped Topology ENNReal

namespace Sandpile.Continuum

/-- Vanishing real-valued raw norm tails imply convergence in measure of the
actual lattice domain dual at any strictly greater Sobolev order. -/
theorem tendstoInMeasure_latticeDomainDual_of_real_raw_tails
    {d : ℕ} (hd : 1 ≤ d) {D : Set (Space d)} (hD : IsOpen D)
    (hbound : Bornology.IsBounded D) (hne : Dᶜ.Nonempty)
    (hgraph : ∀ p ∈ frontier D, Nonempty (LocalBoundaryGraph (Space (d - 1)) (Space d) D p))
    {a s : ℝ} (ha : 0 ≤ a) (has : a < s)
    {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : Filter I) (R : I → ℝ) (f : I → Ω → Site d → ℝ)
    (htail : ∀ t : ℝ, a < t → ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i => (P {ω | ENNReal.ofReal ε <
        negSobolevNorm d t D (latticePairing (R i) (f i ω))}).toReal) l (𝓝 0)) :
    TendstoInMeasure P
      (fun i ω => latticeDomainDual (ha.trans has.le) hbound hD.measurableSet (R i) (f i ω))
      l (fun _ => 0) := by
  obtain ⟨t, hat, _, C, hC, hcompare⟩ :=
    exists_globalTestNorm_le_domain_at_intermediate_order hd hD hbound hne hgraph ha has
  apply tendstoInMeasure_latticeDomainDual_of_raw_tails (ha.trans has.le)
    (ha.trans hat.le) hbound hD.measurableSet C hC.le hcompare P l R f
  intro ε hε
  have h := ENNReal.continuous_ofReal.tendsto (0 : ℝ) |>.comp (htail t hat ε hε)
  simpa only [Function.comp_def, ENNReal.ofReal_zero, ENNReal.ofReal_toReal (measure_ne_top P _)] using h

end Sandpile.Continuum

end

section

/-! # Extension of eventual path covariance bounds -/

open MeasureTheory ProbabilityTheory Filter Topology

/-- An eventual uniform path covariance bound extends to every real scale. -/
theorem Sandpile.eventual_path_covariance_all_scales
    (d : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (T C : ℝ)
    (hcov : ∀ δ : ℝ, δ ∈ Set.Ioo 0 T →
      ∃ εfun : ℝ → ℝ, (∀ R : ℝ, 0 ≤ εfun R) ∧ Tendsto εfun atTop (𝓝 0) ∧
        ∀ᶠ R : ℝ in atTop, ∀ i j : ℕ,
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
    ∀ δ : ℝ, δ ∈ Set.Ioo 0 T →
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
              max C 0 / (δ * R ^ 2) *
                (∑ r ∈ Finset.range (i + 1), ∑ h ∈ Finset.range (j + 1),
                  Set.indicator {p : ℕ × ℕ | X p.1 = Y p.2} (fun _ => (1 : ℝ)) (r, h)) +
                εfun R := by
  classical
  intro δ hδ
  obtain ⟨ε, hε0, hεlim, hbound⟩ := hcov δ hδ
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 hbound
  let e : ℝ → ℝ := fun R => if A ≤ R then ε R else 1
  refine ⟨e, ?_, ?_, ?_⟩
  · intro R
    dsimp [e]
    split_ifs
    · exact hε0 R
    · norm_num
  · apply hεlim.congr'
    filter_upwards [eventually_ge_atTop A] with R hR
    simp only [e, hR, ite_true]
  · intro R i j hi hj X Y hX hY
    have hsum : 0 ≤ ∑ r ∈ Finset.range (i + 1), ∑ h ∈ Finset.range (j + 1),
        Set.indicator {p : ℕ × ℕ | X p.1 = Y p.2} (fun _ => (1 : ℝ)) (r, h) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hden : 0 ≤ δ * R ^ 2 := mul_nonneg hδ.1.le (sq_nonneg R)
    by_cases hR : A ≤ R
    · simp only [e, hR, ite_true]
      refine (hA R hR i j hi hj X Y hX hY).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left C 0) hden) hsum) le_rfl
    · have hone := Sandpile.abs_cov_survival_le_one ν ⌊R ^ 2 * T⌋₊ i j X Y
      change |_ - _ * _| ≤ _ at hone
      refine hone.trans ?_
      simp only [e, hR, ite_false]
      exact le_add_of_nonneg_left (mul_nonneg (div_nonneg (le_max_right C 0) hden) hsum)

end

section

/-! # Linearization in the domain Sobolev dual -/

open MeasureTheory ProbabilityTheory Filter LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

theorem Sandpile.Continuum.dgt4_linearization_from_survival_domain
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
        ∀ᶠ R : ℝ in atTop, ∀ i j : ℕ,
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
    (∀ φ : Sandpile.Continuum.Space d → ℝ, Sandpile.Continuum.IsTestFn Set.univ φ →
        Tendsto (fun R : ℝ =>
            ∫ σ, (R ^ (((d : ℝ) - 4) / 2) *
              Sandpile.Continuum.latticePairing R
                (fun x => Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
                  Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
                  ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
                    q R j * (Sandpile.avg^[j] (Sandpile.scenery d σ)) x) φ) ^ 2
              ∂(Sandpile.centeredMassLaw d ν)) atTop (𝓝 0)) ∧
      ∀ (s : ℝ) (hds : ((d : ℝ) - 4) / 2 < s)
        (D : Set (Space d)) (hD : IsDomain D),
        (∀ p ∈ frontier D, Nonempty (SmoothBoundaryGraph (Space (d - 1)) (Space d) D p)) →
        let hs : 0 ≤ s := by
          have hd' : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        TendstoInMeasure (Sandpile.centeredMassLaw d ν)
          (fun (R : ℝ) (σ : Sandpile.Site d → ℝ) =>
            latticeDomainDual hs hD.2.1 hD.1.measurableSet R
              (fun x => R ^ (((d : ℝ) - 4) / 2) *
                (Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
                  Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
                  ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
                    q R j * (Sandpile.avg^[j] (Sandpile.scenery d σ)) x)))
          atTop (fun _ => 0) := by
  obtain ⟨C, hcov⟩ := hcov
  obtain ⟨htest, htail⟩ := Sandpile.dgt4_linearization_from_survival d hd ν hatom hmean
    hvar hvar' T hT q hq hsurvival
      ⟨max C 0, Sandpile.eventual_path_covariance_all_scales d ν T C hcov⟩
  refine ⟨htest, ?_⟩
  intro s hds D hD hgraph
  have ha : 0 ≤ ((d : ℝ) - 4) / 2 := by
    have hd' : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hne : Dᶜ.Nonempty := by
    have : NeZero d := ⟨by omega⟩
    by_contra hn
    have he : D = Set.univ := by simpa using Set.not_nonempty_iff_eq_empty.1 hn
    exact NormedSpace.unbounded_univ ℝ (Space d) (he ▸ hD.2.1)
  have hlocal (p : Space d) (hp : p ∈ frontier D) :
      Nonempty (LocalBoundaryGraph (Space (d - 1)) (Space d) D p) :=
    (Classical.choice (hgraph p hp)).nonempty_localBoundaryGraph
  apply tendstoInMeasure_latticeDomainDual_of_real_raw_tails (show 1 ≤ d by omega)
    hD.1 hD.2.1 hne hlocal ha hds (Sandpile.centeredMassLaw d ν) atTop id
  intro t ht ε hε
  have h := htail t ht D hD ε hε
  have hpair (R c : ℝ) (f : Sandpile.Site d → ℝ) :
      latticePairing R (fun x => c * f x) = fun φ => c * latticePairing R f φ :=
    funext (Sandpile.Support.latticePairing_const_mul R c f)
  simpa only [id_eq, hpair] using h

/-- At each fixed scale the realized residual is Borel measurable. -/
theorem Sandpile.Continuum.measurable_linearization_domain_dual
    {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {D : Set (Space d)}
    (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (ν : Measure ℝ) (T R : ℝ) (q : ℝ → ℕ → ℝ) :
    @Measurable _ _ inferInstance (borel _)
      (fun σ : Sandpile.Site d → ℝ =>
        latticeDomainDual hs hD hDm R
          (fun x => R ^ (((d : ℝ) - 4) / 2) *
            (Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
              Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
              ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
                q R j * (Sandpile.avg^[j] (Sandpile.scenery d σ)) x))) := by
  have hσ : Measurable (fun (σ : Sandpile.Site d → ℝ) (x : Sandpile.Site d) =>
      R ^ (((d : ℝ) - 4) / 2) *
        (Sandpile.odometer σ ⌊R ^ 2 * T⌋₊ x -
          Sandpile.meanOdometer (Sandpile.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊ -
          ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
            q R j * (Sandpile.avg^[j] (Sandpile.scenery d σ)) x)) := by
    apply Measurable.of_eval
    intro x
    exact (((Sandpile.measurable_odometer _ x).sub measurable_const).sub
      ((Sandpile.Support.measurable_weightedField (q R) ⌊R ^ 2 * T⌋₊ x).comp
        (Sandpile.measurable_scenery d))).const_mul _
  exact (measurable_latticeDomainDual hs hD hDm R).comp hσ

end
