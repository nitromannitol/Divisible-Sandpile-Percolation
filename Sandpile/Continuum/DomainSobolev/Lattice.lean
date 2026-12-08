module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Sandpile.Support.ContWeightedLimit
public import Mathlib.MeasureTheory.Function.Holder
public import Sandpile.Continuum.DomainSobolev.Domain
public import Sandpile.Support.LatticePairingSobolevMeasurable
public import Sandpile.Continuum.DomainSobolev.Fourier
public import LatticeProb.Analysis.Sobolev.AbsApply

@[expose] public section

/-! # Lattice pairings in the strong domain dual -/

section

/-! # Measurability of Hilbert space duals -/

open MeasureTheory

/-- A strong-dual-valued function is Borel measurable if all its evaluations on a dense
sequence are measurable. -/
theorem measurable_strongDual_of_dense_evaluations
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] [MeasurableSpace (H →L[ℝ] ℝ)] [BorelSpace (H →L[ℝ] ℝ)]
    (v : ℕ → H) (hv : DenseRange v)
    (X : Ω → (H →L[ℝ] ℝ))
    (hX : ∀ n, Measurable (fun ω => X ω (v n))) : Measurable X := by
  let : TopologicalSpace.SeparableSpace H := hv.separableSpace'
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let e : H → (ℕ → ℝ) := fun x n => (InnerProductSpace.toDual ℝ H x) (v n)
  have he_cont : Continuous e := by
    apply continuous_pi
    intro n
    exact continuous_id.inner continuous_const
  have he_inj : Function.Injective e := by
    intro x y hxy
    apply (InnerProductSpace.toDual ℝ H).injective
    ext z
    have hh : (⇑(InnerProductSpace.toDual ℝ H x)) =
        (⇑(InnerProductSpace.toDual ℝ H y)) := by
      apply Continuous.ext_on hv (InnerProductSpace.toDual ℝ H x).continuous
        (InnerProductSpace.toDual ℝ H y).continuous
      rintro _ ⟨n, rfl⟩
      exact congrFun hxy n
    exact congrFun hh z
  have he : MeasurableEmbedding e := he_cont.measurableEmbedding he_inj
  have hrep : Measurable (fun ω => (InnerProductSpace.toDual ℝ H).symm (X ω)) := by
    apply he.measurable_comp_iff.mp
    apply measurable_pi_iff.mpr
    intro n
    simpa only [Function.comp_apply, e, LinearIsometryEquiv.apply_symm_apply] using hX n
  have h := (InnerProductSpace.toDual ℝ H).continuous.measurable.comp hrep
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using h

end

section

/-! # The piecewise-constant lattice embedding on bounded domains -/

open MeasureTheory

namespace Sandpile.Continuum

/-- Only finitely many lattice cells meet a bounded domain, so the embedded
lattice field is square-integrable there for every sample. -/
theorem memLp_embed_restrict {d : ℕ} {D : Set (Space d)} (hD : Bornology.IsBounded D)
    (hDm : MeasurableSet D) (R : ℝ) (f : Site d → ℝ) : MemLp (embed R f) 2 (volume.restrict D) := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
  obtain ⟨L, hL⟩ := hD.exists_norm_le
  have hf : Measurable (embed R f) :=
    (measurable_of_countable f).comp (measurable_pi_iff.2 (Sandpile.Support.measurable_coord R))
  apply MemLp.of_bound hf.aestronglyMeasurable
    (∑ x ∈ Sandpile.Support.supportBox d R L, ‖f x‖)
  apply (ae_restrict_iff' hDm).2
  apply Filter.Eventually.of_forall
  intro z hz
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _)
    (Sandpile.Support.floor_mem_boxFinset R z (hL z hz))

/-- Local square-integrable representatives reproduce the original lattice
pairing on tests supported in the domain. -/
theorem lpPairing_embed_eq_latticePairing {d : ℕ} {D : Set (Space d)}
    (hD : Bornology.IsBounded D) (hDm : MeasurableSet D) (R : ℝ) (f : Site d → ℝ)
    (v : Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
    (φ : Space d → ℝ)
    (hv : (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict D] φ)
    (hφ : Function.support φ ⊆ D) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing ((volume : Measure (Space d)).restrict D)
      2 2 ((memLp_embed_restrict hD hDm R f).toLp (embed R f)) v =
        latticePairing R f φ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral, latticePairing]
  simp only [ContinuousLinearMap.mul_apply']
  calc
    _ = ∫ x in D, embed R f x * φ x := by
      apply integral_congr_ae
      filter_upwards [(memLp_embed_restrict hD hDm R f).coeFn_toLp, hv] with x hx hvx
      rw [hx, hvx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hzero : φ x = 0 := by
        by_contra h
        exact hx (hφ h)
      rw [hzero, mul_zero]

end Sandpile.Continuum

end

section

/-! # The lattice field in the domain Sobolev dual -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- The lattice field, realized through the domain L² pairing. -/
noncomputable def latticeDomainDual {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (R : ℝ) (f : Site d → ℝ) : domainSobolevZero hs D →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict D) 2 2
    ((memLp_embed_restrict hD hDm R f).toLp (embed R f))).comp
      ((domainL2 hs D).comp (domainSobolevZero hs D).subtypeL)

/-- Evaluation on a test recovers its lattice pairing. -/
theorem latticeDomainDual_test {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (R : ℝ) (f : Site d → ℝ) (φ : testFnSubmodule D) :
    latticeDomainDual hs hD hDm R f (domainTestMapZero hs D φ) = latticePairing R f φ.1 := by
  apply lpPairing_embed_eq_latticePairing hD hDm R f _ φ.1
  · exact domainL2_test_ae hs D φ
  · exact Set.Subset.trans (subset_tsupport φ.1) φ.property.2.2

/-- There is a sequence of actual tests whose images are dense in the completed test space. -/
theorem exists_dense_domain_tests {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    ∃ φ : ℕ → testFnSubmodule D, DenseRange (fun n => domainTestMapZero hs D (φ n)) := by
  let T := Set.range (domainTestMapZero hs D)
  let : Nonempty T := ⟨⟨domainTestMapZero hs D 0, ⟨0, rfl⟩⟩⟩
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq T
  have hpre : ∀ n, ∃ φ, domainTestMapZero hs D φ = (v n).1 := fun n => (v n).2
  choose φ hφ using hpre
  refine ⟨φ, ?_⟩
  have hd : DenseRange (Subtype.val : T → domainSobolevZero hs D) :=
    (domainTestMapZero_denseRange hs D).denseRange_val
  have hc := hd.comp hv continuous_subtype_val
  change DenseRange (fun n => (v n).1) at hc
  rw [show (fun n => domainTestMapZero hs D (φ n)) = (fun n => (v n).1) from funext hφ]
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- The strong-dual-valued lattice field is Borel measurable. -/
theorem measurable_latticeDomainDual {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D) (R : ℝ) :
    @Measurable _ _ inferInstance (borel _) (latticeDomainDual hs hD hDm R) := by
  obtain ⟨φ, hφ⟩ := exists_dense_domain_tests hs D
  refine @measurable_strongDual_of_dense_evaluations (domainSobolevZero hs D)
    (Site d → ℝ) _ _ _ _ (borel _) ⟨rfl⟩
    (fun n => domainTestMapZero hs D (φ n)) hφ (latticeDomainDual hs hD hDm R) ?_
  intro n
  simp_rw [latticeDomainDual_test]
  exact (Sandpile.Support.continuous_latticePairing R (φ n).property).measurable

end Sandpile.Continuum

end

section

/-! # Extensions of domain Sobolev dual functionals -/

open LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- A raw Fourier unit test maps to the unit ball of the domain test closure. -/
theorem domainTestMapZero_norm_le_one {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (φ : testFnSubmodule D)
    (hφ : sobolevNormSq d s φ.1 ≤ 1) : ‖domainTestMapZero hs D φ‖ ≤ 1 := by
  have hsq : ‖realWeightedFourierTestMap hs D φ‖ ^ 2 ≤ (1 : ℝ) := by
    rw [realWeightedFourierTestMap_norm_sq]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hφ
  have hn : ‖realWeightedFourierTestMap hs D φ‖ ≤ 1 := by
    nlinarith [norm_nonneg (realWeightedFourierTestMap hs D φ)]
  exact (domainQuotientMap_norm_le hs D (realWeightedFourierTestMap hs D φ)).trans hn

/-- An extension agreeing on tests has raw dual norm bounded by the operator norm. -/
theorem negSobolevNorm_le_domain_dual_norm {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (U : domainSobolevZero hs D →L[ℝ] ℝ)
    (F : (Space d → ℝ) → ℝ)
    (hF : ∀ φ : testFnSubmodule D, F φ.1 = U (domainTestMapZero hs D φ)) :
    negSobolevNorm d s D F ≤ ENNReal.ofReal ‖U‖ := by
  unfold negSobolevNorm
  apply sSup_le
  rintro v ⟨φ, ht, hn, rfl⟩
  let ψ : testFnSubmodule D := ⟨φ, ht⟩
  apply ENNReal.ofReal_le_ofReal
  rw [hF ψ]
  calc
    |U (domainTestMapZero hs D ψ)| = ‖U (domainTestMapZero hs D ψ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖U‖ * ‖domainTestMapZero hs D ψ‖ := U.le_opNorm _
    _ ≤ ‖U‖ * 1 := mul_le_mul_of_nonneg_left (domainTestMapZero_norm_le_one hs D ψ hn)  (norm_nonneg U)
    _ = ‖U‖ := mul_one _

/-- Every continuous domain dual functional extends to a raw linear functional. -/
theorem exists_raw_domain_dual_extension {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (U : domainSobolevZero hs D →L[ℝ] ℝ) :
    ∃ F : (Space d → ℝ) →ₗ[ℝ] ℝ,
      (∀ φ : testFnSubmodule D, F φ.1 = U (domainTestMapZero hs D φ)) ∧
      negSobolevNorm d s D F ≤ ENNReal.ofReal ‖U‖ := by
  obtain ⟨F, hF⟩ := (U.toLinearMap.comp (domainTestMapZero hs D)).exists_extend
  have htest : ∀ φ : testFnSubmodule D, F φ.1 = U (domainTestMapZero hs D φ) := by
    intro φ
    exact LinearMap.congr_fun hF φ
  exact ⟨F, htest, negSobolevNorm_le_domain_dual_norm hs D U F htest⟩

end Sandpile.Continuum

end

section

/-! # Comparison of a raw negative Sobolev norm with a domain dual norm -/

open LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- A comparison on actual tests bounds the norm of the domain dual functional. -/
theorem domain_dual_norm_le_negSobolevNorm {d : ℕ} {s t : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (U : domainSobolevZero hs D →L[ℝ] ℝ)
    (F : (Space d → ℝ) →ₗ[ℝ] ℝ)
    (hF : ∀ φ : testFnSubmodule D, F φ.1 = U (domainTestMapZero hs D φ))
    (C : ℝ) (hC : 0 ≤ C)
    (hcompare : ∀ φ : testFnSubmodule D,
      (sobolevNormSq d t φ.1) ^ ((2 : ℝ)⁻¹) ≤
        ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖))
    (hfinite : negSobolevNorm d t D F ≠ ∞) :
    ‖U‖ ≤ C * (negSobolevNorm d t D F).toReal := by
  let M := (negSobolevNorm d t D F).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hsmul : ∀ (c : ℝ) (φ : Space d → ℝ),
      F (fun x => c * φ x) = c * F φ := by
    intro c φ
    change F (c • φ) = c * F φ
    rw [map_smul]
    rfl
  have hbound : ∀ φ : testFnSubmodule D,
      ‖U (domainTestMapZero hs D φ)‖ ≤ (C * M) * ‖domainTestMapZero hs D φ‖ := by
    intro φ
    rw [← hF φ, Real.norm_eq_abs]
    have ha : 0 ≤ C * ‖domainTestMapZero hs D φ‖ := mul_nonneg hC (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (M + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hη : 0 < C * ‖domainTestMapZero hs D φ‖ + δ := add_pos_of_nonneg_of_pos ha hδ
    have hn : sobolevNormSq d t φ.1 ≤
        ENNReal.ofReal ((C * ‖domainTestMapZero hs D φ‖ + δ) ^ 2) := by
      have h := (hcompare φ).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hδ.le))
      have h' := (ENNReal.rpow_inv_le_iff (show (0 : ℝ) < 2 by norm_num)).mp h
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] at h'
      simpa only [ENNReal.ofReal_pow hη.le] using h'
    have hb := abs_apply_le_negSobolevNorm D t _ hη F hsmul φ.property hn
    have hb' := ENNReal.toReal_mono (by finiteness :
      ENNReal.ofReal (C * ‖domainTestMapZero hs D φ‖ + δ) *
        negSobolevNorm d t D F ≠ ∞) hb
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hη.le] at hb'
    change |F φ.1| ≤ (C * ‖domainTestMapZero hs D φ‖ + δ) * M at hb'
    have hδM : δ * M ≤ ε := by
      dsimp [δ]
      have hden : 0 < M + 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
    nlinarith
  apply U.opNorm_le_bound (mul_nonneg hC hM)
  have hmem : ∀ y : domainSobolevZero hs D,
      y ∈ Set.range (domainTestMapZero hs D) → ‖U y‖ ≤ (C * M) * ‖y‖ := by
    intro y hy
    obtain ⟨φ, rfl⟩ := hy
    exact hbound φ
  intro x
  exact (domainTestMapZero_denseRange hs D).induction hmem
    (isClosed_le (by fun_prop) (by fun_prop)) x

end Sandpile.Continuum

end
