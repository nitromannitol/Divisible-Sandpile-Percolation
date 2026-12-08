module

public import Sandpile.Continuum.DomainSobolev.Fourier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Bases

@[expose] public section

/-! # Restriction quotients and completed test spaces -/

section

/-! # Domain Sobolev spaces as restriction quotients -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- The real part of the physical representative. -/
noncomputable def realPhysicalL2 (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    realFourierSpace d hs →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  (Complex.reCLM.compLpL 2 volume).comp
    (((physicalL2 d hs).restrictScalars ℝ).comp (realFourierSpace d hs).subtypeL)

/-- Restriction of the physical representative to the domain. -/
noncomputable def domainRestriction {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    realFourierSpace d hs →L[ℝ] Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
  (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp (realPhysicalL2 d hs)

/-- The subspace of vectors vanishing on the domain. -/
noncomputable def domainKernel {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    Submodule ℝ (realFourierSpace d hs) := (domainRestriction hs D).ker

instance domainKernel_isClosed {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    IsClosed (domainKernel hs D : Set (realFourierSpace d hs)) :=
  (domainRestriction hs D).isClosed_ker

instance domainKernel_completeSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    CompleteSpace (domainKernel hs D) := (domainKernel_isClosed hs D).completeSpace_coe

/-- The Sobolev space on a domain, with the quotient norm. -/
noncomputable def domainSobolev {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :=
  realFourierSpace d hs ⧸ domainKernel hs D

noncomputable instance domainSobolev_normedAddCommGroup {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    NormedAddCommGroup (domainSobolev hs D) := inferInstanceAs
  (NormedAddCommGroup (realFourierSpace d hs ⧸ domainKernel hs D))

noncomputable instance domainSobolev_normedSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    NormedSpace ℝ (domainSobolev hs D) := inferInstanceAs
  (NormedSpace ℝ (realFourierSpace d hs ⧸ domainKernel hs D))

noncomputable instance domainSobolev_innerProductSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    InnerProductSpace ℝ (domainSobolev hs D) := by
  letI : InnerProductSpace ℝ (realFourierSpace d hs) := realFourierSpace_innerProductSpace hs
  letI : CompleteSpace (domainKernel hs D) := domainKernel_completeSpace hs D
  let : (domainKernel hs D).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (domainKernel hs D)
  exact Submodule.instQuotientInnerProductSpace (domainKernel hs D)

instance domainSobolev_completeSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    CompleteSpace (domainSobolev hs D) := inferInstanceAs
  (CompleteSpace (realFourierSpace d hs ⧸ domainKernel hs D))

instance domainSobolev_secondCountable {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    SecondCountableTopology (domainSobolev hs D) := by
  let : SecondCountableTopology (realFourierSpace d hs) := realFourierSpace_secondCountable hs
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    (domainKernel hs D).isOpenQuotientMap_mkQ

/-- The canonical quotient map. -/
noncomputable def domainQuotientMap {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    realFourierSpace d hs →L[ℝ] domainSobolev hs D := (domainKernel hs D).mkQL

theorem domainQuotientMap_norm_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))
    (u : realFourierSpace d hs) : ‖domainQuotientMap hs D u‖ ≤ ‖u‖ :=
  Submodule.Quotient.norm_mk_le _ _

theorem domainQuotientMap_opNorm_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    ‖domainQuotientMap hs D‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using domainQuotientMap_norm_le hs D u

theorem domainRestriction_ae {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))
    (u : realFourierSpace d hs) :
    domainRestriction hs D u =ᵐ[(volume : Measure (Space d)).restrict D]
      fun x => (physicalL2 d hs u.1 x).re := by
  have h₁ := LpToLpRestrictCLM_coeFn ℝ D (realPhysicalL2 d hs u)
  have h₂ := Complex.reCLM.coeFn_compLpL (physicalL2 d hs u.1)
  exact h₁.trans (ae_restrict_of_ae h₂)

theorem domainQuotientMap_eq_iff {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))
    (u v : realFourierSpace d hs) :
    domainQuotientMap hs D u = domainQuotientMap hs D v ↔
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict D),
        (physicalL2 d hs u.1 x).re = (physicalL2 d hs v.1 x).re := by
  have h : domainQuotientMap hs D u = domainQuotientMap hs D v ↔
      domainRestriction hs D u = domainRestriction hs D v := by
    change Submodule.Quotient.mk u = Submodule.Quotient.mk v ↔ _
    rw [Submodule.Quotient.eq]
    change domainRestriction hs D (u - v) = 0 ↔ _
    rw [map_sub, sub_eq_zero]
  rw [h, Lp.ext_iff]
  change ((domainRestriction hs D u : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict D]
    (domainRestriction hs D v : Space d → ℝ)) ↔ _
  constructor
  · intro h'
    filter_upwards [domainRestriction_ae hs D u, domainRestriction_ae hs D v, h'] with x hu hv hxy
    exact hu.symm.trans (hxy.trans hv)
  · intro h'
    filter_upwards [domainRestriction_ae hs D u, domainRestriction_ae hs D v, h'] with x hu hv hxy
    exact hu.trans (hxy.trans hv.symm)

theorem domainQuotientMap_norm_le_of_ae {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (u v : realFourierSpace d hs)
    (h : ∀ᵐ x ∂((volume : Measure (Space d)).restrict D),
      (physicalL2 d hs u.1 x).re = (physicalL2 d hs v.1 x).re) :
    ‖domainQuotientMap hs D u‖ ≤ ‖v‖ := by
  rw [(domainQuotientMap_eq_iff hs D u v).2 h]
  exact domainQuotientMap_norm_le hs D v

theorem exists_domainQuotientMap_norm_lt {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (u : realFourierSpace d hs) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : realFourierSpace d hs,
      (∀ᵐ x ∂((volume : Measure (Space d)).restrict D),
        (physicalL2 d hs u.1 x).re = (physicalL2 d hs v.1 x).re) ∧
      ‖v‖ < ‖domainQuotientMap hs D u‖ + ε := by
  obtain ⟨v, hv, hn⟩ := Submodule.Quotient.norm_mk_lt (domainQuotientMap hs D u) hε
  refine ⟨v, (domainQuotientMap_eq_iff hs D u v).1 ?_, hn⟩
  exact hv.symm

end Sandpile.Continuum

end

section

/-! # The domain Sobolev test space -/

open MeasureTheory LatticeProb.Sobolev
open scoped ENNReal

namespace Sandpile.Continuum

/-- The test functions mapped into the domain quotient. -/
noncomputable def domainTestMap {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    testFnSubmodule D →ₗ[ℝ] domainSobolev hs D :=
  (domainQuotientMap hs D).toLinearMap.comp (realWeightedFourierTestMap hs D)

theorem realPhysical_test_ae {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (φ : testFnSubmodule D) :
    (fun x => (physicalL2 d hs (realWeightedFourierTestMap hs D φ).1 x).re)
      =ᵐ[volume] φ.1 := by
  have h1 : Integrable (fun x => (φ.1 x : ℂ)) :=
    (φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1).ofReal
  have h2 : MemLp (fun x => (φ.1 x : ℂ)) 2 volume :=
    (φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1).ofReal
  change (fun x => (physicalL2 d hs (weightedFourierTestMap D s φ) x).re) =ᵐ[volume] φ.1
  rw [physicalL2_eq_toLp hs h1 h2 _ (weightedFourierTestMap_ae D s φ)]
  filter_upwards [h2.coeFn_toLp] with x hx
  rw [hx, Complex.ofReal_re]

theorem domainTestMap_injective {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (hD : IsOpen D) : Function.Injective (domainTestMap hs D) := by
  intro φ ψ h
  have hq : domainQuotientMap hs D (realWeightedFourierTestMap hs D φ) =
      domainQuotientMap hs D (realWeightedFourierTestMap hs D ψ) := h
  have hr := (domainQuotientMap_eq_iff hs D _ _).1 hq
  have ht : φ.1 =ᵐ[(volume : Measure (Space d)).restrict D] ψ.1 := by
    filter_upwards [hr, ae_restrict_of_ae (realPhysical_test_ae hs D φ),
      ae_restrict_of_ae (realPhysical_test_ae hs D ψ)] with x he hf hg
    exact hf.symm.trans (he.trans hg)
  have ha : φ.1 =ᵐ[(volume : Measure (Space d))] ψ.1 := by
    have hi := (ae_restrict_iff' hD.measurableSet).1 ht
    filter_upwards [hi] with x hx
    by_cases hxd : x ∈ D
    · exact hx hxd
    · rw [image_eq_zero_of_notMem_tsupport (fun hx => hxd (φ.property.2.2 hx)),
        image_eq_zero_of_notMem_tsupport (fun hx => hxd (ψ.property.2.2 hx))]
  apply Subtype.ext
  exact (φ.property.1.continuous.ae_eq_iff_eq volume ψ.property.1.continuous).1 ha

/-- The closure of the domain test functions in the quotient Sobolev space. -/
noncomputable def domainSobolevZero {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    Submodule ℝ (domainSobolev hs D) := (domainTestMap hs D).range.topologicalClosure

noncomputable instance domainSobolevZero_innerProductSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) : InnerProductSpace ℝ (domainSobolevZero hs D) :=
  Submodule.innerProductSpace (domainSobolevZero hs D)

instance domainSobolevZero_completeSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) : CompleteSpace (domainSobolevZero hs D) :=
  ((domainTestMap hs D).range.isClosed_topologicalClosure).completeSpace_coe

instance domainSobolevZero_secondCountable {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) : SecondCountableTopology (domainSobolevZero hs D) :=
  TopologicalSpace.Subtype.secondCountableTopology (domainSobolevZero hs D : Set (domainSobolev hs D))

/-- The test map with codomain restricted to the closed test space. -/
noncomputable def domainTestMapZero {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    testFnSubmodule D →ₗ[ℝ] domainSobolevZero hs D :=
  (domainTestMap hs D).codRestrict _ (fun φ =>
    (domainTestMap hs D).range.le_topologicalClosure ⟨φ, rfl⟩)

theorem domainTestMapZero_injective {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (hD : IsOpen D) : Function.Injective (domainTestMapZero hs D) := by
  intro φ ψ h
  apply domainTestMap_injective hs D hD
  exact congrArg Subtype.val h

theorem domainTestMapZero_denseRange {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) : DenseRange (domainTestMapZero hs D) := by
  let f := domainTestMap hs D
  have hd : DenseRange (Set.inclusion f.range.le_topologicalClosure) :=
    (denseRange_inclusion_iff f.range.le_topologicalClosure).2 (by
      rw [Submodule.topologicalClosure_coe])
  have h := hd.comp f.surjective_rangeRestrict.denseRange (continuous_inclusion _)
  exact h

end Sandpile.Continuum

end

section

/-! # The L² realization of the domain Sobolev restriction quotient -/

open MeasureTheory LatticeProb.Sobolev

namespace Sandpile.Continuum

/-- Realize a domain Sobolev class as a square-integrable function on the domain. -/
noncomputable def domainL2 {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    domainSobolev hs D →L[ℝ] Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
  (domainKernel hs D).liftQL (domainRestriction hs D) le_rfl

@[simp] theorem domainL2_quotientMap {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))
    (u : realFourierSpace d hs) :
    domainL2 hs D (domainQuotientMap hs D u) = domainRestriction hs D u := rfl

private theorem norm_domainRestriction_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) (u : realFourierSpace d hs) :
    ‖domainRestriction hs D u‖ ≤ ‖u‖ := by
  have hRe : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z)
  calc
    _ ≤ ‖realPhysicalL2 d hs u‖ := norm_Lp_toLp_restrict_le D _
    _ ≤ ‖Complex.reCLM‖ * ‖physicalL2 d hs u.1‖ := Complex.reCLM.norm_compLp_le _
    _ ≤ ‖physicalL2 d hs u.1‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hRe (norm_nonneg _)
    _ ≤ ‖u‖ := norm_physicalL2_le hs _

/-- The domain Sobolev norm at nonnegative order controls the domain L² norm. -/
theorem norm_domainL2_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))
    (u : domainSobolev hs D) : ‖domainL2 hs D u‖ ≤ ‖u‖ := by
  obtain ⟨w, rfl⟩ := (domainKernel hs D).mkQ_surjective u
  change ‖domainL2 hs D (domainQuotientMap hs D w)‖ ≤ ‖domainQuotientMap hs D w‖
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v, hv, hnorm⟩ := exists_domainQuotientMap_norm_lt hs D w hε
  calc
    _ = ‖domainRestriction hs D v‖ := by
      rw [(domainQuotientMap_eq_iff hs D w v).2 hv, domainL2_quotientMap]
    _ ≤ ‖v‖ := norm_domainRestriction_le hs D v
    _ ≤ _ := hnorm.le

/-- The physical representative of a test's domain class is the same test
almost everywhere on the domain. -/
theorem domainL2_test_ae {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d))
    (φ : testFnSubmodule D) :
    (domainL2 hs D (domainQuotientMap hs D (realWeightedFourierTestMap hs D φ)) :
      Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict D] φ.1 := by
  rw [domainL2_quotientMap]
  have h1 : Integrable (fun x => (φ.1 x : ℂ)) :=
    (φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1).ofReal
  have h2 : MemLp (fun x => (φ.1 x : ℂ)) 2 volume :=
    (φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1).ofReal
  have hp := physicalL2_eq_toLp hs h1 h2 _ (weightedFourierTestMap_ae D s φ)
  have hr := domainRestriction_ae hs D (realWeightedFourierTestMap hs D φ)
  change _ =ᵐ[(volume : Measure (Space d)).restrict D]
    (fun x => (physicalL2 d hs (weightedFourierTestMap D s φ) x).re) at hr
  rw [hp] at hr
  filter_upwards [hr, ae_restrict_of_ae h2.coeFn_toLp] with x hx hφ
  rw [hx, hφ]
  exact Complex.ofReal_re _

end Sandpile.Continuum

end
