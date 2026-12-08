module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! # Local boundary graph coordinates -/

section

/-! # Rigid normal-chart coordinates and their volume -/

open MeasureTheory WithLp

namespace Sandpile.Continuum

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A rigid Euclidean chart with product-measure horizontal and vertical coordinates. -/
noncomputable def rigidChart (P : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E) (c : E) : X × ℝ ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 _).trans (P.toMeasurableEquiv.trans (MeasurableEquiv.addRight c))

theorem rigidChart_apply (P : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E) (c : E) (q : X × ℝ) :
    rigidChart P c q = P (toLp 2 q) + c := rfl

theorem measurePreserving_rigidChart [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (P : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E) (c : E) :
    MeasurePreserving (rigidChart P c) ((volume : Measure X).prod volume) volume :=
  (WithLp.volume_preserving_toLp X ℝ).trans
    (P.measurePreserving.trans (measurePreserving_add_right volume c))

theorem rigidChart_vertical (P : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E) (c : E)
    (a : X) (x z : ℝ) :
    rigidChart P c (a, x - z) = rigidChart P c (a, x) - z • P (toLp 2 (0, 1)) := by
  have h : toLp 2 (a, x - z) = toLp 2 (a, x) - z • (toLp 2 (0, 1) : WithLp 2 (X × ℝ)) := by
    change toLp 2 (a, x - z) = toLp 2 ((a, x) - z • ((0, 1) : X × ℝ))
    simp
  simp only [rigidChart_apply, h, map_sub, map_smul]
  abel

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem norm_rigidChart_direction (P : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E) :
    ‖P (toLp 2 (0, 1))‖ = 1 := by
  rw [P.norm_map, WithLp.prod_norm_eq_of_L2]
  simp

theorem dist_fst_le_dist_rigidChart (P : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E) (c : E)
    (q r : X × ℝ) : dist q.1 r.1 ≤ dist (rigidChart P c q) (rigidChart P c r) := by
  simpa only [rigidChart_apply, dist_add_right, P.dist_map, WithLp.toLp_fst] using
    WithLp.dist_fst_le (toLp 2 q) (toLp 2 r)

theorem dist_snd_le_dist_rigidChart (P : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E) (c : E)
    (q r : X × ℝ) : dist q.2 r.2 ≤ dist (rigidChart P c q) (rigidChart P c r) := by
  simpa only [rigidChart_apply, dist_add_right, P.dist_map, WithLp.toLp_snd] using
    WithLp.dist_snd_le (toLp 2 q) (toLp 2 r)

end Sandpile.Continuum

end

section

/-! # Boundary distance in a small Lipschitz graph chart -/

open Set Metric WithLp
open scoped NNReal

namespace Sandpile.Continuum

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A local graph description of a domain in rigid coordinates about a boundary point. -/
structure LocalBoundaryGraph (X : Type*) (E : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : Set E) (c : E) where
  coordinates : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E
  radius : ℝ
  radius_pos : 0 < radius
  height : X → ℝ
  height_zero : height 0 = 0
  slope : ℝ≥0
  lipschitz : LipschitzOnWith slope height (ball 0 radius)
  interior : ∀ a ∈ ball 0 radius, ∀ y ∈ Ioo (-radius) radius,
    rigidChart coordinates c (a, y) ∈ D ↔ height a < y

namespace LocalBoundaryGraph

variable {D : Set E} {c : E} (G : LocalBoundaryGraph X E D c)

/-- A shrunken base keeps the graph well inside the original chart. -/
noncomputable def stripRadius : ℝ := G.radius / (4 * (1 + G.slope))

theorem stripRadius_pos : 0 < G.stripRadius := by
  exact div_pos G.radius_pos (by positivity)

theorem stripRadius_le : G.stripRadius ≤ G.radius / 4 := by
  have hR : 0 ≤ G.radius := G.radius_pos.le
  unfold stripRadius
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_nonneg hR G.slope.coe_nonneg]

private theorem abs_height_le {a : X} (ha : a ∈ ball 0 G.stripRadius) :
    |G.height a| ≤ G.radius / 4 := by
  have hA := (mem_ball.mp ha).le
  have hA' : a ∈ ball 0 G.radius :=
    mem_ball.mpr ((mem_ball.mp ha).trans_le (G.stripRadius_le.trans (by linarith [G.radius_pos])))
  have hzero : (0 : X) ∈ ball 0 G.radius := mem_ball_self G.radius_pos
  have hlip := G.lipschitz.dist_le_mul a hA' 0 hzero
  rw [G.height_zero, Real.dist_eq, sub_zero] at hlip
  refine hlip.trans ((mul_le_mul_of_nonneg_left hA G.slope.coe_nonneg).trans ?_)
  calc
    (G.slope : ℝ) * G.stripRadius ≤ (1 + (G.slope : ℝ)) * G.stripRadius := by
      exact mul_le_mul_of_nonneg_right (by linarith) G.stripRadius_pos.le
    _ = G.radius / 4 := by
      unfold stripRadius
      field_simp

/-- A small graph strip is inside D, and the height above the graph is bounded
by a fixed multiple of the ambient distance to the entire complement. -/
theorem strip_mem_and_height_le_infDist (hne : Dᶜ.Nonempty)
    {a : X} (ha : a ∈ ball 0 G.stripRadius) {t : ℝ} (ht : t ∈ Ioo 0 (G.radius / 4)) :
    let p := rigidChart G.coordinates c (a, G.height a + t)
    p ∈ D ∧ t / (1 + (G.slope : ℝ)) ≤ infDist p Dᶜ := by
  dsimp only
  set p := rigidChart G.coordinates c (a, G.height a + t) with hp
  have hA : a ∈ ball 0 G.radius :=
    mem_ball.mpr ((mem_ball.mp ha).trans_le (G.stripRadius_le.trans (by linarith [G.radius_pos])))
  have hb := abs_le.mp (G.abs_height_le ha)
  have hy : G.height a + t ∈ Ioo (-G.radius) G.radius :=
    ⟨by linarith [G.radius_pos, ht.1, hb.1], by linarith [G.radius_pos, ht.2, hb.2]⟩
  refine ⟨(G.interior a hA _ hy).2 (by linarith [ht.1]), (le_infDist hne).2 ?_⟩
  intro q hq
  apply (div_le_iff₀ (show 0 < 1 + (G.slope : ℝ) by positivity)).2
  by_cases hnear : dist p q < G.radius / 2
  · obtain ⟨⟨a', y'⟩, rfl⟩ := (rigidChart G.coordinates c).surjective q
    have ha' := dist_fst_le_dist_rigidChart G.coordinates c (a, G.height a + t) (a', y')
    have hy' := dist_snd_le_dist_rigidChart G.coordinates c (a, G.height a + t) (a', y')
    change dist a a' ≤ dist p _ at ha'
    change dist (G.height a + t) y' ≤ dist p _ at hy'
    have ha'0 : a' ∈ ball 0 G.radius := by
      apply mem_ball.mpr
      have htri := dist_triangle a' a 0
      rw [dist_comm a' a] at htri
      linarith [G.stripRadius_le, mem_ball.mp ha, G.radius_pos]
    have hy'0 : y' ∈ Ioo (-G.radius) G.radius := by
      rw [Real.dist_eq] at hy'
      have hlo := (abs_le.mp hy').1
      have hhi := (abs_le.mp hy').2
      exact ⟨by linarith [G.radius_pos, ht.1, hb.1], by linarith [ht.2, hb.2]⟩
    have hbelow : y' ≤ G.height a' := le_of_not_gt fun h =>
      hq ((G.interior a' ha'0 y' hy'0).2 h)
    have hb' := G.lipschitz.dist_le_mul a' ha'0 a hA
    rw [Real.dist_eq, dist_comm a' a] at hb'
    have hdiff := (le_abs_self (G.height a' - G.height a)).trans
      (hb'.trans (mul_le_mul_of_nonneg_left ha' G.slope.coe_nonneg))
    rw [Real.dist_eq] at hy'
    linarith [(le_abs_self _).trans hy']
  · have hdist : G.radius / 2 ≤ dist p q := le_of_not_gt hnear
    nlinarith [ht.2, G.radius_pos, mul_nonneg (dist_nonneg (x := p) (y := q)) G.slope.coe_nonneg]

/-- The graph point at the base of the strip belongs to the complement. -/
theorem graphPoint_mem_compl {a : X} (ha : a ∈ ball 0 G.stripRadius) :
    rigidChart G.coordinates c (a, G.height a) ∈ Dᶜ := by
  have hr : G.stripRadius ≤ G.radius := G.stripRadius_le.trans (by linarith [G.radius_pos])
  have haR : a ∈ ball 0 G.radius := mem_ball.mpr ((mem_ball.mp ha).trans_le hr)
  have hy : G.height a ∈ Ioo (-G.radius) G.radius := by
    apply abs_lt.mp
    exact (G.abs_height_le ha).trans_lt (by linarith [G.radius_pos])
  intro h
  exact (lt_irrefl _) ((G.interior a haR (G.height a) hy).1 h)

end LocalBoundaryGraph

end Sandpile.Continuum

end

section

/-! # Graph strips cover an interior neighbourhood of each boundary point -/

open Set Metric

namespace Sandpile.Continuum.LocalBoundaryGraph

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D : Set E} {c : E}

/-- Every interior point sufficiently near the chart centre lies in the
shrunken graph strip, with exactly its vertical graph height as the parameter. -/
theorem exists_neighbourhood_subset_strip (G : LocalBoundaryGraph X E D c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ D ∩ ball c ρ,
      ∃ a ∈ ball 0 G.stripRadius, ∃ t ∈ Ioo 0 (G.radius / 4),
        p = rigidChart G.coordinates c (a, G.height a + t) := by
  refine ⟨G.stripRadius, G.stripRadius_pos, ?_⟩
  intro p hp
  obtain ⟨⟨a, y⟩, rfl⟩ := (rigidChart G.coordinates c).surjective p
  have hc : rigidChart G.coordinates c ((0, 0) : X × ℝ) = c := by
    rw [rigidChart_apply]
    change G.coordinates 0 + c = c
    simp
  have hd := mem_ball.mp hp.2
  have ha' := dist_fst_le_dist_rigidChart G.coordinates c (a, y) (0, 0)
  have hy' := dist_snd_le_dist_rigidChart G.coordinates c (a, y) (0, 0)
  rw [hc] at ha' hy'
  have ha0 : dist a 0 ≤ dist (rigidChart G.coordinates c (a, y)) c := ha'
  have hy0 : |y| ≤ dist (rigidChart G.coordinates c (a, y)) c := by
    simpa [Real.dist_eq] using hy'
  have ha : a ∈ ball 0 G.stripRadius := mem_ball.mpr (ha0.trans_lt hd)
  have hr : G.stripRadius ≤ G.radius := G.stripRadius_le.trans (by linarith [G.radius_pos])
  have haR : a ∈ ball 0 G.radius := mem_ball.mpr ((mem_ball.mp ha).trans_le hr)
  have hyR : y ∈ Ioo (-G.radius) G.radius := by
    have habs := (abs_lt.mp (hy0.trans_lt (hd.trans_le hr)))
    exact habs
  have hpos : 0 < y - G.height a := sub_pos.mpr ((G.interior a haR y hyR).1 hp.1)
  have hLip := G.lipschitz.dist_le_mul a haR 0 (mem_ball_self G.radius_pos)
  rw [G.height_zero, Real.dist_eq, sub_zero] at hLip
  have hupper : y - G.height a < G.radius / 4 := by
    calc
      _ ≤ |y| + |G.height a| := by linarith [le_abs_self y, neg_le_abs (G.height a)]
      _ ≤ (1 + (G.slope : ℝ)) * dist (rigidChart G.coordinates c (a, y)) c := by
        have h := hLip.trans (mul_le_mul_of_nonneg_left ha0 G.slope.coe_nonneg)
        linarith
      _ < (1 + (G.slope : ℝ)) * G.stripRadius := mul_lt_mul_of_pos_left hd (by positivity)
      _ = _ := by
        unfold stripRadius
        field_simp
  refine ⟨a, ha, y - G.height a, ⟨hpos, hupper⟩, ?_⟩
  congr 2
  ring

end Sandpile.Continuum.LocalBoundaryGraph

end

section

/-! # Finite boundary collars and the compact interior remainder -/

open Set Metric

namespace Sandpile.Continuum

/-- An open cover of a bounded domain's boundary has a finite subcover, and
the part of the domain outside those neighbourhoods has a uniform positive
distance to the complement. -/
theorem exists_finite_boundary_cover_with_separation
    {E ι : Type*} [MetricSpace E] [ProperSpace E] {D : Set E}
    (hD : IsOpen D) (hbounded : Bornology.IsBounded D) (hne : Dᶜ.Nonempty)
    (V : ι → Set E) (hVo : ∀ i, IsOpen (V i)) (hcover : frontier D ⊆ ⋃ i, V i) :
    ∃ I : Finset ι, frontier D ⊆ (⋃ i ∈ I, V i) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ D, x ∉ (⋃ i ∈ I, V i) → ε ≤ infDist x Dᶜ := by
  classical
  have hcompact := hbounded.isCompact_closure
  have hbcompact := hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨I, hI⟩ := hbcompact.elim_finite_subcover V hVo hcover
  let U := ⋃ i ∈ I, V i
  have hU : IsOpen U := isOpen_biUnion (fun i _ => hVo i)
  let K := closure D \ U
  have hKcompact : IsCompact K := hcompact.diff hU
  have hKD : K ⊆ D := by
    intro x hx
    have hxf : x ∉ frontier D := fun h => hx.2 (hI h)
    have hxi : x ∈ closure D \ frontier D := ⟨hx.1, hxf⟩
    rwa [closure_sdiff_frontier, hD.interior_eq] at hxi
  refine ⟨I, hI, ?_⟩
  by_cases hK : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hKcompact.exists_isMinOn hK
      (continuous_infDist_pt Dᶜ).continuousOn
    have hpos : 0 < infDist x₀ Dᶜ := (hD.isClosed_compl.notMem_iff_infDist_pos hne).1
      (by simpa using hKD hx₀)
    refine ⟨infDist x₀ Dᶜ, hpos, ?_⟩
    intro x hx hxU
    exact isMinOn_iff.mp hmin x ⟨subset_closure hx, hxU⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx hxU
    exact (hK ⟨x, subset_closure hx, hxU⟩).elim

end Sandpile.Continuum

end

section

/-! # Smooth boundary graphs supply the local Lipschitz charts -/

open Set Metric
open scoped ContDiff

namespace Sandpile.Continuum

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A local smooth graph boundary in a rigid coordinate system. -/
structure SmoothBoundaryGraph (X : Type*) (E : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : Set E) (c : E) where
  coordinates : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E
  radius : ℝ
  radius_pos : 0 < radius
  height : X → ℝ
  height_zero : height 0 = 0
  smooth : ContDiffAt ℝ ∞ height 0
  interior : ∀ a ∈ ball 0 radius, ∀ y ∈ Ioo (-radius) radius,
    rigidChart coordinates c (a, y) ∈ D ↔ height a < y

/-- Shrinking a smooth chart gives a Lipschitz graph on the resulting base. -/
theorem SmoothBoundaryGraph.nonempty_localBoundaryGraph {D : Set E} {c : E}
    (G : SmoothBoundaryGraph X E D c) : Nonempty (LocalBoundaryGraph X E D c) := by
  have h1 : ContDiffAt ℝ 1 G.height 0 := G.smooth.of_le (by norm_num)
  obtain ⟨K, A, hA, hK⟩ := h1.exists_lipschitzOnWith
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hA
  let ρ := min G.radius ε
  have hρ : 0 < ρ := lt_min G.radius_pos hε
  refine ⟨⟨G.coordinates, ρ, hρ, G.height, G.height_zero, K,
    hK.mono ((ball_subset_ball (min_le_right _ _)).trans hsub), ?_⟩⟩
  intro a ha y hy
  have hρR : ρ ≤ G.radius := min_le_left _ _
  exact G.interior a (ball_subset_ball hρR ha) y
    ⟨(neg_le_neg hρR).trans_lt hy.1, hy.2.trans_le hρR⟩

end Sandpile.Continuum

end
