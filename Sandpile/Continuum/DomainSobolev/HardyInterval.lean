module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Fractional Hardy estimates on intervals -/

section

/-! # Finishing the one-dimensional fractional boundary estimate -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- Away from the endpoint, the weighted integral is bounded by the
unweighted integral with an explicit finite constant. -/
theorem lintegral_boundaryWeight_le_split (g : ℝ → ℝ) {θ r L : ℝ}
    (hθ : 0 ≤ θ) (hr : 0 < r) (hrL : r ≤ L) :
    (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) ≤
      (∫⁻ x in Ioo 0 r, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) +
        ENNReal.ofReal (r ^ (-2 * θ)) * ∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))
  let G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g x ^ 2)
  have hU : Ioo 0 L = Ioo 0 r ∪ Ico r L := by
    ext x
    constructor
    · rintro ⟨hx, hxl⟩
      by_cases hxr : x < r
      · exact Or.inl ⟨hx, hxr⟩
      · exact Or.inr ⟨le_of_not_gt hxr, hxl⟩
    · rintro (⟨hx, hxr⟩ | ⟨hrx, hxl⟩)
      · exact ⟨hx, hxr.trans_le hrL⟩
      · exact ⟨hr.trans_le hrx, hxl⟩
  have hsub : Ico r L ⊆ Ioo 0 L :=
    fun _ hx => ⟨hr.trans_le hx.1, hx.2⟩
  have htail : (∫⁻ x in Ico r L, f x) ≤
      ENNReal.ofReal (r ^ (-2 * θ)) * ∫⁻ x in Ioo 0 L, G x := by
    calc
      _ ≤ ∫⁻ x in Ico r L, ENNReal.ofReal (r ^ (-2 * θ)) * G x := by
        apply setLIntegral_mono' measurableSet_Ico
        intro x hx
        unfold f G
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_comm (r ^ _)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr hx.1 (by linarith)) (sq_nonneg _))
      _ = ENNReal.ofReal (r ^ (-2 * θ)) * ∫⁻ x in Ico r L, G x :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right (lintegral_mono_set hsub) _
  change (∫⁻ x in Ioo 0 L, f x) ≤ (∫⁻ x in Ioo 0 r, f x) + _
  calc
    _ = ∫⁻ x in Ioo 0 r ∪ Ico r L, f x := by rw [← hU]
    _ ≤ (∫⁻ x in Ioo 0 r, f x) + ∫⁻ x in Ico r L, f x := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add_right htail _

/-- Absorb the half of the full weighted integral, keeping the other two
integrals extended-real-valued. -/
theorem le_of_half_weighted_bound {M I Inear K J B W : ℝ≥0∞}
    (hM : M ≠ 0) (hMfin : M ≠ ∞) (hIfin : I ≠ ∞)
    (hsplit : I ≤ Inear + B * W)
    (havg : M * Inear ≤ K * J + (M / 2) * I) :
    I ≤ ((K + M * B) / (M / 2)) * (J + W) := by
  let m := M / 2
  have hm0 : m ≠ 0 := (ENNReal.div_pos hM ENNReal.ofNat_ne_top).ne'
  have hmfin : m ≠ ∞ := ENNReal.div_ne_top hMfin (by norm_num)
  have hm : m + m = M := by
    rw [← two_mul]
    exact ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top
  have hb : m * I + m * I ≤ (K * J + (M * B) * W) + m * I := calc
    _ = M * I := by rw [← add_mul, hm]
    _ ≤ M * (Inear + B * W) := mul_le_mul_right hsplit _
    _ = M * Inear + (M * B) * W := by rw [mul_add, mul_assoc]
    _ ≤ (K * J + m * I) + (M * B) * W := add_le_add_left havg _
    _ = _ := by ac_rfl
  have hc := ENNReal.le_of_add_le_add_right (by finiteness : m * I ≠ ∞) hb
  apply (ENNReal.mul_le_mul_iff_right hm0 hmfin).mp
  change m * I ≤ m * (((K + M * B) / m) * (J + W))
  rw [← mul_assoc, ENNReal.mul_div_cancel hm0 hmfin, mul_add]
  exact hc.trans (add_le_add (mul_le_mul_left (le_add_right le_rfl) _)
    (mul_le_mul_left (le_add_left le_rfl) _))

end Sandpile.Continuum

end

section

/-! # Dilation of the weighted boundary integral -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- Dilating the sample location rescales the boundary weight by the exact
one-dimensional power. -/
theorem lintegral_boundaryWeight_dilation {g : ℝ → ℝ} (hg : Measurable g)
    (θ L : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g (a * x) ^ 2 * x ^ (-2 * θ))) =
      ENNReal.ofReal (a ^ (2 * θ - 1)) *
        ∫⁻ y in Ioo 0 (a * L), ENNReal.ofReal (g y ^ 2 * y ^ (-2 * θ)) := by
  let F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (g y ^ 2 * y ^ (-2 * θ))
  let m : ℝ → ℝ := fun x => a * x
  have hm : Measurable m := measurable_const.mul measurable_id
  have hF : Measurable F := by
    unfold F
    fun_prop
  have hpre : m ⁻¹' Ioo 0 (a * L) = Ioo 0 L := by
    ext x
    change (0 < a * x ∧ a * x < a * L) ↔ (0 < x ∧ x < L)
    simp only [mul_pos_iff_of_pos_left ha, mul_lt_mul_iff_right₀ ha]
  have hmap : Measure.map m volume = ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
    change Measure.map (a • ·) volume = _
    rw [Measure.map_addHaar_smul volume ha.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr ha)]
  have hscale : ENNReal.ofReal (a ^ (2 * θ)) * ENNReal.ofReal a⁻¹ =
      ENNReal.ofReal (a ^ (2 * θ - 1)) := by
    have hn : a⁻¹ = a ^ (-1 : ℝ) := by rw [Real.rpow_neg ha.le, Real.rpow_one]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), hn, ← Real.rpow_add ha]
    rfl
  change _ = ENNReal.ofReal (a ^ (2 * θ - 1)) * ∫⁻ y in Ioo 0 (a * L), F y
  calc
    _ = ∫⁻ x in Ioo 0 L, ENNReal.ofReal (a ^ (2 * θ)) * F (m x) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change ENNReal.ofReal (g (a * x) ^ 2 * x ^ (-2 * θ)) =
        ENNReal.ofReal (a ^ (2 * θ)) * ENNReal.ofReal
          (g (a * x) ^ 2 * (a * x) ^ (-2 * θ))
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), Real.mul_rpow ha.le hx.1.le]
      have hc : a ^ (2 * θ) * a ^ (-2 * θ) = 1 := by
        rw [← Real.rpow_add ha]
        have hz : 2 * θ + -2 * θ = 0 := by ring
        rw [hz, Real.rpow_zero]
      congr 1
      calc
        _ = (a ^ (2 * θ) * a ^ (-2 * θ)) * (g (a * x) ^ 2 * x ^ (-2 * θ)) := by
          rw [hc, one_mul]
        _ = _ := by ring
    _ = ENNReal.ofReal (a ^ (2 * θ)) * ∫⁻ x in Ioo 0 L, F (m x) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (a ^ (2 * θ)) * ∫⁻ y in Ioo 0 (a * L), F y ∂Measure.map m volume := by
      rw [setLIntegral_map measurableSet_Ioo hF hm, hpre]
    _ = _ := by
      rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hscale]

end Sandpile.Continuum

end

section

/-! # The difference term in the dilation proof of fractional Hardy -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- Averaging dilation differences at a fixed positive point is controlled by
the corresponding slice of the fractional difference seminorm. -/
theorem lintegral_dilationDifference_le_fractionalSlice {g : ℝ → ℝ}
    (hg : Measurable g) {θ x A B L : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (hA : 0 ≤ A) (hAB : A < B) (hBL : B * x ≤ L) :
    ENNReal.ofReal (x ^ (-2 * θ)) *
      (∫⁻ a in Ioo A B, ENNReal.ofReal ((g x - g (a * x)) ^ 2)) ≤
      ENNReal.ofReal ((1 + B) ^ (1 + 2 * θ)) *
        ∫⁻ y in Ioo 0 L, ENNReal.ofReal ((g x - g y) ^ 2 * |x - y| ^ (-1 - 2 * θ)) := by
  let p := 1 + 2 * θ
  let F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((g x - g y) ^ 2)
  let m : ℝ → ℝ := fun a => x * a
  let S := Ioo (A * x) (B * x)
  let G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((g x - g y) ^ 2 * |x - y| ^ (-p))
  have hm : Measurable m := measurable_const.mul measurable_id
  have hF : Measurable F := by unfold F; fun_prop
  have hpre : m ⁻¹' S = Ioo A B := by
    ext a
    change (A * x < x * a ∧ x * a < B * x) ↔ (A < a ∧ a < B)
    rw [mul_comm A x, mul_comm B x, mul_lt_mul_iff_right₀ hx, mul_lt_mul_iff_right₀ hx]
  have hmap : Measure.map m volume = ENNReal.ofReal x⁻¹ • (volume : Measure ℝ) := by
    change Measure.map (x • ·) volume = _
    rw [Measure.map_addHaar_smul volume hx.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hx)]
  have hshift : (∫⁻ a in Ioo A B, ENNReal.ofReal ((g x - g (a * x)) ^ 2)) =
      ENNReal.ofReal x⁻¹ * ∫⁻ y in S, F y := by
    simp_rw [mul_comm _ x]
    change (∫⁻ a in Ioo A B, F (m a)) = _
    rw [← hpre, ← setLIntegral_map measurableSet_Ioo hF hm, hmap,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hweights : ENNReal.ofReal (x ^ (-2 * θ)) * ENNReal.ofReal x⁻¹ =
      ENNReal.ofReal (x ^ (-p)) := by
    have he : x⁻¹ = x ^ (-1 : ℝ) := by rw [Real.rpow_neg hx.le, Real.rpow_one]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), he, ← Real.rpow_add hx]
    congr 2
    dsimp [p]
    ring
  have hk : 0 < 1 + B := by linarith
  have hsub : S ⊆ Ioo 0 L := by
    rintro y ⟨hlo, hhi⟩
    exact ⟨(mul_nonneg hA hx.le).trans_lt hlo, hhi.trans_le hBL⟩
  have hpoint (y : ℝ) (hy : y ∈ S) :
      ENNReal.ofReal (x ^ (-p)) * F y ≤ ENNReal.ofReal ((1 + B) ^ p) * G y := by
    by_cases hxy : x = y
    · subst y
      simp [F, G]
    have habs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hby : |x - y| ≤ (1 + B) * x := calc
      _ ≤ |x| + |y| := abs_sub _ _
      _ = x + y := by rw [abs_of_pos hx, abs_of_pos (hsub hy).1]
      _ ≤ _ := by nlinarith [hy.2.le]
    have hpow := Real.rpow_le_rpow_of_nonpos habs hby (show -p ≤ 0 by dsimp [p]; linarith)
    rw [Real.mul_rpow hk.le hx.le] at hpow
    have hpow' := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hk.le p)
    rw [← mul_assoc, ← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero, one_mul] at hpow'
    unfold F G
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (g x - g y) ^ 2 * x ^ (-p) := by ring
      _ ≤ (g x - g y) ^ 2 * ((1 + B) ^ p * |x - y| ^ (-p)) :=
        mul_le_mul_of_nonneg_left hpow' (sq_nonneg _)
      _ = _ := by ring
  rw [show -1 - 2 * θ = -p by dsimp [p]; ring]
  change _ ≤ ENNReal.ofReal ((1 + B) ^ p) * ∫⁻ y in Ioo 0 L, G y
  rw [hshift, ← mul_assoc, hweights, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ y in S, ENNReal.ofReal ((1 + B) ^ p) * G y :=
      setLIntegral_mono' measurableSet_Ioo hpoint
    _ = ENNReal.ofReal ((1 + B) ^ p) * ∫⁻ y in S, G y :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hsub) _

end Sandpile.Continuum

end

section

/-! # Contracting dilation intervals for the fractional boundary bound -/

open Set

namespace Sandpile.Continuum

/-- Away from the critical order, an interval of positive dilation factors
makes the weighted dilation coefficient at most one quarter. -/
theorem exists_hardy_dilation_interval {θ L : ℝ} (hθ : 2 * θ ≠ 1) (hL : 0 < L) :
    ∃ A B r : ℝ, 0 < A ∧ A < B ∧ 0 < r ∧ r ≤ L ∧ B * r ≤ L ∧
      ∀ a ∈ Ioo A B, a ^ (2 * θ - 1) ≤ 1 / 4 := by
  let p := 2 * θ - 1
  have hp : p ≠ 0 := sub_ne_zero.mpr hθ
  have hscale : ∃ A B : ℝ, 0 < A ∧ A < B ∧ ∀ a ∈ Ioo A B, a ^ p ≤ 1 / 4 := by
    rcases lt_or_gt_of_ne hp with hp' | hp'
    · let A : ℝ := 4 ^ (-p)⁻¹
      have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
      have hAp : A ^ p = 1 / 4 := by
        dsimp [A]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have he : (-p)⁻¹ * p = -1 := by field_simp
        rw [he, Real.rpow_neg_one]
        norm_num
      refine ⟨A, 2 * A, hA, by linarith, ?_⟩
      intro a ha
      rw [← hAp]
      exact Real.rpow_le_rpow_of_nonpos hA ha.1.le hp'.le
    · let B : ℝ := (1 / 4) ^ p⁻¹
      have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
      have hBp : B ^ p = 1 / 4 := by
        dsimp [B]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
          inv_mul_cancel₀ hp, Real.rpow_one]
      refine ⟨B / 2, B, by linarith, by linarith, ?_⟩
      intro a ha
      rw [← hBp]
      exact Real.rpow_le_rpow (lt_trans (by linarith) ha.1).le ha.2.le hp'.le
  obtain ⟨A, B, hA, hAB, hq⟩ := hscale
  let r := L / max 1 B
  have hden : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A, B, r, hA, hAB, div_pos hL hden, div_le_self hL.le (le_max_left _ _), ?_, hq⟩
  dsimp [r]
  rw [← mul_div_assoc, div_le_iff₀ hden]
  simpa only [mul_comm L (max 1 B)] using mul_le_mul_of_nonneg_right (le_max_right 1 B) hL.le

end Sandpile.Continuum

end

section

/-! # Averaging the boundary dilation estimate -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- The averaged dilation inequality for the weighted boundary integral. -/
theorem lintegral_boundaryWeight_average {g : ℝ → ℝ} (hg : Measurable g)
    {θ r L A B : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hrL : r ≤ L)
    (hA : 0 < A) (hAB : A < B) (hBr : B * r ≤ L)
    (hcontract : ∀ a ∈ Ioo A B, a ^ (2 * θ - 1) ≤ 1 / 4) :
    volume (Ioo A B) * (∫⁻ x in Ioo 0 r, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) ≤
      2 * ENNReal.ofReal ((1 + B) ^ (1 + 2 * θ)) *
        (∫⁻ x in Ioo 0 L, ∫⁻ y in Ioo 0 L,
          ENNReal.ofReal ((g x - g y) ^ 2 * |x - y| ^ (-1 - 2 * θ))) +
      (volume (Ioo A B) / 2) *
        (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) := by
  let W : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))
  let D : ℝ → ℝ → ℝ≥0∞ := fun a x =>
    ENNReal.ofReal ((g x - g (a * x)) ^ 2 * x ^ (-2 * θ))
  let T : ℝ → ℝ → ℝ≥0∞ := fun a x =>
    ENNReal.ofReal (g (a * x) ^ 2 * x ^ (-2 * θ))
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal ((g x - g y) ^ 2 * |x - y| ^ (-1 - 2 * θ))
  let C : ℝ≥0∞ := ENNReal.ofReal ((1 + B) ^ (1 + 2 * θ))
  have hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2) := by
    dsimp [D]; fun_prop
  have hpoint (a x : ℝ) (hx : x ∈ Ioo 0 r) : W x ≤ 2 * D a x + 2 * T a x := by
    have hp : g x ^ 2 ≤ 2 * (g x - g (a * x)) ^ 2 + 2 * g (a * x) ^ 2 := by
      nlinarith [sq_nonneg (g x - 2 * g (a * x))]
    have hw : 0 ≤ x ^ (-2 * θ) := Real.rpow_nonneg hx.1.le _
    have hp' := mul_le_mul_of_nonneg_right hp hw
    dsimp [W, D, T]
    have he : (2 * (g x - g (a * x)) ^ 2 + 2 * g (a * x) ^ 2) * x ^ (-2 * θ) =
        2 * ((g x - g (a * x)) ^ 2 * x ^ (-2 * θ)) +
          2 * (g (a * x) ^ 2 * x ^ (-2 * θ)) := by ring
    rw [he] at hp'
    have hn : 0 ≤ 2 * ((g x - g (a * x)) ^ 2 * x ^ (-2 * θ)) := by positivity
    have hm : 0 ≤ 2 * (g (a * x) ^ 2 * x ^ (-2 * θ)) := by positivity
    calc
      _ ≤ ENNReal.ofReal (2 * ((g x - g (a * x)) ^ 2 * x ^ (-2 * θ)) +
          2 * (g (a * x) ^ 2 * x ^ (-2 * θ))) := ENNReal.ofReal_le_ofReal hp'
      _ = _ := by rw [ENNReal.ofReal_add hn hm, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hdiff : (∫⁻ a in Ioo A B, ∫⁻ x in Ioo 0 r, D a x) ≤
      C * ∫⁻ x in Ioo 0 L, ∫⁻ y in Ioo 0 L, K x y := by
    rw [lintegral_lintegral_swap hD.aemeasurable]
    calc
      _ ≤ ∫⁻ x in Ioo 0 r, C * ∫⁻ y in Ioo 0 L, K x y := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro x hx
        have hBx : B * x ≤ L := by
          have hB : 0 ≤ B := (hA.trans hAB).le
          exact (mul_le_mul_of_nonneg_left hx.2.le hB).trans hBr
        have hs := lintegral_dilationDifference_le_fractionalSlice hg hθ hx.1 hA.le hAB hBx
        have he : (∫⁻ a in Ioo A B, D a x) =
            ENNReal.ofReal (x ^ (-2 * θ)) *
              ∫⁻ a in Ioo A B, ENNReal.ofReal ((g x - g (a * x)) ^ 2) := by
          calc
            _ = ∫⁻ a in Ioo A B, ENNReal.ofReal (x ^ (-2 * θ)) *
                ENNReal.ofReal ((g x - g (a * x)) ^ 2) := by
              apply lintegral_congr
              intro a
              dsimp [D]
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.1.le _), mul_comm]
            _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        rw [he]
        exact hs
      _ = C * (∫⁻ x in Ioo 0 r, ∫⁻ y in Ioo 0 L, K x y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right hrL)) _
  have hdilate (a : ℝ) (ha : a ∈ Ioo A B) :
      (∫⁻ x in Ioo 0 r, T a x) ≤ (1 / 4 : ℝ≥0∞) * ∫⁻ x in Ioo 0 L, W x := by
    have ha0 : 0 < a := hA.trans ha.1
    have har : a * r ≤ L := (mul_le_mul_of_nonneg_right ha.2.le hr.le).trans hBr
    rw [show (∫⁻ x in Ioo 0 r, T a x) =
      ENNReal.ofReal (a ^ (2 * θ - 1)) * ∫⁻ x in Ioo 0 (a * r), W x from
        lintegral_boundaryWeight_dilation hg θ r ha0]
    exact mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal (hcontract a ha))
      (lintegral_mono_set (Ioo_subset_Ioo_right har))
  have hsecond : (∫⁻ a in Ioo A B, ∫⁻ x in Ioo 0 r, T a x) ≤
      volume (Ioo A B) * ((1 / 4 : ℝ≥0∞) * ∫⁻ x in Ioo 0 L, W x) := by
    calc
      _ ≤ ∫⁻ _a in Ioo A B, (1 / 4 : ℝ≥0∞) * ∫⁻ x in Ioo 0 L, W x :=
        setLIntegral_mono' measurableSet_Ioo hdilate
      _ = _ := by rw [setLIntegral_const, mul_comm]
  have hmain : volume (Ioo A B) * (∫⁻ x in Ioo 0 r, W x) ≤
      2 * (∫⁻ a in Ioo A B, ∫⁻ x in Ioo 0 r, D a x) +
        2 * (∫⁻ a in Ioo A B, ∫⁻ x in Ioo 0 r, T a x) := by
    calc
      _ = ∫⁻ _a in Ioo A B, ∫⁻ x in Ioo 0 r, W x := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ a in Ioo A B, ∫⁻ x in Ioo 0 r, (2 * D a x + 2 * T a x) := by
        apply lintegral_mono
        intro a
        exact setLIntegral_mono' measurableSet_Ioo (hpoint a)
      _ = ∫⁻ a in Ioo A B, (2 * ∫⁻ x in Ioo 0 r, D a x) +
          (2 * ∫⁻ x in Ioo 0 r, T a x) := by
        apply lintegral_congr
        intro a
        have hd : Measurable (D a) := hD.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_add_left (show Measurable (fun x => (2 : ℝ≥0∞) * D a x) from measurable_const.mul hd),
          lintegral_const_mul' 2 _ (by simp), lintegral_const_mul' 2 _ (by simp)]
      _ = _ := by
        rw [lintegral_add_left ((hD.lintegral_prod_right' (ν := volume.restrict (Ioo 0 r))).const_mul 2),
          lintegral_const_mul' 2 _ (by simp), lintegral_const_mul' 2 _ (by simp)]
  calc
    _ ≤ 2 * (C * ∫⁻ x in Ioo 0 L, ∫⁻ y in Ioo 0 L, K x y) +
        2 * (volume (Ioo A B) * ((1 / 4 : ℝ≥0∞) * ∫⁻ x in Ioo 0 L, W x)) :=
      hmain.trans (add_le_add (mul_le_mul_right hdiff 2) (mul_le_mul_right hsecond 2))
    _ = _ := by
      dsimp [C, K, W]
      have hnum : (2 : ℝ≥0∞) * (1 / 4) = 1 / 2 := by
        have hh : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
        have hh' := congrArg ENNReal.ofReal hh
        simpa [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] using hh'
      rw [show 2 * (volume (Ioo A B) * ((1 / 4 : ℝ≥0∞) *
          ∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ)))) =
        volume (Ioo A B) * (2 * (1 / 4 : ℝ≥0∞)) *
          (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) by ac_rfl,
        hnum]
      simp only [div_eq_mul_inv, one_mul, mul_assoc]

end Sandpile.Continuum

end

section

/-! # The one-dimensional fractional boundary Hardy inequality -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- Bounded tests that vanish near the boundary have finite weighted integral. -/
theorem lintegral_boundaryWeight_lt_top {g : ℝ → ℝ} {θ L δ M : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 < δ)
    (hb : ∀ x ∈ Ioo 0 L, |g x| ≤ M)
    (hzero : ∀ x ∈ Ioo 0 L, x < δ → g x = 0) :
    (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) < ∞ := by
  have hbound : (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) ≤
      ∫⁻ _x in Ioo 0 L, ENNReal.ofReal (M ^ 2 * δ ^ (-2 * θ)) := by
    apply setLIntegral_mono' measurableSet_Ioo
    intro x hx
    by_cases hxδ : x < δ
    · simp [hzero x hx hxδ]
    · apply ENNReal.ofReal_le_ofReal
      have hsq : g x ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g x)) (hb x hx) 2
      exact mul_le_mul hsq (Real.rpow_le_rpow_of_nonpos hδ (le_of_not_gt hxδ) (by linarith))
        (Real.rpow_nonneg hx.1.le _) (sq_nonneg M)
  apply hbound.trans_lt
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The fractional boundary Hardy bound on an interval, away from order one half. -/
theorem exists_lintegral_boundaryWeight_le {θ L : ℝ} (hθ : 0 < θ)
    (hcritical : 2 * θ ≠ 1) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : ℝ → ℝ}, Measurable g →
      (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) ≠ ∞ →
      (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) ≤
        ENNReal.ofReal C * ((∫⁻ x in Ioo 0 L, ∫⁻ y in Ioo 0 L,
          ENNReal.ofReal ((g x - g y) ^ 2 * |x - y| ^ (-1 - 2 * θ))) +
          ∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2)) := by
  obtain ⟨A, B, r, hA, hAB, hr, hrL, hBr, hcontract⟩ :=
    exists_hardy_dilation_interval hcritical hL
  let M := volume (Ioo A B)
  let K : ℝ≥0∞ := 2 * ENNReal.ofReal ((1 + B) ^ (1 + 2 * θ))
  let T := ENNReal.ofReal (r ^ (-2 * θ))
  let C := (K + M * T) / (M / 2)
  have hMpos : 0 < M := by
    dsimp [M]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hAB)
  have hMfin : M ≠ ∞ := by
    dsimp [M]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hK : 0 < K := by
    dsimp [K]
    apply ENNReal.mul_pos (by norm_num)
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (show 0 < 1 + B by linarith) _)).ne'
  have hCpos : 0 < C :=
    ENNReal.div_pos (ne_of_gt (hK.trans_le (le_add_right le_rfl)))
      (ENNReal.div_ne_top hMfin (by norm_num))
  have hCfin : C ≠ ∞ := by
    apply ENNReal.div_ne_top
    · dsimp [K, T]
      finiteness
    · exact (ENNReal.div_pos hMpos.ne' ENNReal.ofNat_ne_top).ne'
  refine ⟨C.toReal, ENNReal.toReal_pos hCpos.ne' hCfin, ?_⟩
  intro g hg hI
  rw [ENNReal.ofReal_toReal hCfin]
  exact le_of_half_weighted_bound hMpos.ne' hMfin hI
    (lintegral_boundaryWeight_le_split g hθ.le hr hrL)
    (lintegral_boundaryWeight_average hg hθ hr hrL hA hAB hBr hcontract)

end Sandpile.Continuum

end

section

/-! # The fractional Hardy inequality on a translated normal line -/

open MeasureTheory Set
open scoped ENNReal

namespace Sandpile.Continuum

/-- A global function agreeing with a test on a translated interval bounds
the test's weighted integral by its whole-line directional Sobolev energy. -/
theorem exists_lintegral_boundaryWeight_le_line_extension {θ L : ℝ}
    (hθ : 0 < θ) (hcritical : 2 * θ ≠ 1) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g u : ℝ → ℝ}, Measurable g → Measurable u →
      ∀ c : ℝ, g =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 L)] (fun x => u (x + c)) →
      (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) ≠ ∞ →
      (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2 * x ^ (-2 * θ))) ≤
        ENNReal.ofReal C * ((∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((u x - u y) ^ 2 * |x - y| ^ (-1 - 2 * θ))) +
          ∫⁻ x : ℝ, ENNReal.ofReal (u x ^ 2)) := by
  obtain ⟨C, hC, hHardy⟩ := exists_lintegral_boundaryWeight_le hθ hcritical hL
  refine ⟨C, hC, ?_⟩
  intro g u hg hu c heq hI
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal ((u x - u y) ^ 2 * |x - y| ^ (-1 - 2 * θ))
  let W : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (u x ^ 2)
  have hK : Measurable (Function.uncurry K) := by
    unfold K Function.uncurry
    fun_prop
  have hW : Measurable W := by
    unfold W
    fun_prop
  have hmeasure := measurePreserving_add_right (volume : Measure ℝ) c
  have hphase (x y : ℝ) : x + c - (y + c) = x - y := by ring
  have hdiff :
      (∫⁻ x in Ioo 0 L, ∫⁻ y in Ioo 0 L,
        ENNReal.ofReal ((g x - g y) ^ 2 * |x - y| ^ (-1 - 2 * θ))) ≤
          ∫⁻ x : ℝ, ∫⁻ y : ℝ, K x y := by
    calc
      _ = ∫⁻ x in Ioo 0 L, ∫⁻ y in Ioo 0 L, K (x + c) (y + c) := by
        apply lintegral_congr_ae
        filter_upwards [heq] with x hx
        apply lintegral_congr_ae
        filter_upwards [heq] with y hy
        simp only [K, hphase, hx, hy]
      _ ≤ ∫⁻ x in Ioo 0 L, ∫⁻ y : ℝ, K (x + c) (y + c) := by
        apply lintegral_mono
        intro x
        exact setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, K (x + c) (y + c) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, K (x + c) y := by
        apply lintegral_congr
        intro x
        exact hmeasure.lintegral_comp (hK.comp (measurable_const.prodMk measurable_id))
      _ = _ := hmeasure.lintegral_comp hK.lintegral_prod_right'
  have hLp : (∫⁻ x in Ioo 0 L, ENNReal.ofReal (g x ^ 2)) ≤ ∫⁻ x : ℝ, W x := by
    calc
      _ = ∫⁻ x in Ioo 0 L, W (x + c) := by
        apply lintegral_congr_ae
        filter_upwards [heq] with x hx
        simp only [W, hx]
      _ ≤ ∫⁻ x : ℝ, W (x + c) := setLIntegral_le_lintegral _ _
      _ = _ := hmeasure.lintegral_comp hW
  exact (hHardy hg hI).trans (mul_le_mul_right (add_le_add hdiff hLp) _)

end Sandpile.Continuum

end
