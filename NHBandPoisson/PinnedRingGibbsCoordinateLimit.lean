module

public import NHBandPoisson.PinnedRingGibbsCoordinateProduct
public import NHBandPoisson.GibbsCoordinateCubeRates
public import NHBandPoisson.MeasureTotalVariationMapProduct
public import NHBandPoisson.GaussianProductSquareSumBound

/-! A single scaled increment of the nonlinear Gibbs ring decouples
from its inverse-Hessian residual in total variation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

theorem measureReal_gaussianReal_abs_gt_le_variance_div_sq {s V : ℝ} (hs : 0 < s)
    (hV : 0 ≤ V) :
    (gaussianReal 0 V.toNNReal).real {x | s < |x|} ≤ V/s^2 := by
  let μ := gaussianReal 0 V.toNNReal
  have hI : Integrable (fun x : ℝ ↦ x^2) μ :=
    (memLp_sq_gaussianReal_zero V.toNNReal).integrable (by norm_num)
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun x ↦ sq_nonneg x) hI (s^2)
  have hSub : {x : ℝ | s < |x|} ⊆ {x : ℝ | s^2 ≤ x^2} := by
    intro x hx
    change s^2 ≤ x^2
    exact (pow_le_pow_left₀ hs.le hx.le 2).trans_eq (sq_abs _)
  have hMean : (∫ x, x^2 ∂μ) = V := by
    rw [show μ = gaussianReal 0 V.toNNReal from rfl,integral_sq_gaussianReal_zero,Real.coe_toNNReal _ hV]
  apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (sq_nonneg s)).trans (h.trans_eq hMean)

theorem tvDist_joint_prod_marginal_le_two_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (γ : Measure X) [IsProbabilityMeasure γ]
    (Q : ProbabilityMeasure Y) :
    tvDist P (γ.prod (P.map Prod.snd)) ≤ 2*tvDist P (γ.prod (Q : Measure Y)) := by
  let R := γ.prod (Q : Measure Y)
  have hR : R.map Prod.snd = (Q : Measure Y) := by
    unfold R
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hMarg := tvDist_map_le_of_measurable P R measurable_snd
  rw [hR] at hMarg
  refine (tvDist_triangle P R (γ.prod (P.map Prod.snd))).trans ?_
  change tvDist P R+tvDist (γ.prod (Q : Measure Y)) (γ.prod (P.map Prod.snd)) ≤ _
  rw [tvDist_prod_left_eq_of_probability,tvDist_comm (Q : Measure Y)]
  linarith only [hMarg]

set_option maxHeartbeats 8800000 in
theorem exists_tendsto_tvDist_pinnedRingGibbsCoordinateProduct_zero
    (q W M : ℕ → ℝ) (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-(1/2:ℝ))
    (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hM : ∀ n, 0 ≤ M n) {M₀ A : ℝ} (hM₀ : 0 ≤ M₀)
    (hBound : ∀ᶠ n in atTop, M n ≤ M₀)
    (hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/W n ≤ A)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ M n*(∑ i, |y.val i-z.val i|))
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (j : ∀ n, Fin (k n+1)) :
    ∃ (v : ∀ n, RingIncrements (k n+1)) (hV : ∀ n, 0 < (v n).val (j n)),
      (∀ n (y : RingIncrements (k n+1)), (∑ i, (v n).val i*flatScoreLinear (q n) (k n+1) y.val i) = y.val (j n)) ∧
      (∀ n, ∑ i, |(v n).val i| ≤ 18) ∧
      Tendsto (fun n ↦
        let P := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) :
          Measure (RingIncrements (k n+1)))
        let T := ringCoordinateSplit (j n) (v n) (hV n).ne' (Real.sqrt (W n))
          (Real.sqrt_pos.mpr (zero_lt_one.trans_le (hW n))).ne'
        let γ := gaussianReal 0 ((v n).val (j n)).toNNReal
        let μ := P.map T
        tvDist μ (γ.prod (μ.map Prod.snd))) atTop (𝓝 0) := by
  let δ : ℝ := 1/2
  have hδ : 0 < δ := by unfold δ; norm_num
  have hδ' : δ ≤ 1 := by unfold δ; norm_num
  have hW₀ (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hDir (n : ℕ) := exists_flatScoreDirection_for_coordinate
    (hq n) hδ hδ' (hBulk n) (j n)
  choose v hv hNorm _ using hDir
  have hV₀ (n : ℕ) : (1:ℝ)/56 ≤ (v n).val (j n) :=
    flatScoreCoordinate_direction_variance_ge (hq n) hδ hδ' (hBulk n) (hk n) (j n) (v n) (hv n)
  have hV (n : ℕ) : 0 < (v n).val (j n) := (by norm_num : (0:ℝ)<1/56).trans_le (hV₀ n)
  have hV₁ (n : ℕ) : (v n).val (j n) ≤ 18 := (le_abs_self _).trans
    ((Finset.single_le_sum (fun i _ ↦ abs_nonneg ((v n).val i)) (Finset.mem_univ (j n))).trans
      (by have h := hNorm n; norm_num [δ] at h; exact h))
  refine ⟨v,hV,hv,fun n ↦ by norm_num [δ] at hNorm; exact hNorm n,?_⟩
  let K : ℝ := 1008
  have hK : 0 ≤ K := by norm_num [K]
  have hVNorm (n : ℕ) : (∑ i, |(v n).val i|) ≤ K*(v n).val (j n) := by
    have h := hNorm n
    norm_num [δ] at h
    exact h.trans (by unfold K; linarith only [hV₀ n])
  obtain ⟨C,hC,hSingle⟩ := exists_tvDist_pinnedRingGibbsCoordinateProduct_le
  let u (n : ℕ) := (W n)^((1:ℝ)/9)
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) M₀ (u n)
  let a (n : ℕ) := Real.sqrt (W n)*r n
  let ε (n : ℕ) := (W n*C*((1+2*K)*r n)^2+M n)*K*r n
  obtain ⟨hu,hr,hrLim,hCubic,haLim,hTailLim⟩ :=
    gibbsCoordinateCubeRates hδ hM₀ (fun n ↦ k n+1) W hW hWidth hScale
  let γ (n : ℕ) := gaussianReal 0 ((v n).val (j n)).toNNReal
  let I (n : ℕ) : Set ℝ := {x | |x| ≤ a n}
  let J (n : ℕ) := incrementCube (k n+1) (r n)
  let P (n : ℕ) := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) :
    Measure (RingIncrements (k n+1)))
  let T (n : ℕ) := ringCoordinateSplit (j n) (v n) (hV n).ne' (Real.sqrt (W n))
    (Real.sqrt_pos.mpr (hW₀ n)).ne'
  let μ (n : ℕ) := (P n).map (T n)
  have hI (n : ℕ) : MeasurableSet (I n) := measurableSet_le continuous_abs.measurable measurable_const
  have ha (n : ℕ) : 0 < a n := mul_pos (Real.sqrt_pos.mpr (hW₀ n)) (hr n)
  have hGammaOut : Tendsto (fun n ↦ (γ n).real (I n)ᶜ) atTop (𝓝 0) := by
    have ha₂ : Tendsto (fun n ↦ (a n)^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp haLim
    have h₁ := (tendsto_inv_atTop_zero.comp ha₂).const_mul (18:ℝ)
    rw [mul_zero] at h₁
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_) h₁
    have hSet : (I n)ᶜ = {x : ℝ | a n < |x|} := by ext x; simp [I,not_le]
    rw [hSet]
    refine (measureReal_gaussianReal_abs_gt_le_variance_div_sq (ha n) (hV n).le).trans ?_
    change (v n).val (j n)/(a n)^2 ≤ 18*((a n)^2)⁻¹
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hV₁ n) (sq_nonneg _)
  have hGammaIn : Tendsto (fun n ↦ (γ n).real (I n)) atTop (𝓝 1) := by
    have hOne : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hOne.sub hGammaOut
    rw [sub_zero] at h
    exact h.congr fun n ↦ (eq_sub_of_add_eq
      (by simpa only [probReal_univ] using measureReal_add_measureReal_compl (μ := γ n) (hI n))).symm
  have hGap : ∀ᶠ n in atTop, M n < W n/2 := by
    filter_upwards [hBound,hWidth.eventually_gt_atTop (2*M₀)] with n hn hWn
    linarith only [hn,hWn]
  have hRadiusSmall : ∀ᶠ n in atTop, (1+2*K)*r n ≤ 1 := by
    have h := hrLim.const_mul (1+2*K)
    rw [mul_zero] at h
    exact (h.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ x ↦ x.le
  have hCutoff : ∀ᶠ n in atTop, 2*(2*M₀/W n+Real.sqrt (28*u n/W n)) ≤ 1/4 := by
    have h := hrLim.const_mul (δ/500)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hn
    have hEq : (δ/500)*r n = 2*(2*M₀/W n+Real.sqrt (28*u n/W n)) := by
      unfold r gibbsIncrementRadius
      field_simp [hδ.ne']
      ring
    rw [← hEq]
    exact hn.le
  have hPOut : Tendsto (fun n ↦ (P n).real (J n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hTailLim
    filter_upwards [hGap,hBound,hCutoff] with n hG hB hSmall
    have hBase : 2*M n/W n ≤ 2*M₀/W n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (hW₀ n).le
    have hCut : 2*(2*M n/W n+Real.sqrt (28*u n/W n)) ≤ 1/4 := by
      exact (mul_le_mul_of_nonneg_left (add_le_add hBase le_rfl) (by norm_num)).trans hSmall
    have hR : gibbsIncrementRadius δ (W n) (M n) (u n) ≤ r n := by
      unfold r gibbsIncrementRadius
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hBase le_rfl) (by norm_num)) hδ.le
    have hOn : incrementCube (k n+1) (gibbsIncrementRadius δ (W n) (M n) (u n)) ⊆ J n :=
      fun _ hy i ↦ (hy i).trans hR
    exact (measureReal_mono (compl_subset_compl.mpr hOn)).trans
      (measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le (hq n) hδ hδ' (hBulk n)
        (hW₀ n) (hM n) hG (hu n).le hCut (k n) (hk n) (hH n) (hLip n) (hFin n))
  have hPPos : ∀ᶠ n in atTop, (P n) (J n) ≠ 0 := by
    filter_upwards [hPOut.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    intro hZero
    have h := probReal_compl_eq_one_sub (μ := P n) (measurableSet_incrementCube (k n+1) (r n))
    change (P n).real (J n)ᶜ = 1-(P n).real (J n) at h
    rw [h,measureReal_def,hZero,ENNReal.toReal_zero,sub_zero] at hn
    exact (lt_irrefl (1:ℝ)) hn
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hE₁ := hCubic.const_mul (C*(1+2*K)^2*K)
    have hE₂ := hrLim.const_mul (M₀*K)
    rw [mul_zero] at hE₁ hE₂
    have h := hE₁.add hE₂
    rw [add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by
      unfold ε
      positivity [hW₀ n,hM n,(hr n).le]) ?_ h
    filter_upwards [hBound] with n hn
    change ε n ≤ C*(1+2*K)^2*K*(W n*(r n)^3)+M₀*K*r n
    have hJ := mul_le_mul_of_nonneg_right hn (mul_nonneg hK (hr n).le)
    unfold ε
    linarith only [hJ]
  let E (n : ℕ) := 2*((Real.exp (ε n))^2/(γ n).real (I n)-1)+
    2*((P n).real (J n)ᶜ+(γ n).real (I n)ᶜ)
  have hELim : Tendsto E atTop (𝓝 0) := by
    have hExp := (Real.continuous_exp.tendsto 0).comp hε
    rw [Real.exp_zero] at hExp
    have h := (((hExp.pow 2).div hGammaIn one_ne_zero).sub (tendsto_const_nhds (x := (1:ℝ)))).const_mul (2:ℝ)
    have h' := (hPOut.add hGammaOut).const_mul (2:ℝ)
    simpa [E,Function.comp_def] using h.add h'
  have hLim := hELim.const_mul (2:ℝ)
  rw [mul_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hLim
  filter_upwards [hGap,hRadiusSmall,hPPos,hGammaIn.eventually (Ioi_mem_nhds zero_lt_one)]
    with n hG hSmall hPos hγPos
  obtain ⟨R,hR⟩ := hSingle (hq n) hδ hδ' (hBulk n) (hW₀ n) (hM n) hG (hr n).le hK hSmall
    (k n) (j n) (v n) (hV n) (hv n) (hVNorm n) (H n) (hH n) (hLip n) (hFin n) hPos hγPos
  have hμ : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff (T n).continuous.measurable.aemeasurable).mpr inferInstance
  have h := tvDist_joint_prod_marginal_le_two_mul (μ n) (γ n) R
  exact h.trans (mul_le_mul_of_nonneg_left hR (by norm_num))

end NHBandPoisson
