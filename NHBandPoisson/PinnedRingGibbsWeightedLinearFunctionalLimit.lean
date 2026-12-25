module

public import NHBandPoisson.PinnedRingGibbsWeightedLinearFunctionalProduct
public import NHBandPoisson.PinnedRingGibbsCoordinateLimit
public import NHBandPoisson.PinnedRingGibbsBoundedWidthTightness
public import NHBandPoisson.GibbsLinearFunctionalCutoff
public import NHBandPoisson.GaussianVarianceTotalVariation

/-! Mesoscopic linear readouts split from their residuals in total
variation under the nonlinear Gibbs law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 17000000 in
theorem tendsto_tvDist_pinnedRingGibbsLinearFunctionalProduct_of_sumNorm
    (q W M : ℕ → ℝ) (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-1/2)
    (hW : ∀ n, 0 < W n) (hWidth : Tendsto W atTop atTop)
    (hM : ∀ n, 0 ≤ M n) {M₀ A : ℝ} (hA : 0 ≤ A)
    (hBound : ∀ᶠ n in atTop, M n ≤ M₀)
    (hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/W n ≤ A)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ M n*(∑ i, |y.val i-z.val i|))
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (F : ∀ n, RingIncrements (k n+1) →L[ℝ] ℝ) (v : ∀ n, RingIncrements (k n+1))
    (hV : ∀ n, 0 < F n (v n))
    (hRep : ∀ n (y : RingIncrements (k n+1)),
      (∑ i, (v n).val i*flatScoreLinear (q n) (k n+1) y.val i) = F n y)
    {V : ℝ} (hV₀ : 0 < V) (hVlim : Tendsto (fun n ↦ F n (v n)) atTop (𝓝 V))
    {D : ℝ} (hD : 0 ≤ D)
    (hSup : ∀ᶠ n in atTop, ∀ i, |(v n).val i| ≤ D*F n (v n))
    (K : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n)
    (hNorm : ∀ᶠ n in atTop, (∑ i, |(v n).val i|) ≤ K n*F n (v n))
    (hRate : Tendsto (fun n ↦ K n/Real.sqrt (W n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      let P := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) :
        Measure (RingIncrements (k n+1)))
      let T := linearFunctionalSplit (F n) (v n) (hV n).ne' (Real.sqrt (W n)) (Real.sqrt_pos.mpr (hW n)).ne'
      let μ := P.map T
      tvDist μ ((gaussianReal 0 (F n (v n)).toNNReal).prod (μ.map Prod.snd)))
      atTop (𝓝 0) := by
  let δ : ℝ := 1/2
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : δ ≤ 1 := by norm_num [δ]
  let L (n : ℕ) := k n+1
  let P (n : ℕ) := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) : Measure (RingIncrements (L n)))
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure
    (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) : Measure (RingIncrements (L n))))
  let Q (n : ℕ) := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (L n)))
  let a (n : ℕ) := Real.sqrt (W n)
  let γ (n : ℕ) := gaussianReal 0 (F n (v n)).toNNReal
  let T (n : ℕ) := linearFunctionalSplit (F n) (v n) (hV n).ne' (a n) (Real.sqrt_pos.mpr (hW n)).ne'
  let μ (n : ℕ) := (P n).map (T n)
  let u (n : ℕ) := 2*Real.log (W n)
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) (M n) (u n)
  let d (n : ℕ) := 2*(L n:ℝ)*Real.exp (-(u n))
  let B₀ := A*M₀^2
  have hB₀ : 0 ≤ B₀ := mul_nonneg hA (sq_nonneg _)
  have hSlope : ∀ᶠ n in atTop, (L n:ℝ)*(M n)^2/W n ≤ B₀ := by
    filter_upwards [hScale,hBound] with n hL hn
    have h := mul_le_mul hL (pow_le_pow_left₀ (hM n) hn 2) (sq_nonneg _) hA
    simpa only [div_mul_eq_mul_div] using h
  obtain ⟨hu,hr,hR,_,hd,hGap⟩ := scoreCubeClippedRates_of_boundedWidth_varyingSlope
    hδ L W M (fun n ↦ Nat.succ_pos _) hW hM hWidth hB₀ hScale hSlope
  obtain ⟨J,hJ,e,he,hDom⟩ := exists_eventually_measureReal_pinnedRingGibbsProbabilityLaw_le_of_boundedWidth
    q hq hδ hδ' (Eventually.of_forall hBulk) k hk W M hW hM hWidth H hH hLip hFin hB₀ hScale hSlope
  obtain ⟨C,hC,hCompare⟩ := exists_tvDist_pinnedRingGibbsWeightedLinearFunctionalProduct_le
  let b := V+1
  have hb : 0 < b := add_pos hV₀ zero_lt_one
  let c := 12*Real.exp (1/(2*(2*δ/9)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hVmax : ∀ᶠ n in atTop, F n (v n) ≤ b := hVlim.eventually_le_const (lt_add_one V)
  have hRbig : Tendsto (fun n ↦ a n*r n) atTop atTop :=
    tendsto_sqrtWidth_gibbsLogCutoff_atTop hδ W M hWidth hW hM
  have hTail : ∀ᶠ n in atTop, (P n).real (incrementCube (L n) (r n))ᶜ ≤ d n := by
    have hCut : ∀ᶠ n in atTop, 2*(2*M n/W n+Real.sqrt (28*u n/W n)) ≤ 1/4 := by
      have h := hR.const_mul (δ/500)
      rw [mul_zero] at h
      filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hn
      have heq : (δ/500)*r n = 2*(2*M n/W n+Real.sqrt (28*u n/W n)) := by
        unfold r gibbsIncrementRadius
        field_simp [hδ.ne']
        ring
      rw [← heq]
      exact hn.le
    filter_upwards [hu,hGap,hCut] with n hUn hGn hCn
    exact measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le (hq n) hδ hδ' (hBulk n) (hW n)
      (hM n) hGn hUn.le hCn (k n) (hk n) (hH n) (hLip n) (hFin n)
  have hRadiusSmall : ∀ᶠ n in atTop, (1+2*D)*r n ≤ 1 := by
    have h := hR.const_mul (1+2*D)
    rw [mul_zero] at h
    exact h.eventually_le_const zero_lt_one
  change Tendsto (fun n ↦ tvDist (μ n) ((γ n).prod ((μ n).map Prod.snd))) atTop (𝓝 0)
  apply tendsto_order.mpr
  constructor
  · intro b' hb'
    exact Eventually.of_forall fun n ↦ hb'.trans_le tvDist_nonneg
  · intro ζ hζ
    let f (s : ℝ) := (b+c)/s^2
    have hF : Tendsto f atTop (𝓝 0) := by
      simpa only [f,div_eq_mul_inv,mul_zero,Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).const_mul (b+c)
    have hSqrt : Tendsto (fun s ↦ J*Real.sqrt (f s)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,mul_zero,Function.comp_apply] using
        ((Real.continuous_sqrt.tendsto 0).comp hF).const_mul J
    let G (s : ℝ) := 4*(1/(1-f s)-1)+4*(J*Real.sqrt (f s)+f s)
    have hG : Tendsto G atTop (𝓝 0) := by
      have hDen := hF.const_sub (1:ℝ)
      rw [sub_zero] at hDen
      have hR' := (tendsto_const_nhds (x := (1:ℝ))).div hDen one_ne_zero
      have h₁ := (hR'.sub_const 1).const_mul (4:ℝ)
      have h₂ := (hSqrt.add hF).const_mul (4:ℝ)
      simpa only [G,Pi.div_apply,div_one,sub_self,mul_zero,add_zero] using h₁.add h₂
    obtain ⟨s,hs,hSmall,hJsmall,hGsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((hF.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
        ((hSqrt.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
          (hG.eventually (Iio_mem_nhds hζ))))).exists
    let t := f s
    have ht : 0 ≤ t := div_nonneg (add_nonneg hb.le hc.le) (sq_nonneg s)
    have ht' : 0 < 1-t := by dsimp [t]; linarith only [hSmall]
    let I : Set ℝ := {x | |x| ≤ s}
    have hI : MeasurableSet I := measurableSet_le continuous_abs.measurable measurable_const
    let S (n : ℕ) : Set (RingIncrements (L n)) := {y | |a n*F n y| ≤ s}
    have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le
      (continuous_abs.measurable.comp ((F n).continuous.const_mul _).measurable) measurable_const
    let B (n : ℕ) : Set (RingIncrements (L n)) :=
      {y | W n*ringWeightedNeighborSquare (v n).val y.val ≤ s^2*(K n*F n (v n))}
    have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_le
      (((continuous_ringWeightedNeighborSquare (v n).val).comp continuous_subtype_val).const_mul _).measurable
      measurable_const
    let Jₙ (n : ℕ) := (incrementCube (L n) (r n) ∩ S n) ∩ B n
    have hJₙ (n : ℕ) : MeasurableSet (Jₙ n) := ((measurableSet_incrementCube _ _).inter (hS n)).inter (hB n)
    let E₀ := C*(6*s^2+24*D^2*s^2)
    have hE₀ : 0 ≤ E₀ := by unfold E₀; positivity
    let ε (n : ℕ) := (E₀+M n)*(K n*s/a n)
    have hε : Tendsto ε atTop (𝓝 0) := by
      have hRate' : Tendsto (fun n ↦ ((E₀+M₀)*s)*(K n/a n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hRate.const_mul ((E₀+M₀)*s)
      have hFactor (n : ℕ) : 0 ≤ K n*s/a n :=
        div_nonneg (mul_nonneg (hK n) hs.le) (Real.sqrt_nonneg _)
      refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (add_nonneg hE₀ (hM n)) (hFactor n)) ?_ hRate'
      filter_upwards [hBound] with n hn
      calc
        ε n ≤ (E₀+M₀)*(K n*s/a n) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hn) (hFactor n)
        _ = _ := by ring
    let U (n : ℕ) := d n+e n+J*Real.sqrt t
    have hU : Tendsto U atTop (𝓝 (J*Real.sqrt t)) := by
      simpa only [zero_add] using (hd.add he).add_const (J*Real.sqrt t)
    have hUb : ∀ᶠ n in atTop, U n < 1 := hU.eventually (Iio_mem_nhds (lt_trans hJsmall (by norm_num)))
    let E (n : ℕ) := 4*((Real.exp (ε n))^2/(1-t)-1)+4*(U n+t)
    have hE : Tendsto E atTop (𝓝 (G s)) := by
      have hExp := ((Real.continuous_exp.tendsto 0).comp hε).pow 2
      have h1 := (((hExp.div_const (1-t)).sub_const 1).const_mul (4:ℝ))
      have h2 := (hU.add_const t).const_mul (4:ℝ)
      simpa only [E,G,t,Function.comp_apply,Real.exp_zero,one_pow] using h1.add h2
    filter_upwards [hVmax,hTail,hDom,hr,hGap,hRadiusSmall,hSup,hNorm,
      hRbig.eventually_ge_atTop s,hUb,hE.eventually (Iio_mem_nhds hGsmall)] with
        n hVn hTailn hDomn hrn hGapn hRsn hSupn hNormn hBign hUbn hEn
    have hγOut' : (γ n).real Iᶜ ≤ b/s^2 := by
      have hSet : Iᶜ = {x | s < |x|} := by ext x; simp [I,not_le]
      rw [hSet]
      exact (measureReal_gaussianReal_abs_gt_le_variance_div_sq hs (hV n).le).trans
        (div_le_div_of_nonneg_right hVn (sq_nonneg s))
    have hγOut : (γ n).real Iᶜ ≤ t := hγOut'.trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hc.le) (sq_nonneg s))
    have hγIn : 1-t ≤ (γ n).real I := by
      have h := probReal_compl_eq_one_sub (μ := γ n) hI
      linarith only [hγOut,h]
    have hQout : (Q n).real (S n)ᶜ ≤ b/s^2 := by
      obtain ⟨N,hN⟩ := exists_map_quadraticRingGaussianIncrementLaw_eq_linearFunctional_product
        (hq n) hδ hδ' (hBulk n) (hW n) (k n) (F n) (v n) (hV n) (hRep n)
      have hEq : (T n) ⁻¹' (Prod.fst ⁻¹' Iᶜ) = (S n)ᶜ := rfl
      rw [← hEq,← map_measureReal_apply (T n).continuous.measurable (measurable_fst hI.compl)]
      change ((Q n).map (T n)).real (Prod.fst ⁻¹' Iᶜ) ≤ _
      rw [hN,← map_measureReal_apply measurable_fst hI.compl,Measure.map_fst_prod,measure_univ,one_smul]
      exact hγOut'
    have hQB : (Q n).real (B n)ᶜ ≤ c/s^2 := by
      have hKpos : 0 < K n := by
        by_contra! hn
        have hvzero : v n = 0 := by
          apply Subtype.ext
          funext i
          have h := Finset.single_le_sum (f := fun j ↦ |(v n).val j|)
            (fun j _ ↦ abs_nonneg ((v n).val j)) (Finset.mem_univ i)
          have h' := h.trans (hNormn.trans (mul_nonpos_of_nonpos_of_nonneg hn (hV n).le))
          exact abs_eq_zero.mp (le_antisymm h' (abs_nonneg _))
        exact (hV n).ne' (by rw [hvzero,map_zero])
      let Y (y : RingIncrements (L n)) := W n*ringWeightedNeighborSquare (v n).val y.val
      obtain ⟨hIY,hY⟩ := integrable_and_integral_scaledWeightedNeighborSquare_quadraticRing_le
        (hq n) hδ hδ' (hBulk n) (hW n) (k n) (v n).val
      have hPos : 0 < K n*F n (v n) := mul_pos hKpos (hV n)
      have hY₀ : 0 ≤ᵐ[Q n] Y := Eventually.of_forall fun y ↦
        mul_nonneg (hW n).le (ringWeightedNeighborSquare_nonneg _ _)
      have h := mul_meas_ge_le_integral_of_nonneg hY₀ hIY (s^2*(K n*F n (v n)))
      have hBn : (B n)ᶜ ⊆ {y | s^2*(K n*F n (v n)) ≤ Y y} := fun y hy ↦
        (lt_of_not_ge (show ¬ Y y ≤ s^2*(K n*F n (v n)) from hy)).le
      refine (le_div_iff₀ (sq_pos_of_pos hs)).mpr ?_
      have hMom : s^2*(K n*F n (v n))*(Q n).real (B n)ᶜ ≤ c*(K n*F n (v n)) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hBn) (by positivity)).trans
          (h.trans (hY.trans (mul_le_mul_of_nonneg_left hNormn hc.le)))
      apply le_of_mul_le_mul_right ?_ hPos
      linear_combination hMom
    have hOut : (P n).real (Jₙ n)ᶜ ≤ U n := by
      have hSubset : (Jₙ n)ᶜ ⊆ (incrementCube (L n) (r n))ᶜ ∪ ((S n)ᶜ ∪ (B n)ᶜ) := by
        simp only [Jₙ,compl_inter,union_assoc,subset_rfl]
      have hQevent : (Q n).real ((S n)ᶜ ∪ (B n)ᶜ) ≤ t :=
        ((measureReal_union_le _ _).trans (add_le_add hQout hQB)).trans_eq ((add_div b c (s^2)).symm)
      have hObs : (P n).real ((S n)ᶜ ∪ (B n)ᶜ) ≤ e n+J*Real.sqrt t :=
        (hDomn _ ((hS n).compl.union (hB n).compl)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQevent) hJ.le))
      exact ((measureReal_mono hSubset).trans ((measureReal_union_le _ _).trans
        (add_le_add hTailn hObs))).trans_eq (add_assoc _ _ _).symm
    have hPos : P n (Jₙ n) ≠ 0 := by
      intro hZero
      have h := probReal_compl_eq_one_sub (μ := P n) (hJₙ n)
      rw [measureReal_def (s := Jₙ n),hZero,ENNReal.toReal_zero,sub_zero] at h
      exact (not_lt_of_ge ((h ▸ hOut) : 1 ≤ U n)) hUbn
    obtain ⟨N,hN⟩ := hCompare (hq n) hδ hδ' (hBulk n) (hW n) (hM n) hGapn
      hrn.le (hK n) hD hs.le (sq_nonneg s) hBign hRsn (k n) (F n) (v n) (hV n) (hRep n) hNormn
      hSupn (H n) (hH n) (hLip n) (hFin n) hPos (ht'.trans_le hγIn)
    let _ : IsProbabilityMeasure (μ n) :=
      (Measure.isProbabilityMeasure_map_iff (T n).continuous.measurable.aemeasurable).mpr inferInstance
    refine (tvDist_joint_prod_marginal_le_two_mul (μ n) (γ n) N).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 2)).trans_lt ?_
    have hDen := div_le_div_of_nonneg_left (sq_nonneg (Real.exp (ε n))) ht' hγIn
    have hLast := add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hDen 1) (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left (add_le_add hOut hγOut) (by norm_num : (0:ℝ) ≤ 4))
    calc
      _ ≤ E n := by dsimp [E]; linarith only [hLast]
      _ < ζ := hEn

end NHBandPoisson
