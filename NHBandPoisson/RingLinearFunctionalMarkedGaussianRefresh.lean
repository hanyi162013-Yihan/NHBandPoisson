module

public import NHBandPoisson.RingLinearFunctionalVectorGeometry
public import NHBandPoisson.GaussianMarkedCoordinateLimit
public import NHBandPoisson.RingMassPathClipping
public import NHBandPoisson.RingWindowMassGridReadout

/-! A finite linear readout and the clipped mass profile are
asymptotically invariant under a limiting Gaussian coordinate refresh
when the split perturbation vanishes in the increment one-norm. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

set_option maxHeartbeats 15500000 in
theorem tendsto_clippedProfileLinearFunctionalVector_refreshError_zero
    {ι : Type*} [Fintype ι] (L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (I : ∀ n, ProbabilityMeasure (RingIncrements (L n)))
    (D : ∀ n, ι → RingIncrements (L n) →L[ℝ] ℝ) (i : ι)
    (v : ∀ n, RingIncrements (L n)) (hV : ∀ n, 0 < D n i (v n))
    (σ : ℝ≥0) (a : ι → ℝ)
    (hReg : ∀ j, Tendsto (fun n ↦ D n j (v n)/D n i (v n)) atTop (𝓝 (a j)))
    (hSize : Tendsto (fun n ↦ (∑ j, |(v n).val j|)/(Real.sqrt (W n)*D n i (v n))) atTop (𝓝 0))
    (hTV : Tendsto (fun n ↦
      let c := Real.sqrt (W n)
      let T := linearFunctionalSplit (D n i) (v n) (hV n).ne' c (Real.sqrt_pos.mpr (hW n)).ne'
      let μ := (I n : Measure (RingIncrements (L n))).map T
      tvDist μ ((gaussianReal 0 σ).prod (μ.map Prod.snd))) atTop (𝓝 0))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHB : ∀ p, |H p| ≤ B) :
    Tendsto (fun n ↦
      ∫ y, markedGaussianCoordinateRefreshTest σ i a H
        (clipRingMassPath M (ringScaledBlockMassReadout (L n) (W n) y),
          ringScaledLinearFunctionalVector (Real.sqrt (W n)) (D n) y)
        ∂(I n : Measure (RingIncrements (L n)))) atTop (𝓝 0) := by
  let c (n : ℕ) := Real.sqrt (W n)
  let P (n : ℕ) := (I n : Measure (RingIncrements (L n)))
  let γ := gaussianReal 0 σ
  have hc (n : ℕ) : 0 < c n := Real.sqrt_pos.mpr (hW n)
  let J (n : ℕ) := ↥(D n i).ker
  let T (n : ℕ) := linearFunctionalSplit (D n i) (v n) (hV n).ne' (c n) (hc n).ne'
  let μ (n : ℕ) := (P n).map (T n)
  let ν (n : ℕ) := (μ n).map Prod.snd
  let Z := (WithLp.toLp 2 a : EuclideanSpace ℝ ι)
  let aₙ (n : ℕ) (j : ι) := D n j (v n)/D n i (v n)
  let Zₙ (n : ℕ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (aₙ n)
  let X (n : ℕ) := ringScaledLinearFunctionalVector (c n) (D n)
  let F (n : ℕ) (y : RingIncrements (L n)) := clipRingMassPath M (ringScaledBlockMassReadout (L n) (W n) y)
  let Q (n : ℕ) (y : RingIncrements (L n)) := (F n y,X n y)
  let C (n : ℕ) := (∑ j, |(v n).val j|)/(c n*D n i (v n))
  have hC (n : ℕ) : 0 ≤ C n :=
    div_nonneg (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (mul_pos (hc n) (hV n)).le
  have hZlim : Tendsto Zₙ atTop (𝓝 Z) :=
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto a).comp (tendsto_pi_nhds.mpr hReg)
  let e (n : ℕ) (x : ℝ) :=
    min (2*B) ((K:ℝ)*((Real.exp (2*(|x| * C n))-1)*M+|x| * ‖Zₙ n-Z‖))
  have he (n : ℕ) : Continuous (e n) := by unfold e; fun_prop
  have he₀ (n : ℕ) (x : ℝ) : 0 ≤ e n x := by
    apply le_min (by positivity)
    have h : 1 ≤ Real.exp (2*(|x| * C n)) := Real.one_le_exp (by positivity [hC n])
    exact mul_nonneg K.coe_nonneg (by positivity [sub_nonneg.mpr h])
  have heLim : Tendsto (fun n ↦ ∫ x, e n x ∂γ) atTop (𝓝 0) := by
    have hD := (hZlim.sub (tendsto_const_nhds (x := Z))).norm
    rw [sub_self,norm_zero] at hD
    have hPt (x : ℝ) : Tendsto (fun n ↦ e n x) atTop (𝓝 0) := by
      have h₁ := hSize.const_mul |x|
      rw [mul_zero] at h₁
      have h₁' := h₁.const_mul 2
      rw [mul_zero] at h₁'
      have h₂ := (Real.continuous_exp.tendsto 0).comp h₁'
      rw [Real.exp_zero] at h₂
      have h₃ := (((h₂.sub_const 1).mul_const M).add (hD.const_mul |x|)).const_mul (K:ℝ)
      simp only [sub_self,zero_mul,mul_zero,add_zero] at h₃
      have h := (tendsto_const_nhds (x := 2*B)).min h₃
      rw [min_eq_right (by positivity : (0:ℝ) ≤ 2*B)] at h
      simpa only [e,C,c,Function.comp_apply] using h
    have h := tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ 2*B)
      (Eventually.of_forall fun n ↦ (he n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (he₀ n x)]; exact min_le_left _ _)
      (integrable_const _) (ae_of_all _ hPt)
    simpa only [integral_zero] using h
  let V (n : ℕ) (y : RingIncrements (L n)) :=
    markedGaussianCoordinateRefreshTest σ i a H (Q n y)
  let A (n : ℕ) := ∫ y, V n y ∂P n
  let U (n : ℕ) := (2*B)*tvDist (μ n) (γ.prod (ν n))+2*(∫ x, e n x ∂γ)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (hTV.const_mul (2*B)).add (heLim.const_mul 2)
    simpa only [mul_zero,add_zero] using h
  have hBound (n : ℕ) : |A n| ≤ U n := by
    let G (p : (ℝ × J n) × ℝ) :=
      H (F n ((T n).symm p.1),p.2 • Z+X n p.1.2.val+p.1.1 • (Zₙ n-Z))
    let R (p : J n × ℝ) := H (F n p.1.val,p.2 • Z+X n p.1.val)
    have hF : Continuous (F n) := (lipschitzWith_clipRingMassPath M).continuous.comp
      (continuous_ringScaledBlockMassReadout (hL n) _)
    have hX : Measurable (X n) := (continuous_ringScaledLinearFunctionalVector _ _).measurable
    have hX₀ : Measurable (fun y : J n ↦ X n y.val) := hX.comp measurable_subtype_coe
    have hG : Measurable G := hH.continuous.measurable.comp
      (((hF.measurable.comp (T n).symm.continuous.measurable).comp measurable_fst).prodMk
        (((measurable_snd.smul measurable_const).add (hX₀.comp (measurable_snd.comp measurable_fst))).add
          ((measurable_fst.comp measurable_fst).smul measurable_const)))
    have hR : Measurable R := hH.continuous.measurable.comp
      (((hF.measurable.comp measurable_subtype_coe).comp measurable_fst).prodMk
        ((measurable_snd.smul measurable_const).add (hX₀.comp measurable_fst)))
    have hErr (p : ℝ × J n) (x : ℝ) : |G (p,x)-R (p.2,x)| ≤ e n p.1 := by
      apply le_min
      · exact (abs_sub _ _).trans ((add_le_add (hHB _) (hHB _)).trans_eq (by ring))
      · have h := hH.dist_le_mul
          (F n ((T n).symm p),x • Z+X n p.2.val+p.1 • (Zₙ n-Z))
          (F n p.2.val,x • Z+X n p.2.val)
        rw [Real.dist_eq,Prod.dist_eq,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
        refine h.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) K.coe_nonneg)
        · have hP := norm_clipped_ringScaledBlockMassReadout_sub_le (hL n)
            (hW n) ((T n).symm p) p.2.val hM
          have hA := sum_abs_linearFunctionalSplit_symm_sub_residual (D n i) (v n) (hV n) (hc n) p
          change (∑ j, |((T n).symm p).val j-p.2.val.val j|) = |p.1| * C n at hA
          rw [hA] at hP
          exact hP.trans (le_add_of_nonneg_right (by positivity))
        · have hp : 0 ≤ (Real.exp (2*(|p.1| * C n))-1)*M :=
            mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity [hC n]))) hM
          exact le_add_of_nonneg_left hp
    have hP₀ : IsProbabilityMeasure (μ n) :=
      (Measure.isProbabilityMeasure_map_iff (T n).continuous.measurable.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (ν n) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hP₀
    have hRes := abs_integral_joint_sub_average_le_of_resampling (μ n) γ (ν n)
      hG hR (he n).measurable (fun _ ↦ hHB _) (fun _ ↦ hHB _)
      (fun x ↦ ⟨he₀ n x,min_le_left _ _⟩) hErr
    have hRecon (p : ℝ × J n) (x : ℝ) : G (p,x) =
        H (markedGaussianCoordinateRefresh i a (x,Q n ((T n).symm p))) := by
      have hVeq := ringScaledLinearFunctionalVector_linearFunctionalSplit_symm (D n) i (v n) (hV n) (hc n) p
      have hEval := linearFunctionalSplit_fst (D n i) (v n) (hV n).ne' (c n) (hc n).ne' ((T n).symm p)
      change (T n ((T n).symm p)).1 = (X n ((T n).symm p)) i at hEval
      rw [ContinuousLinearEquiv.apply_symm_apply] at hEval
      change H (F n ((T n).symm p),x • Z+X n p.2.val+p.1 • (Zₙ n-Z)) =
        H (F n ((T n).symm p),x • Z+(X n ((T n).symm p)-(X n ((T n).symm p)) i • Z))
      rw [← hEval]
      change X n ((T n).symm p) = p.1 • Zₙ n+X n p.2.val at hVeq
      rw [hVeq,smul_sub]
      congr 2
      abel
    have hMain (p : ℝ × J n) : G (p,p.1) = H (Q n ((T n).symm p)) := by
      have hVeq := ringScaledLinearFunctionalVector_linearFunctionalSplit_symm (D n) i (v n) (hV n) (hc n) p
      change X n ((T n).symm p) = p.1 • Zₙ n+X n p.2.val at hVeq
      change H (F n ((T n).symm p),p.1 • Z+X n p.2.val+p.1 • (Zₙ n-Z)) =
        H (F n ((T n).symm p),X n ((T n).symm p))
      rw [hVeq,smul_sub]
      congr 2
      abel
    have hDiff (p : ℝ × J n) : G (p,p.1)-(∫ x, G (p,x) ∂γ) = V n ((T n).symm p) := by
      rw [hMain]
      simp only [V,markedGaussianCoordinateRefreshTest,hRecon,γ]
    simp_rw [hDiff] at hRes
    have hVmeas : Measurable (V n) := (measurable_markedGaussianCoordinateRefreshTest _ _ _
      hH.continuous.measurable).comp (hF.measurable.prodMk hX)
    change |∫ p, V n ((T n).symm p) ∂(P n).map (T n)| ≤ U n at hRes
    have hInt := integral_map (μ := P n) (T n).continuous.measurable.aemeasurable
      (hVmeas.comp (T n).symm.continuous.measurable).aestronglyMeasurable
    have hInt' : (∫ p, V n ((T n).symm p) ∂(P n).map (T n)) = A n := by
      simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,A] using hInt
    rwa [hInt'] at hRes
  have hLo := hU.neg
  rw [neg_zero] at hLo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hU
    (fun n ↦ (abs_le.mp (hBound n)).1) (fun n ↦ (abs_le.mp (hBound n)).2)

end NHBandPoisson
