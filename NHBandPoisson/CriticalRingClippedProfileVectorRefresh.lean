module

public import NHBandPoisson.RingCoordinateVectorGeometry
public import NHBandPoisson.GaussianMarkedCoordinateLimit
public import NHBandPoisson.CriticalRingClippedProfileLogEdge

/-! Gaussian coordinate refreshes preserve the limiting joint law of
the clipped block-mass profile and any finite microscopic vector. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def nearOriginRingMicroscopicRegression {ι : Type*} (d : ι → ℕ) (i j : ι) : ℝ :=
  quadraticRingZeroGreenRoot^(d i-d j+(d j-d i))

set_option maxHeartbeats 15000000 in
theorem tendsto_clippedProfileLogVector_refreshError_zero
    {ι : Type*} [Fintype ι] (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (b : ∀ n, Fin (k n+1)) (d : ι → ℕ) (i : ι)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHB : ∀ p, |H p| ≤ B) :
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
      let j (a : ι) := b n+Fin.ofNat (k n+1) (d a)
      ∫ y, markedGaussianCoordinateRefreshTest nearOriginRingMicroscopicVariance.toNNReal i
        (nearOriginRingMicroscopicRegression d i) H
        (clipRingMassPath M (ringScaledBlockMassReadout (k n+1) W y),ringScaledLogIncrementVector W j y) ∂P)
      atTop (𝓝 0) := by
  let L (n : ℕ) := k n+1
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let c (n : ℕ) := Real.sqrt (W n)
  let j (n : ℕ) (a : ι) := b n+Fin.ofNat (L n) (d a)
  obtain ⟨v,hV,hNorm,hVLo,hRep,hTV⟩ := exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin_at
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy (fun n ↦ j n i)
  let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (L n)))
  let γ := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hc (n : ℕ) : 0 < c n := Real.sqrt_pos.mpr (hW n)
  let J (n : ℕ) := RingCoordinateKernel (j n i)
  let T (n : ℕ) := ringCoordinateSplit (j n i) (v n) (hV n).ne' (c n) (hc n).ne'
  let μ (n : ℕ) := (P n).map (T n)
  let ν (n : ℕ) := (μ n).map Prod.snd
  let a := nearOriginRingMicroscopicRegression d i
  let Z := (WithLp.toLp 2 a : EuclideanSpace ℝ ι)
  let aₙ (n : ℕ) (a : ι) := (v n).val (j n a)/(v n).val (j n i)
  let Zₙ (n : ℕ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (aₙ n)
  let X (n : ℕ) := ringScaledLogIncrementVector (W n) (j n)
  let F (n : ℕ) (y : RingIncrements (L n)) := clipRingMassPath M (ringScaledBlockMassReadout (L n) (W n) y)
  let Q (n : ℕ) (y : RingIncrements (L n)) := (F n y,X n y)
  have hZlim : Tendsto Zₙ atTop (𝓝 Z) := by
    let q (n : ℕ) := ‖z n‖^2
    have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
    have hq' (n : ℕ) : q n ≤ 1/2 := by have h := hBulk n; linarith only [h]
    have hqLim : Tendsto q atTop (𝓝 0) := by
      refine squeeze_zero hq (fun n ↦ ?_) hEnergy
      exact le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_pos (k n))
    have hk' (n : ℕ) : 1 ≤ k n := by have h := hk n; omega
    let u (n : ℕ) := ringIncrementCyclicShift (j n i) (v n)
    have hu (n : ℕ) := ringIncrementCyclicShift_represents_zero (j n i) (v n) (hRep n)
    have hCov (a' : ι) : Tendsto (fun n ↦ (v n).val (j n a')) atTop
        (𝓝 (nearOriginRingMicroscopicVariance*a a')) := by
      have h := tendsto_flatScoreDirection_of_referenceLimit q hq hq' hqLim k hk' u hu
        (fun n ↦ j n a'-j n i) (tendsto_quadraticRingZeroCoordinateDirection_between_fixed_offsets hk' hK b (d i) (d a'))
      exact h.congr fun n ↦ by change (v n).val ((j n a'-j n i)+j n i) = _; rw [sub_add_cancel]
    have hai : a i = 1 := by simp [a,nearOriginRingMicroscopicRegression]
    have hσ : nearOriginRingMicroscopicVariance ≠ 0 := nearOriginRingMicroscopicVariance_pos.ne'
    have hDiag := hCov i
    rw [hai,mul_one] at hDiag
    have hLim : Tendsto aₙ atTop (𝓝 a) := tendsto_pi_nhds.mpr fun a' ↦ by
      have h := (hCov a').div hDiag hσ
      rwa [mul_div_cancel_left₀ _ hσ] at h
    have hTo : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := PiLp.continuous_toLp 2 _
    exact (hTo.tendsto a).comp hLim
  let e (n : ℕ) (x : ℝ) :=
    min (2*B) ((K:ℝ)*((Real.exp (2*(1008*|x|/c n))-1)*M+|x| * ‖Zₙ n-Z‖))
  have he (n : ℕ) : Continuous (e n) := by unfold e; fun_prop
  have he₀ (n : ℕ) (x : ℝ) : 0 ≤ e n x := by
    apply le_min (by positivity)
    have h : 1 ≤ Real.exp (2*(1008*|x|/c n)) := Real.one_le_exp (by positivity [hc n])
    exact mul_nonneg K.coe_nonneg (by positivity [sub_nonneg.mpr h])
  have heLim : Tendsto (fun n ↦ ∫ x, e n x ∂γ) atTop (𝓝 0) := by
    have hCLim : Tendsto c atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
    have hD := (hZlim.sub (tendsto_const_nhds (x := Z))).norm
    rw [sub_self,norm_zero] at hD
    have hPt (x : ℝ) : Tendsto (fun n ↦ e n x) atTop (𝓝 0) := by
      have h₁ := (tendsto_inv_atTop_zero.comp hCLim).const_mul (1008*|x|)
      rw [mul_zero] at h₁
      have h₁' := h₁.const_mul 2
      rw [mul_zero] at h₁'
      have h₂ := (Real.continuous_exp.tendsto 0).comp h₁'
      rw [Real.exp_zero] at h₂
      have h₃ := (((h₂.sub_const 1).mul_const M).add (hD.const_mul |x|)).const_mul (K:ℝ)
      simp only [sub_self,zero_mul,mul_zero,add_zero] at h₃
      have h := (tendsto_const_nhds (x := 2*B)).min h₃
      rw [min_eq_right (by positivity : (0:ℝ) ≤ 2*B)] at h
      simpa only [e,div_eq_mul_inv,Function.comp_apply] using h
    have h := tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ 2*B)
      (Eventually.of_forall fun n ↦ (he n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (he₀ n x)]; exact min_le_left _ _)
      (integrable_const _) (ae_of_all _ hPt)
    simpa only [integral_zero] using h
  let V (n : ℕ) (y : RingIncrements (L n)) :=
    markedGaussianCoordinateRefreshTest nearOriginRingMicroscopicVariance.toNNReal i a H (Q n y)
  let D (n : ℕ) := ∫ y, V n y ∂P n
  let U (n : ℕ) := (2*B)*tvDist (μ n) (γ.prod (ν n))+2*(∫ x, e n x ∂γ)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (hTV.const_mul (2*B)).add (heLim.const_mul 2)
    simpa only [mul_zero,add_zero] using h
  have hBound (n : ℕ) : |D n| ≤ U n := by
    let G (p : (ℝ × J n) × ℝ) :=
      H (F n ((T n).symm p.1),p.2 • Z+X n p.1.2.val+p.1.1 • (Zₙ n-Z))
    let R (p : J n × ℝ) := H (F n p.1.val,p.2 • Z+X n p.1.val)
    have hF : Continuous (F n) := (lipschitzWith_clipRingMassPath M).continuous.comp
      (continuous_ringScaledBlockMassReadout (Nat.succ_pos (k n)) _)
    have hX : Measurable (X n) := measurable_ringScaledLogIncrementVector _ _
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
        · have hP := norm_clipped_ringScaledBlockMassReadout_sub_le (Nat.succ_pos (k n))
            (hW n) ((T n).symm p) p.2.val hM
          have hA := sum_abs_ringCoordinateSplit_symm_sub_residual_le (hc n) (j n i) (v n) (hV n)
            ((hNorm n).trans (by linarith only [hVLo n] : 18 ≤ 1008*(v n).val (j n i))) p
          exact hP.trans ((mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hA (by norm_num))) _) hM).trans
              (le_add_of_nonneg_right (by positivity)))
        · have hp : 0 ≤ (Real.exp (2*(1008*|p.1|/c n))-1)*M :=
            mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity [hc n]))) hM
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
      have hVeq := ringScaledLogIncrementVector_ringCoordinateSplit_symm (hW n) (j n i) (j n) (v n) (hV n) p
      have hEval := ringCoordinateSplit_fst (j n i) (v n) (hV n).ne' (c n) (hc n).ne' ((T n).symm p)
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
      have hVeq := ringScaledLogIncrementVector_ringCoordinateSplit_symm (hW n) (j n i) (j n) (v n) (hV n) p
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
    have hInt' : (∫ p, V n ((T n).symm p) ∂(P n).map (T n)) = D n := by
      simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,D] using hInt
    rwa [hInt'] at hRes
  have hLo := hU.neg
  rw [neg_zero] at hLo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hU
    (fun n ↦ (abs_le.mp (hBound n)).1) (fun n ↦ (abs_le.mp (hBound n)).2)

end NHBandPoisson
