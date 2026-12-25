module

public import NHBandPoisson.CriticalRingWindowMicroscopicLogMoments
public import NHBandPoisson.CriticalRingMicroscopicWeightedGaussian
public import NHBandPoisson.RingEmpiricalClippingError
public import NHBandPoisson.GaussianProductSquareSumBound

/-! The empirical Gaussian law holds in mean square for every
continuous test of polynomial growth, including the lattice energy. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 10500000 in
theorem eventually_integrable_and_tendsto_sq_ringWindowWeightedLogEdge_polynomialGrowth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) {g : ℝ → ℝ} (hg : Continuous g) (p : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ x, |g x| ≤ B*(1+|x|^p))
    (w : ∀ n, Fin (k n+1) → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ n j, |w n j| ≤ D) :
    let γ := centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal
    let a := ∫ z, g z ∂(γ : Measure ℝ)
    let P (n : ℕ) := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
      Measure (Fin (k n+1) → ℝ))
    let F (n : ℕ) (x : Fin (k n+1) → ℝ) := ringScaledLogEdgeWeightedAverage ((m n+2:ℕ):ℝ) (w n) g x-
      a*((((k n+1:ℕ):ℝ)⁻¹)*(∑ j, w n j))
    (∀ᶠ n in atTop, Integrable (fun x ↦ (F n x)^2) (P n)) ∧
      Tendsto (fun n ↦ ∫ x, (F n x)^2 ∂P n) atTop (𝓝 0) := by
  intro γ a P F
  let wMean (n : ℕ) := (((k n+1:ℕ):ℝ)⁻¹)*(∑ j, w n j)
  have hMeanAbs (n : ℕ) : |wMean n| ≤ D := by
    have h := abs_finWeightedAverage_le (Nat.succ_pos (k n)) (w n) (fun _ ↦ (1:ℝ)) hD
      (hw n) (B := 1) (fun _ ↦ by norm_num)
    simpa only [wMean,mul_one] using h
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_abs_ringWindowPhysicalLogEdge_pow_le
    m k hk hWidth hA hUpper r hr hr' hRadius U hU hSub hCount ((p+1)*2)
  have hGauss (d : ℕ) : Integrable (fun x : ℝ ↦ |x|^d) (γ : Measure ℝ) := by
    have h : MemLp (id : ℝ → ℝ) (d:ℝ≥0∞) (γ : Measure ℝ) := memLp_id_gaussianReal d
    simpa only [id_eq,Real.norm_eq_abs] using h.integrable_norm_pow'
  have hgI : Integrable g (γ : Measure ℝ) := by
    refine (((integrable_const (1:ℝ)).add (hGauss p)).const_mul B).mono'
      hg.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hBound x
  let M := ∫ z, |z|^(p+1) ∂(γ : Measure ℝ)
  have hM : 0 ≤ M := integral_nonneg (fun _ ↦ pow_nonneg (abs_nonneg _) _)
  have hUp (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, Integrable (fun x ↦ (F n x)^2) (P n) ∧ (∫ x, (F n x)^2 ∂P n) < ε := by
    have hRLim : Tendsto (fun R : ℝ ↦ 3*(D*(4*B/R))^2*(C+M^2)) atTop (𝓝 0) := by
      have h := (((tendsto_inv_atTop_zero.const_mul (D*(4*B))).pow 2).const_mul 3).mul_const (C+M^2)
      simpa only [div_eq_mul_inv,mul_assoc,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)] using h
    obtain ⟨R,hR,hSmall⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (hRLim.eventually (Iio_mem_nhds (half_pos hε)))).exists
    let c := D*(4*B/R)
    let gR := clippedPolynomialGrowthTest hg hB p hBound (zero_le_one.trans hR)
    let aR := ∫ z, gR z ∂(γ : Measure ℝ)
    have hgR (x : ℝ) : |gR x| ≤ ‖gR‖ := by simpa only [Real.norm_eq_abs] using gR.norm_coe_le_norm x
    have haR : |aR| ≤ ‖gR‖ := abs_integral_le_bound_of_forall_abs_le (γ : Measure ℝ) hgR
    have hGaussErr : |aR-a| ≤ (4*B/R)*M := by
      have hI : Integrable gR (γ : Measure ℝ) := integrable_of_measurable_abs_le gR.continuous.measurable hgR
      change |(∫ z, gR z ∂(γ : Measure ℝ))-(∫ z, g z ∂(γ : Measure ℝ))| ≤ _
      rw [← integral_sub hI hgI,← Real.norm_eq_abs]
      change ‖∫ z, gR z-g z ∂(γ : Measure ℝ)‖ ≤ (4*B/R)*(∫ z, |z|^(p+1) ∂(γ : Measure ℝ))
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hGauss (p+1)).const_mul (4*B/R)) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact abs_sub_comp_symmetricRealClip_le hB p hR hBound z
    have hClipLim := tendsto_integral_sq_ringWindowWeightedLogEdge_sub_gaussian
      m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount left gR w hD hw
    filter_upwards [hMom,hClipLim.eventually (Iio_mem_nhds (by positivity : 0 < ε/6))] with n hn hgR'
    let W : ℝ := (m n+2:ℕ)
    let E (x : Fin (k n+1) → ℝ) :=
      ringScaledLogEdgeWeightedAverage W (w n) g x-ringScaledLogEdgeWeightedAverage W (w n) gR x
    let T (x : Fin (k n+1) → ℝ) := ringScaledLogEdgeWeightedAverage W (w n) gR x-aR*wMean n
    let d := (aR-a)*wMean n
    have hGSq : d^2 ≤ c^2*M^2 := by
      have h : |d| ≤ c*M := by
        unfold d
        rw [abs_mul,mul_comm |aR-a|]
        exact (mul_le_mul (hMeanAbs n) hGaussErr (abs_nonneg _) hD).trans_eq (by dsimp [c]; ring)
      have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs d,mul_pow c M 2] at hh
    have hCl := integrable_and_integral_ringScaledLogEdgeWeightedAverage_sub_clip_sq_le
      (Nat.succ_pos (k n)) W (P n) (w n) hD (hw n) hg hB hR p hBound (fun j ↦ hn (left n) j)
    have hE : Integrable (fun x ↦ (E x)^2) (P n) ∧ (∫ x, (E x)^2 ∂P n) ≤ c^2*C := hCl
    have hTm : Measurable T := (measurable_ringScaledLogEdgeWeightedAverage W (w n) gR.continuous.measurable).sub_const _
    have hTI : Integrable (fun x ↦ (T x)^2) (P n) := by
      apply integrable_of_measurable_abs_le (M := (2*(D*‖gR‖))^2) (hTm.pow_const 2)
      intro x
      rw [abs_pow]
      have hRmean : |aR*wMean n| ≤ D*‖gR‖ := by
        rw [abs_mul,mul_comm |aR|]
        exact mul_le_mul (hMeanAbs n) haR (abs_nonneg _) hD
      have h := (abs_sub _ _).trans (add_le_add
        (abs_ringScaledLogEdgeWeightedAverage_le (Nat.succ_pos (k n)) W (w n) hD (hw n) hgR x) hRmean)
      rw [← two_mul] at h
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hS : ∀ x, (F n x)^2 ≤ 3*((E x)^2+(T x)^2+d^2) := by
      intro x
      have hEq : F n x = E x+T x+d := by dsimp [F,E,T,d]; ring
      rw [hEq]
      nlinarith only [sq_nonneg (E x-T x),sq_nonneg (E x-d),sq_nonneg (T x-d)]
    have hK : Integrable (fun x ↦ 3*((E x)^2+(T x)^2+d^2)) (P n) :=
      ((hE.1.add hTI).add (integrable_const _)).const_mul _
    have hFm : Measurable (F n) := (measurable_ringScaledLogEdgeWeightedAverage W (w n) hg.measurable).sub_const _
    have hFI : Integrable (fun x ↦ (F n x)^2) (P n) := by
      refine hK.mono' (hFm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hS x
    have h := integral_mono hFI hK hS
    have hET : Integrable (fun x ↦ (E x)^2+(T x)^2) (P n) := hE.1.add hTI
    rw [integral_const_mul,integral_add hET (integrable_const _),integral_add hE.1 hTI,
      integral_const,probReal_univ,one_smul] at h
    refine ⟨hFI,?_⟩
    change (∫ x, (T x)^2 ∂P n) < ε/6 at hgR'
    change 3*c^2*(C+M^2) < ε/2 at hSmall
    have hE' := hE.2
    nlinarith only [h,hE',hgR',hGSq,hSmall]
  refine ⟨(hUp 1 zero_lt_one).mono (fun _ h ↦ h.1),tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    exact Eventually.of_forall fun n ↦ hx.trans_le (integral_nonneg fun _ ↦ sq_nonneg _)
  · exact fun ε hε ↦ (hUp ε hε).mono fun _ h ↦ h.2

theorem tendsto_integral_sq_ringWindowEmpiricalLogEdge_polynomialGrowth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) {g : ℝ → ℝ} (hg : Continuous g) (p : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ x, |g x| ≤ B*(1+|x|^p)) :
    let γ := centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal
    let a := ∫ z, g z ∂(γ : Measure ℝ)
    Tendsto (fun n ↦
      ∫ x, (ringScaledLogEdgeAverage ((m n+2:ℕ):ℝ) g x-a)^2
        ∂(ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
          Measure (Fin (k n+1) → ℝ))) atTop (𝓝 0) := by
  have h := (eventually_integrable_and_tendsto_sq_ringWindowWeightedLogEdge_polynomialGrowth
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left hg p hB hBound
    (fun _ _ ↦ 1) zero_le_one (fun _ _ ↦ by norm_num)).2
  have hOne (n : ℕ) : (((k n+1:ℕ):ℝ)⁻¹)*(∑ _ : Fin (k n+1), (1:ℝ)) = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by positivity)
  simpa only [ringScaledLogEdgeWeightedAverage_one,hOne,mul_one] using h

theorem ringScaledLogEdgeAverage_sq_eq_logQuadraticVariation {L : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (x : Fin L → ℝ) :
    ringScaledLogEdgeAverage W (fun z ↦ z^2) x =
      (W/(L:ℝ))*(∑ j : Fin L, (Real.log (x (finRotate L j))-Real.log (x j))^2) := by
  simp_rw [ringScaledLogEdgeAverage,ringScaledLogMassEdge,mul_pow,Real.sq_sqrt hW,← Finset.mul_sum]
  ring

theorem tendsto_integral_sq_ringWindowMicroscopicLogQuadraticVariation_sub_variance
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) :
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let L := k n+1
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) L (left n) (U n) :
        Measure (Fin L → ℝ))
      ∫ x, ((W/(L:ℝ))*(∑ j : Fin L, (Real.log (x (finRotate L j))-Real.log (x j))^2)-
        nearOriginRingMicroscopicVariance)^2 ∂P) atTop (𝓝 0) := by
  have hBound (x : ℝ) : |x^2| ≤ 1*(1+|x|^2) := by
    rw [abs_of_nonneg (sq_nonneg _),sq_abs,one_mul]
    linarith
  have h := tendsto_integral_sq_ringWindowEmpiricalLogEdge_polynomialGrowth
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left
    (continuous_id.fun_pow 2) 2 zero_le_one hBound
  have hMean : (∫ z, z^2 ∂(centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal :
      Measure ℝ)) = nearOriginRingMicroscopicVariance := by
    change (∫ z, z^2 ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal) = _
    rw [integral_sq_gaussianReal_zero,Real.coe_toNNReal _ nearOriginRingMicroscopicVariance_pos.le]
  simp only [id_eq,hMean] at h
  refine h.congr fun n ↦ ?_
  simp_rw [ringScaledLogEdgeAverage_sq_eq_logQuadraticVariation (by positivity : (0:ℝ) ≤ ((m n+2:ℕ):ℝ))]

end NHBandPoisson
