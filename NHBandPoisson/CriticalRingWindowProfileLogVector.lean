module

public import NHBandPoisson.CriticalRingWindowClippedProfileVectorRefresh
public import NHBandPoisson.CriticalRingWindowMicroscopicLogMoments
public import NHBandPoisson.CriticalRingWindowMassIncrements

/-! Along every weak profile subsequence, the macroscopic mass path
and any finite microscopic log-increment vector have an independent
joint limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "Path" => C(unitInterval, ℝ)
local notation "E" => EuclideanSpace ℝ ι

def ringWindowMassProfileLogEdgeVectorProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ)
    (j : ι → Fin (k+1)) : ProbabilityMeasure (Path × E) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,ringPathScaledLogEdgeVector k (W:ℝ) j f))

set_option maxHeartbeats 11500000 in
theorem tendsto_integral_ringWindowProfileVector_refreshError_zero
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
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (d : ι → ℕ) (i : ι)
    {H : Path × E → ℝ} {K : ℝ≥0} {B : ℝ} (hH : LipschitzWith K H) (hHB : ∀ p, |H p| ≤ B) :
    Tendsto (fun n ↦ ∫ p, markedGaussianCoordinateRefreshTest nearOriginRingMicroscopicVariance.toNNReal i
      (nearOriginRingMicroscopicRegression d i) H p ∂
      (ringWindowMassProfileLogEdgeVectorProbability (W := m n+2) (k n) (left n) (U n)
        (fun j ↦ b n+Fin.ofNat (k n+1) (d j)) : Measure (Path × E))) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hHB (0,0))
  let P (n : ℕ) := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
  let X (n : ℕ) := ringPathScaledLogEdgeVector (k n) ((m n+2:ℕ):ℝ)
    (fun j ↦ b n+Fin.ofNat (k n+1) (d j))
  let G := markedGaussianCoordinateRefreshTest nearOriginRingMicroscopicVariance.toNNReal i
    (nearOriginRingMicroscopicRegression d i) H
  let V (n : ℕ) (f : Path) := G (f,X n f)
  have hG : Measurable G := measurable_markedGaussianCoordinateRefreshTest _ _ _ hH.continuous.measurable
  have hX (n : ℕ) : Measurable (X n) := measurable_ringPathScaledLogEdgeVector _ _ _
  have hGB (p : Path × E) : |G p| ≤ 2*B := abs_markedGaussianCoordinateRefreshTest_le _ _ _ hHB _
  have hR := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA zero_le_one hUpper r hr hr' hR U hU hSub hCount 2 0 0
  have hAd (n : ℕ) : (∫ p, G p ∂
      (ringWindowMassProfileLogEdgeVectorProbability (W := m n+2) (k n) (left n) (U n)
        (fun j ↦ b n+Fin.ofNat (k n+1) (d j)) : Measure (Path × E))) = ∫ f, V n f ∂P n := by
    change (∫ p, G p ∂(P n).map (fun f ↦ (f,X n f))) = _
    have hF : Measurable (fun f : Path ↦ (f,X n f)) := measurable_id.prodMk (hX n)
    exact integral_map hF.aemeasurable hG.aestronglyMeasurable
  suffices h : Tendsto (fun n ↦ ∫ f, V n f ∂P n) atTop (𝓝 0) from
    h.congr fun n ↦ (hAd n).symm
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hPow : Tendsto (fun x : ℝ ↦ x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hLim : Tendsto (fun x : ℝ ↦ (4*B/x^2)*C) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hPow).const_mul (4*B)).mul_const C
    simpa only [mul_zero,zero_mul,div_eq_mul_inv,Function.comp_def] using h
  obtain ⟨M,hM,hCut⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hLim.eventually (Iio_mem_nhds (by positivity : 0 < ε/2)))).exists
  have hClip := eventually_integral_ringWindow_clippedProfileVector_refreshError_le
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount b d i hM.le hB hH hHB (half_pos hε)
  filter_upwards [hMom,hClip] with n hn hcl
  let V' (f : Path) := G (clipRingMassPath M f,X n f)
  have hN : Integrable (fun f ↦ ‖f‖^2) (P n) ∧ (∫ f, ‖f‖^2 ∂P n) ≤ C := by
    have he : ringBlockMassJointMomentReadout (k n+1) 2 0 0 = fun f : Path ↦ ‖f‖^2 := by
      funext f
      simp only [ringBlockMassJointMomentReadout,pow_zero,mul_one]
    simpa only [he] using hn (left n)
  have hV : Measurable (V n) := hG.comp (measurable_id.prodMk (hX n))
  have hV' : Measurable V' := hG.comp
    ((lipschitzWith_clipRingMassPath M).continuous.measurable.prodMk (hX n))
  have hI : Integrable (V n) (P n) := integrable_of_measurable_abs_le hV (fun _ ↦ hGB _)
  have hI' : Integrable V' (P n) := integrable_of_measurable_abs_le hV' (fun _ ↦ hGB _)
  have hTail : |(∫ f, V n f ∂P n)-(∫ f, V' f ∂P n)| ≤ (4*B/M^2)*(∫ f, ‖f‖^2 ∂P n) := by
    rw [← integral_sub hI hI',← Real.norm_eq_abs,← integral_const_mul]
    refine norm_integral_le_of_norm_le (hN.1.const_mul _) (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hf : ‖f‖ ≤ M
    · simp only [V,V',clipRingMassPath_eq_self hf,sub_self,abs_zero]
      positivity
    · have hSq : M^2 ≤ ‖f‖^2 := pow_le_pow_left₀ hM.le (le_of_not_ge hf) 2
      calc
        _ ≤ 2*B+2*B := (abs_sub _ _).trans (add_le_add (hGB _) (hGB _))
        _ = (4*B/M^2)*M^2 := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by positivity)
  have h₁ := (hTail.trans (mul_le_mul_of_nonneg_left hN.2 (by positivity))).trans_lt hCut
  have h₂ : |∫ f, V' f ∂P n| ≤ ε/2 := hcl (left n)
  rw [Real.dist_eq,sub_zero]
  calc
    _ ≤ |(∫ f, V n f ∂P n)-(∫ f, V' f ∂P n)|+|∫ f, V' f ∂P n| := by
      simpa only [sub_add_cancel] using abs_add_le
        ((∫ f, V n f ∂P n)-(∫ f, V' f ∂P n)) (∫ f, V' f ∂P n)
    _ < ε := by linarith only [h₁,h₂]

set_option maxHeartbeats 10000000 in
theorem tendsto_ringWindowMassProfileLogEdgeVectorProbability_of_profileLimit
    [DecidableEq ι]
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
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (d : ι → ℕ)
    {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassProfileLogEdgeVectorProbability (W := m n+2) (k n) (left n) (U n)
      (fun j ↦ b n+Fin.ofNat (k n+1) (d j))) atTop
        (𝓝 (Q.prod (centeredMultivariateGaussianProbability (nearOriginRingMicroscopicCovariance d)))) := by
  let S := nearOriginRingMicroscopicCovariance d
  let σ := nearOriginRingMicroscopicVariance
  let j (n : ℕ) (a : ι) := b n+Fin.ofNat (k n+1) (d a)
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let X (n : ℕ) := ringPathScaledLogEdgeVector (k n) ((m n+2:ℕ):ℝ) (j n)
  let F (n : ℕ) (f : Path) := (f,X n f)
  let P (n : ℕ) := (μ n).map (F n)
  have hF (n : ℕ) : Measurable (F n) := measurable_id.prodMk (measurable_ringPathScaledLogEdgeVector _ _ _)
  obtain ⟨hS,hPhys⟩ := tendsto_ringWindowPhysicalScaledLogEdgeVector_near_origin
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount left b d
  have hP₁ : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 Q) := by
    refine hQ.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    change (μ n : Measure Path) = ((μ n : Measure Path).map (F n)).map Prod.fst
    rw [Measure.map_map measurable_fst (hF n)]
    exact Measure.map_id.symm
  have hP₂ : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 (centeredMultivariateGaussianProbability S)) := by
    refine hPhys.congr' ?_
    filter_upwards [hCount] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    let T (f : Path) (a : Fin (k n+1)) := f (quadraticRingSiteTime a)
    let J := ringPhysicalScaledLogEdgeVector ((m n+2:ℕ):ℝ) (j n)
    have hT : Measurable T := Measurable.of_eval fun a ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime a)
    have hJ : Measurable J := measurable_ringPhysicalScaledLogEdgeVector _ _
    have hMap := congrArg ProbabilityMeasure.toMeasure
      (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) (left n)
        (hU n) (fun z hz ↦ (hSub n z hz).trans (hr' n)) hn)
    simp only [ProbabilityMeasure.toMeasure_map] at hMap
    change (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
      Measure (Fin (k n+1) → ℝ)).map J = ((μ n : Measure Path).map (F n)).map Prod.snd
    rw [← hMap]
    change ((μ n : Measure Path).map T).map J = ((μ n : Measure Path).map (F n)).map Prod.snd
    rw [Measure.map_map hJ hT,Measure.map_map measurable_snd (hF n)]
    rfl
  have hσ : 0 < σ := nearOriginRingMicroscopicVariance_pos
  have hσR : (σ.toNNReal : ℝ) = σ := Real.coe_toNNReal _ hσ.le
  have hσP : 0 < σ.toNNReal := by
    have h : 0 < (σ.toNNReal : ℝ) := hσR.symm ▸ hσ
    exact_mod_cast h
  have hDiag (i : ι) : S i i = (σ.toNNReal:ℝ) := by
    rw [hσR]
    simp [S,nearOriginRingMicroscopicCovariance,σ]
  have hA₁ (i a : ι) : nearOriginRingMicroscopicRegression d i a = S i a/(σ.toNNReal:ℝ) := by
    rw [hσR]
    change _ = σ*nearOriginRingMicroscopicRegression d i a/σ
    rw [mul_div_cancel_left₀ _ hσ.ne']
  have hOne (i : ι) : nearOriginRingMicroscopicRegression d i i = 1 := by simp [nearOriginRingMicroscopicRegression]
  exact tendsto_prod_multivariateGaussian_of_asymptotic_markedCoordinateRefresh P Q σ.toNNReal hσP
    S hS hDiag (nearOriginRingMicroscopicRegression d) hA₁ hOne hP₁ hP₂
    (fun i {_} {_} {_} hH hHB ↦ tendsto_integral_ringWindowProfileVector_refreshError_zero
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b d i hH hHB)

end NHBandPoisson
