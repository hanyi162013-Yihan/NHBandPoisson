module

public import NHBandPoisson.CriticalRingMesoscopicArcVectorRefresh
public import NHBandPoisson.RingWindowSignedKernelIntegral
public import NHBandPoisson.CriticalRingExpectedGridMoments
public import NHBandPoisson.CriticalRingWindowMassIncrements

/-! The log-mass vector in a growing arc is asymptotically
independent of the full macroscopic mass profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Matrix

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "Path" => C(unitInterval, ℝ)
local notation "E" => EuclideanSpace ℝ ι

local notation "σ" => Real.toNNReal (3/2:ℝ)

set_option maxHeartbeats 9000000 in
theorem eventually_integral_ringWindow_clippedProfileArcLogMassChordVector_refreshError_le [DecidableEq ι]
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (hBlock : Tendsto b atTop atTop)
    (hRate : Tendsto (fun n ↦ (b n:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (s j : ∀ n, ι → Fin (k n+1)) (hj : ∀ n a, 0 < (j n a).val) (hShort : ∀ n a, (j n a).val ≤ b n)
    (t : ι → ℝ) (ht : ∀ a, 0 < t a)
    (hTime : ∀ a, Tendsto (fun n ↦ ((j n a).val:ℝ)/(b n:ℝ)) atTop (𝓝 (t a)))
    (O : Matrix ι ι ℝ)
    (hOverlap : ∀ i a, Tendsto (fun n ↦
      ((ringArcBonds (s n i) (j n i) ∩ ringArcBonds (s n a) (j n a)).card:ℝ)/(b n:ℝ))
        atTop (𝓝 (O i a))) (i : ι)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × E → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHB : ∀ p, |H p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure Path)
      |∫ f, markedGaussianCoordinateRefreshTest σ i
        (mesoscopicArcNormalizedRegression t O i) H
        (clipRingMassPath M f,ringPathScaledArcLogMassChordVector (k n) ((m n+2:ℕ):ℝ) (s n) (j n) f) ∂P| ≤ ε := by
  let a := mesoscopicArcNormalizedRegression t O i
  let G := markedGaussianCoordinateRefreshTest σ i a H
  let V (n : ℕ) (f : Path) := G (clipRingMassPath M f,ringPathScaledArcLogMassChordVector (k n) ((m n+2:ℕ):ℝ) (s n) (j n) f)
  let F (n : ℕ) := markedRingScaledBlockMassReadout (W := m n+2) (k n)
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let D (n : ℕ) (z : ℂ) := ∫ P, V n (F n P) ∂rightPointwiseEigenlineKernel (m n+1) (k n) z
  have hG : Measurable G := measurable_markedGaussianCoordinateRefreshTest _ _ _ hH.continuous.measurable
  have hV (n : ℕ) : Measurable (V n) := hG.comp
    ((lipschitzWith_clipRingMassPath M).continuous.measurable.prodMk (measurable_ringPathScaledArcLogMassChordVector _ _ _ _))
  have hS (n : ℕ) : (S n).Nonempty :=
    ⟨0,by change ‖(0:ℂ)‖ ≤ r n; simpa only [norm_zero] using hr n⟩
  have hAll (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) : Tendsto (fun n ↦ D n (z n)) atTop (𝓝 0) := by
    have hE := tendsto_length_mul_norm_sq_of_disk (fun n ↦ show ‖z n‖ ≤ r n from hz n) hRadius
    have hq : Tendsto (fun n ↦ ‖z n‖^2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hE
      exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_pos (k n))
    let x (n : ℕ) := if ‖z n‖^2 ≤ 1-(1/2:ℝ) then z n else 0
    have hx (n : ℕ) : ‖x n‖^2 ≤ 1-(1/2:ℝ) := by
      unfold x
      split_ifs with h
      · exact h
      · norm_num
    have heq : x =ᶠ[atTop] z := by
      filter_upwards [hq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1-1/2))] with n hn
      exact ite_eq_left (show ‖z n‖^2 ≤ 1-(1/2:ℝ) from hn.le)
    have hE' : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖x n‖^2) atTop (𝓝 0) := by
      apply hE.congr'
      filter_upwards [heq] with n hn
      rw [hn]
    have h := tendsto_integral_rightKernel_clippedProfile_arcLogMassChordVector_refreshError_zero
      m k x hk hWidth hx hA₀ hA hLower hUpper hE' b hb hBlock hRate s j hj hShort t ht hTime O hOverlap i hM hB hH hHB
    change Tendsto (fun n ↦ D n (x n)) atTop (𝓝 0) at h
    exact h.congr' (heq.mono fun n hn ↦ congrArg (D n) hn)
  have hForall := eventually_forall_mem_of_tendsto_along_selections S hS D 0 hAll
    (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hForall,hCount] with n hn hPos left
  have hUnif (z : ℂ) (hz : ‖z‖ ≤ r n) : |D n z| ≤ ε := by
    have h := Metric.mem_ball.mp (hn z hz)
    rw [Real.dist_eq,sub_zero] at h
    exact h.le
  exact abs_integral_ringWindowMarkProbability_le_of_uniform_rightKernel (hk n) _ left
    (hU n) hPos (hSub n) (measurable_markedRingScaledBlockMassReadout _ _) (hV n)
    (mul_nonneg (by norm_num) hB) hε.le
    (fun _ ↦ abs_markedGaussianCoordinateRefreshTest_le _ _ _ hHB _) hUnif

def ringWindowMassProfileArcLogMassChordVectorProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ)
    (s j : ι → Fin (k+1)) : ProbabilityMeasure (Path × E) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,ringPathScaledArcLogMassChordVector k (W:ℝ) s j f))

set_option maxHeartbeats 11500000 in
theorem tendsto_integral_ringWindowProfileArcLogMassChordVector_refreshError_zero [DecidableEq ι]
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
    (left : ℕ → Bool)
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (hBlock : Tendsto b atTop atTop)
    (hRate : Tendsto (fun n ↦ (b n:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (s j : ∀ n, ι → Fin (k n+1)) (hj : ∀ n a, 0 < (j n a).val) (hShort : ∀ n a, (j n a).val ≤ b n)
    (t : ι → ℝ) (ht : ∀ a, 0 < t a)
    (hTime : ∀ a, Tendsto (fun n ↦ ((j n a).val:ℝ)/(b n:ℝ)) atTop (𝓝 (t a)))
    (O : Matrix ι ι ℝ)
    (hOverlap : ∀ i a, Tendsto (fun n ↦
      ((ringArcBonds (s n i) (j n i) ∩ ringArcBonds (s n a) (j n a)).card:ℝ)/(b n:ℝ))
        atTop (𝓝 (O i a))) (i : ι)
    {H : Path × E → ℝ} {K : ℝ≥0} {B : ℝ} (hH : LipschitzWith K H) (hHB : ∀ p, |H p| ≤ B) :
    Tendsto (fun n ↦ ∫ p, markedGaussianCoordinateRefreshTest σ i
      (mesoscopicArcNormalizedRegression t O i) H p ∂
      (ringWindowMassProfileArcLogMassChordVectorProbability (W := m n+2) (k n) (left n) (U n)
        (s n) (j n) : Measure (Path × E))) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hHB (0,0))
  let P (n : ℕ) := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
  let X (n : ℕ) := ringPathScaledArcLogMassChordVector (k n) ((m n+2:ℕ):ℝ)
    (s n) (j n)
  let G := markedGaussianCoordinateRefreshTest σ i
    (mesoscopicArcNormalizedRegression t O i) H
  let V (n : ℕ) (f : Path) := G (f,X n f)
  have hG : Measurable G := measurable_markedGaussianCoordinateRefreshTest _ _ _ hH.continuous.measurable
  have hX (n : ℕ) : Measurable (X n) := measurable_ringPathScaledArcLogMassChordVector _ _ _ _
  have hGB (p : Path × E) : |G p| ≤ 2*B := abs_markedGaussianCoordinateRefreshTest_le _ _ _ hHB _
  have hR := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA zero_le_one hUpper r hr hr' hR U hU hSub hCount 2 0 0
  have hAd (n : ℕ) : (∫ p, G p ∂
      (ringWindowMassProfileArcLogMassChordVectorProbability (W := m n+2) (k n) (left n) (U n)
        (s n) (j n) : Measure (Path × E))) = ∫ f, V n f ∂P n := by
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
  have hClip := eventually_integral_ringWindow_clippedProfileArcLogMassChordVector_refreshError_le
    m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount b hb hBlock hRate
    s j hj hShort t ht hTime O hOverlap i hM.le hB hH hHB (half_pos hε)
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
theorem tendsto_ringWindowMassProfileArcLogMassChordVectorProbability_of_profileLimit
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
    (left : ℕ → Bool)
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (hBlock : Tendsto b atTop atTop)
    (hRate : Tendsto (fun n ↦ (b n:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (s j : ∀ n, ι → Fin (k n+1)) (hj : ∀ n a, 0 < (j n a).val) (hShort : ∀ n a, (j n a).val ≤ b n)
    (t : ι → ℝ) (ht : ∀ a, 0 < t a)
    (hTime : ∀ a, Tendsto (fun n ↦ ((j n a).val:ℝ)/(b n:ℝ)) atTop (𝓝 (t a)))
    (O : Matrix ι ι ℝ)
    (hOverlap : ∀ i a, Tendsto (fun n ↦
      ((ringArcBonds (s n i) (j n i) ∩ ringArcBonds (s n a) (j n a)).card:ℝ)/(b n:ℝ))
        atTop (𝓝 (O i a)))
    {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassProfileArcLogMassChordVectorProbability (W := m n+2) (k n) (left n) (U n)
      (s n) (j n)) atTop
        (𝓝 (Q.prod (centeredMultivariateGaussianProbability (normalizedMesoscopicArcCovariance t O)))) := by
  let S := normalizedMesoscopicArcCovariance t O
  let v : ℝ := 3/2
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let X (n : ℕ) := ringPathScaledArcLogMassChordVector (k n) ((m n+2:ℕ):ℝ) (s n) (j n)
  let F (n : ℕ) (f : Path) := (f,X n f)
  let P (n : ℕ) := (μ n).map (F n)
  have hF (n : ℕ) : Measurable (F n) := measurable_id.prodMk (measurable_ringPathScaledArcLogMassChordVector _ _ _ _)
  obtain ⟨hS,hPhys⟩ := tendsto_ringWindowPhysicalScaledArcLogMassChordVector_near_origin
    m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount left b hb hBlock hRate
    s j hj hShort t ht hTime O hOverlap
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
    let J := ringPhysicalScaledArcLogMassChordVector ((m n+2:ℕ):ℝ) (s n) (j n)
    have hT : Measurable T := Measurable.of_eval fun a ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime a)
    have hJ : Measurable J := measurable_ringPhysicalScaledArcLogMassChordVector _ _ _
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
  have hσ : 0 < v := by norm_num [v]
  have hσR : (σ : ℝ) = v := Real.coe_toNNReal _ hσ.le
  have hσP : 0 < σ := by
    have h : 0 < (σ : ℝ) := hσR.symm ▸ hσ
    exact_mod_cast h
  have hO (i : ι) : O i i = t i := by
    apply tendsto_nhds_unique (hOverlap i i)
    simpa only [Finset.inter_self,card_ringArcBonds] using hTime i
  have hDiag (i : ι) : S i i = (σ : ℝ) := by
    rw [hσR]
    exact normalizedMesoscopicArcCovariance_diag t O i (ht i) (hO i)
  have hA₁ (i a : ι) : mesoscopicArcNormalizedRegression t O i a = S i a/(σ : ℝ) := by
    rw [hσR]
    rfl
  have hOne (i : ι) : mesoscopicArcNormalizedRegression t O i i = 1 := by
    rw [mesoscopicArcNormalizedRegression,normalizedMesoscopicArcCovariance_diag t O i (ht i) (hO i)]
    norm_num
  exact tendsto_prod_multivariateGaussian_of_asymptotic_markedCoordinateRefresh P Q σ hσP
    S hS hDiag (mesoscopicArcNormalizedRegression t O) hA₁ hOne hP₁ hP₂
    (fun i {_} {_} {_} hH hHB ↦ tendsto_integral_ringWindowProfileArcLogMassChordVector_refreshError_zero
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left
      b hb hBlock hRate s j hj hShort t ht hTime O hOverlap i hH hHB)

end NHBandPoisson
