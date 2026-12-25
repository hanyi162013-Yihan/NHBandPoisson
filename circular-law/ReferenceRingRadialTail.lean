module

public import ReferenceRingCircularLaw
public import EllipticLaw.Appendix.BoundedLipschitzSeparation
public import NHBandPoisson.CrossoverRankOneSpectralDensity
public import NHBandPoisson.CrossoverRankOneMarkedPalm
public import NHBandPoisson.CrossoverRankOneMicroscopicPalmBound
public import NHBandPoisson.CrossoverRankOnePalmLogarithmicCount
public import NHBandPoisson.CrossoverPalmDensityCalibration
public import NHBandPoisson.CrossoverRankOneCofactorLocation

/-! Extract the positive outer spectral mass from the Gaussian circular
limit and discharge the remaining input to the bulk lower bound. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric PeriodicBands EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal Topology ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem integral_expectedSpectrum_bounded (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ]
    (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ w, f w ∂expectedSpectrum μ)=∫ A, ∑ j, f (orderedEigenvalues A j) ∂μ := by
  let e (j : Fin (Fintype.card (Site W ℓ))) (A : BandMatrix W ℓ) := orderedEigenvalues A j
  have hE (j : Fin (Fintype.card (Site W ℓ))) : Measurable (e j) :=
    measurable_orderedEigenvalues.eval (a := j)
  have hI (j : Fin (Fintype.card (Site W ℓ))) : Integrable f (μ.map (e j)) := f.integrable _
  have hI' (j : Fin (Fintype.card (Site W ℓ))) : Integrable (fun A ↦ f (e j A)) μ :=
    (integrable_map_measure f.continuous.measurable.aestronglyMeasurable (hE j).aemeasurable).mp (hI j)
  unfold expectedSpectrum
  rw [integral_finsetSum_measure (fun j _ ↦ hI j),integral_finsetSum _ (fun j _ ↦ hI' j)]
  exact Finset.sum_congr rfl (fun j _ ↦ integral_map (hE j).aemeasurable f.continuous.measurable.aestronglyMeasurable)

private theorem integral_flatRingSample_empirical (hW : 0<W) (hℓ : 0<ℓ) (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ x, ∫ z, f z ∂empiricalEigenvalueMeasure (flatRingSample W ℓ x)
      ∂Measure.pi (fun _ : Fin (W*ℓ) × Fin (W*ℓ) ↦ circularGaussian (1/2)))=
        (∫ z, f z ∂expectedSpectrum (matrixLaw W ℓ))/((W*ℓ:ℕ):ℝ) := by
  letI : Nonempty (Fin (W*ℓ)) := Fin.pos_iff_nonempty.mp (Nat.mul_pos hW hℓ)
  let e := ringSiteEquivFin W ℓ
  let A := flatRingSample W ℓ
  let M (B : BandMatrix W ℓ) := Matrix.reindex e e B
  let F (B : Matrix (Fin (W*ℓ)) (Fin (W*ℓ)) ℂ) := ∫ z, f z ∂empiricalEigenvalueMeasure B
  have hF : Measurable F := measurable_integral_empiricalEigenvalueMeasure f
  have hA : Measurable A := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply (i,j)).const_mul _
  have hM : Measurable M := (continuous_id.matrix_submatrix e.symm e.symm).measurable
  have hEq (B : BandMatrix W ℓ) : F (M B)=(∑ j, f (orderedEigenvalues B j))/((W*ℓ:ℕ):ℝ) := by
    unfold F
    rw [integral_empiricalEigenvalueMeasure,show (M B).charpoly=B.charpoly from Matrix.charpoly_reindex e B,
      ← orderedEigenvalues_multiset,Fintype.card_fin]
    congr 1
    change (List.map f (List.ofFn (orderedEigenvalues B))).sum=_
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  change (∫ x, F (A x) ∂Measure.pi (fun _ ↦ circularGaussian (1/2)))=_
  rw [← integral_map hA.aemeasurable hF.aestronglyMeasurable,
    ← matrixLaw_map_reindex_eq_flatRingSample hW,integral_map hM.aemeasurable hF.aestronglyMeasurable]
  change (∫ B, F (M B) ∂matrixLaw W ℓ)=_
  simp_rw [hEq]
  rw [integral_div,integral_expectedSpectrum_bounded]

theorem tendsto_ringGaussian_expectedSpectrum_test
    (W L : ℕ → ℕ) (hW : ∀ n, 0<W n) (hL : ∀ n, 3≤L n) (hWidth : Tendsto W atTop atTop)
    (f : BoundedLipschitzTest ℂ) :
    Tendsto (fun n ↦ (∫ z, f.val z ∂expectedSpectrum (matrixLaw (W n) (L n)))/
      ((W n*L n:ℕ):ℝ)) atTop (𝓝 (∫ z, f.val z ∂diskProbabilityMeasure 1)) := by
  let D := ∫ z, f.val z ∂diskProbabilityMeasure 1
  let P := ringGaussianVarianceProfile W L hW hL hWidth
  let Ω (n : ℕ) := Fin (W n*L n) × Fin (W n*L n) → ℂ
  let μ (n : ℕ) : Measure (Ω n) := Measure.pi (fun _ ↦ circularGaussian (1/2))
  let A (n : ℕ) : Ω n → Matrix (Fin (W n*L n)) (Fin (W n*L n)) ℂ := flatRingSample (W n) (L n)
  let E (n : ℕ) (x : Ω n) := empiricalEigenvalueMeasure (A n x)
  let F (n : ℕ) (x : Ω n) := ∫ z, f.val z ∂E n x
  let H (n : ℕ) (x : Ω n) := boundedLipschitzDist (E n x) (diskProbabilityMeasure 1)
  have hMean := tendsto_ringGaussian_flat_mean_spectral_distance W L hW hL hWidth
  have hFin (n : ℕ) : 0<L n := zero_lt_three.trans_le (hL n)
  have hLe (n : ℕ) : |(∫ x, F n x ∂μ n)-D|≤∫ x, H n x ∂μ n := by
    letI : Nonempty (Fin (W n*L n)) := Fin.pos_iff_nonempty.mp (Nat.mul_pos (hW n) (hFin n))
    letI := diskProbabilityMeasure_probability zero_lt_one
    have hA : Measurable (A n) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply (i,j)).const_mul _
    have hF : Measurable (F n) := (measurable_integral_empiricalEigenvalueMeasure f.val).comp hA
    have hI : Integrable (F n) (μ n) := (integrable_const (μ:=μ n) (1:ℝ)).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (f.val.norm_integral_le_norm (E n x)).trans f.property.1)
    have hH : Integrable (H n) (μ n) := by
      have h := complex_empirical_boundedLipschitz_integrable
        (P.positive n) (fun _ ↦ unitCircularGaussianLaw) (P.S n)
      simp_rw [show ∀ x, complexVarianceProfileMatrix (P.S n) 0 x=flatRingSample (W n) (L n) x
        from complexVarianceProfileMatrix_ringGaussian_eq W L hW hL hWidth n] at h
      exact h
    have hD : (∫ _ : Ω n, D ∂μ n)=D := by simp
    rw [← hD,← integral_sub hI (integrable_const D),← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hH
        (ae_of_all _ fun x ↦ by
          change ‖F n x-D‖≤H n x
          rw [Real.norm_eq_abs]
          exact integral_diff_le_boundedLipschitzDist (E n x) (diskProbabilityMeasure 1) f))
  have hF : Tendsto (fun n ↦ ∫ x, F n x ∂μ n) atTop (𝓝 D) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hMean
    rw [Real.norm_eq_abs]
    exact hLe n
  exact hF.congr fun n ↦ integral_flatRingSample_empirical (hW n) (hFin n) f.val

/-- The one-point intensity conclusion of Theorem 16.1 at moving bulk sources. -/
theorem tendsto_crossoverRankOneSpectralDensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ → ℕ)
    (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (a : ℕ → ℂ) (x : ℂ) (hx : ‖x‖<1) (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n ↦ crossoverRankOneSpectralDensity (l n) (k n) (a n)/
      (crossoverRankOneRingSize (l n) (k n):ℝ)) atTop (𝓝 Real.pi⁻¹) := by
  refine tendsto_crossoverRankOneSpectralDensity_of_weak hτ l k hl hk hLen hAspect ?_ a x hx ha
  intro φ hφ _ hSub hBd
  let b := BoundedContinuousFunction.mkOfBound (⟨φ,hφ.continuous⟩ : C(ℂ,ℝ)) 1 (fun s t ↦ by
    change dist (φ s) (φ t)≤1
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith only [(hBd s).1,(hBd t).2],
      by linarith only [(hBd s).2,(hBd t).1]⟩)
  let f : BoundedLipschitzTest ℂ :=
    ⟨b,(BoundedContinuousFunction.norm_le zero_le_one).mpr (fun z ↦ by
      change ‖φ z‖≤1
      rw [Real.norm_of_nonneg (hBd z).1]
      exact (hBd z).2),hφ⟩
  have hW : Tendsto (fun n ↦ 1+k n) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hk
  have h := tendsto_ringGaussian_expectedSpectrum_test (fun n ↦ 1+k n) (fun n ↦ l n+1)
    (fun n ↦ by omega) hLen hW f
  have hI : (∫ z, f.val z ∂diskProbabilityMeasure 1)=Real.pi⁻¹*∫ z, φ z := by
    rw [integral_diskProbabilityMeasure zero_lt_one]
    change (∫ z in Metric.ball (0:ℂ) 1,φ z)/(Real.pi*(1:ℝ)^2)=_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [one_pow,mul_one,div_eq_inv_mul]
    · intro z hz
      by_contra hφz
      exact hz (hSub (subset_closure (show z∈Function.support φ from hφz)))
  rw [hI] at h
  refine h.congr fun n ↦ ?_
  simp only [crossoverRankOneRingSize,Nat.mul_comm (1+k n) (l n+1)]
  rfl

theorem eventually_isProbabilityMeasure_crossoverRankOneCenterCofactorLocationLaw
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ → ℕ)
    (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    ∀ᶠ n in atTop, let d := crossoverRankOneRingLayout (l n) (k n)
      let q := schurFlagRingPivots d (by omega : 1≤1+k n)
      IsProbabilityMeasure (crossoverRankOneCenterCofactorLocationLaw d q) := by
  have h := tendsto_crossoverRankOneSpectralDensity hτ l k hl hk hLen hAspect
    (fun _ ↦ 0) 0 (by simp) tendsto_const_nhds
  filter_upwards [h.eventually (Ioi_mem_nhds (inv_pos.mpr Real.pi_pos))] with n hn
  apply isProbabilityMeasure_crossoverRankOneCenterCofactorLocationLaw_of_density_ne_zero
  intro hz
  change 0<crossoverRankOneSpectralDensity (l n) (k n) 0/
    (crossoverRankOneRingSize (l n) (k n):ℝ) at hn
  rw [hz,zero_div] at hn
  exact (lt_irrefl (0:ℝ)) hn

/-- The crossover intensity and interpolated right-eigenline Palm profile
at a moving bulk center, as stated in Theorem 16.1. -/
theorem theorem16_1
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ → ℕ)
    (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (a : ℕ → ℂ) (x : ℂ) (hx : ‖x‖<1) (ha : Tendsto a atTop (𝓝 x)) :
    let T := (3*τ/(2*(1-‖x‖^2))).toNNReal
    let μ (n : ℕ) := crossoverRankOneHaarLatticePalmMeasure
      (crossoverRankOneRingLayout (l n) (k n))
      (schurFlagRingPivots (crossoverRankOneRingLayout (l n) (k n)) (by omega : 1≤1+k n)) (a n)
    Tendsto (fun n ↦ crossoverRankOneSpectralDensity (l n) (k n) (a n)/
      (crossoverRankOneRingSize (l n) (k n):ℝ)) atTop (𝓝 Real.pi⁻¹) ∧
    (∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) ∧
    ∀ g : C(unitInterval,ℝ) → ℂ, Continuous g → ∀ {M : ℝ}, 0≤M → (∀ p, ‖g p‖≤M) →
      Tendsto (fun n ↦ ∫ p,g p ∂μ n) atTop (𝓝 (∫ p,g p ∂crossoverRankOnePalmProfileLaw T)) := by
  intro T μ
  have hIntensity := tendsto_crossoverRankOneSpectralDensity hτ l k hl hk hLen hAspect a x hx ha
  refine ⟨hIntensity,?_,?_⟩
  · have hEvent : ∀ᶠ n in atTop, 0<crossoverRankOneSpectralDensity (l n) (k n) (a n)/
          (crossoverRankOneRingSize (l n) (k n):ℝ) :=
        hIntensity.eventually (Ioi_mem_nhds (inv_pos.mpr Real.pi_pos))
    filter_upwards [hEvent] with n hn
    apply isProbabilityMeasure_crossoverRankOneHaarLatticePalmMeasure_of_density_ne_zero
    intro hz
    rw [hz,zero_div] at hn
    exact (lt_irrefl (0:ℝ)) hn
  · intro g hg M hM hB
    let δ := (1-‖x‖^2)/2
    have hxq : ‖x‖^2<1 := by nlinarith only [norm_nonneg x,hx]
    have hδ : 0<δ := half_pos (sub_pos.mpr hxq)
    have hδ₁ : δ≤1 := by unfold δ; nlinarith only [sq_nonneg ‖x‖]
    have hA : δ<1-‖x‖^2 := half_lt_self (sub_pos.mpr hxq)
    let b (n : ℕ) := if δ≤1-‖a n‖^2 then a n else x
    have hb : b=ᶠ[atTop] a := by
      have h : Continuous (fun z : ℂ ↦ 1-‖z‖^2) := continuous_const.sub (continuous_norm.pow 2)
      have hEvent : ∀ᶠ n in atTop, δ<1-‖a n‖^2 :=
        ((h.tendsto x).comp ha).eventually (Ioi_mem_nhds hA)
      filter_upwards [hEvent] with n hn
      exact ite_eq_left hn.le
    have hbLim : Tendsto b atTop (𝓝 x) := ha.congr' hb.symm
    have hBulk (n : ℕ) : δ≤1-‖b n‖^2 := by unfold b; split_ifs; assumption; exact hA.le
    have hP := tendsto_crossoverRankOneHaarLatticePalmMeasure_test hδ hδ₁ hτ b x hbLim
      hA.le hBulk l k hl hk hLen hAspect g hg hM hB
    refine hP.congr' ?_
    filter_upwards [hb] with n hn
    unfold μ
    rw [hn]

private theorem reference_test_exists (r : ℝ) (hr : 0≤r) (hr' : r<1) :
    ∃ f : BoundedLipschitzTest ℂ,
      (∀ z : ℂ, 0≤f.val z) ∧ (∀ z : ℂ, ‖z‖≤r → f.val z=0) ∧
      0<∫ z, f.val z ∂diskProbabilityMeasure 1 := by
  let θ := (1-r)/8
  let a := ((r+1)/2:ℝ)
  let c := (a:ℂ)
  let S := Metric.ball c θ
  have hθ : 0<θ := by unfold θ; linarith
  have hθ' : θ≤1 := by unfold θ; linarith
  have ha : 0<a := by unfold a; linarith
  have hc : ‖c‖=a := by unfold c; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  let f : BoundedLipschitzTest ℂ :=
    ⟨distanceRamp S θ,(distanceRamp_norm_le hθ.le S).trans hθ',distanceRamp_lipschitz S θ⟩
  have hS : MeasurableSet S := isOpen_ball.measurableSet
  have hSball : S⊆Metric.ball (0:ℂ) 1 := by
    intro z hz
    have hz' : dist z c<θ := hz
    have h := dist_triangle z c 0
    rw [dist_zero_right,dist_zero_right,hc] at h
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [θ,a] at *
    linarith
  have hST : thickening θ S⊆{z : ℂ | r<‖z‖} := by
    intro z hz
    obtain ⟨u,hu,hd⟩ := mem_thickening_iff.mp hz
    have hdu : dist u c<θ := hu
    have h' := dist_triangle c z 0
    have h'' := dist_triangle z u c
    rw [dist_zero_right,dist_zero_right,hc,dist_comm c z] at h'
    change r<‖z‖
    dsimp [θ,a] at *
    linarith
  have hMass : 0<(diskProbabilityMeasure 1).real S := by
    unfold Measure.real diskProbabilityMeasure
    rw [Measure.smul_apply,Measure.restrict_apply hS,Set.inter_eq_left.mpr hSball,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity)]
    exact mul_pos (inv_pos.mpr (by positivity)) (ENNReal.toReal_pos
      (Metric.measure_ball_pos volume c hθ).ne' measure_ball_lt_top.ne)
  letI := diskProbabilityMeasure_probability zero_lt_one
  refine ⟨f,fun z ↦ distanceRamp_nonneg S θ z,?_,?_⟩
  · intro z hz
    exact distanceRamp_eq_zero_of_notMem_thickening ⟨c,mem_ball_self hθ⟩
      (fun h ↦ (not_lt_of_ge hz) (hST h))
  · exact (mul_pos hθ hMass).trans_le (distanceRamp_integral_lower _ hS hθ.le)

set_option maxHeartbeats 1200000 in
theorem referenceRingRadialTail_gaussian {δ : ℝ} (hδ : 0<δ) :
    ReferenceRingRadialTail δ := by
  let r := Real.sqrt (1-δ)
  have hr : 0≤r := Real.sqrt_nonneg _
  have hr' : r<1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; linarith)
  obtain ⟨f,hf₀,hfSupp,hD⟩ := reference_test_exists r hr hr'
  let D := ∫ z, f.val z ∂diskProbabilityMeasure 1
  have hD' : 0<D := hD
  letI := diskProbabilityMeasure_probability zero_lt_one
  let U : Set ℂ := {w | r<‖w‖}
  have hU : MeasurableSet U := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hDominates (W ℓ : ℕ) :
      (∫ z, f.val z ∂expectedSpectrum (matrixLaw W ℓ))≤
        (expectedSpectrum (matrixLaw W ℓ)).real U := by
    let μ := expectedSpectrum (matrixLaw W ℓ)
    letI : IsFiniteMeasure μ := by
      unfold μ expectedSpectrum
      infer_instance
    have h := integral_mono (f.val.integrable μ) ((integrable_const (1:ℝ)).indicator hU)
      (g := U.indicator (fun _ ↦ (1:ℝ))) (fun z ↦ by
        by_cases hz : z∈U
        · rw [Set.indicator_of_mem hz]
          exact (f.val.apply_le_norm z).trans f.property.1
        · rw [Set.indicator_of_notMem hz,hfSupp z (le_of_not_gt hz)])
    rw [integral_indicator_const _ hU,smul_eq_mul,mul_one] at h
    exact h
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
    (tendsto_referenceRing_flat_mean_spectral_distance.eventually (gt_mem_nhds (show 0<D/2 by positivity)))
  refine ⟨D/2,by positivity,eventually_atTop.mpr ⟨n₀+3,?_⟩⟩
  intro W hW
  let n := W-3
  have hn : n₀≤n := by omega
  have hWn : referenceRingWidth n=W := by unfold referenceRingWidth n; omega
  let b := referenceRingWidth n
  let ℓ := referenceRingBlocks n
  have hb : 0<b := referenceRingWidth_pos n
  have hℓ : 0<ℓ := zero_lt_three.trans_le (three_le_referenceRingBlocks n)
  let Ω := Fin (b*ℓ) × Fin (b*ℓ) → ℂ
  let μ : Measure Ω := Measure.pi (fun _ ↦ circularGaussian (1/2))
  let A : Ω → Matrix (Fin (b*ℓ)) (Fin (b*ℓ)) ℂ := flatRingSample b ℓ
  let E (x : Ω) := empiricalEigenvalueMeasure (A x)
  let F (x : Ω) := ∫ z, f.val z ∂E x
  let H (x : Ω) := boundedLipschitzDist (E x) (diskProbabilityMeasure 1)
  have hH : Integrable H μ := by
    have h := complex_empirical_boundedLipschitz_integrable
      (referenceRingProfile.positive n) (fun _ ↦ unitCircularGaussianLaw) (referenceRingProfile.S n)
    simp_rw [complexVarianceProfileMatrix_referenceRing_eq] at h
    exact h
  letI : Nonempty (Fin (b*ℓ)) := Fin.pos_iff_nonempty.mp (Nat.mul_pos hb hℓ)
  have hA : Measurable A := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply (i,j)).const_mul _
  have hF : Measurable F := (measurable_integral_empiricalEigenvalueMeasure f.val).comp hA
  have hIF : Integrable F μ := (integrable_const (μ:=μ) (1:ℝ)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (f.val.norm_integral_le_norm (E x)).trans f.property.1)
  have hPoint (x : Ω) : D≤F x+H x := by
    have h := integral_diff_le_boundedLipschitzDist (E x) (diskProbabilityMeasure 1) f
    change |F x-D|≤H x at h
    linarith only [(abs_le.mp h).1]
  have hInt := integral_mono (integrable_const (μ:=μ) D) (hIF.add hH) hPoint
  rw [integral_const,probReal_univ,one_smul] at hInt
  change D≤∫ x, F x+H x ∂μ at hInt
  rw [integral_add hIF hH] at hInt
  have hSmall : (∫ x, H x ∂μ)<D/2 := hn₀ n hn
  have hLower : D/2≤∫ x, F x ∂μ := by linarith
  have hEq : (∫ x, F x ∂μ)=(∫ z, f.val z ∂expectedSpectrum (matrixLaw b ℓ))/((b*ℓ:ℕ):ℝ) :=
    integral_flatRingSample_empirical hb hℓ _
  rw [hEq] at hLower
  have hBoth := hLower.trans (div_le_div_of_nonneg_right (hDominates b ℓ) (by positivity))
  change D/2≤(expectedSpectrum (matrixLaw (referenceRingWidth n) (referenceRingWidth n^2))).real U/
    ((referenceRingWidth n*(referenceRingWidth n^2):ℕ):ℝ) at hBoth
  rwa [hWn] at hBoth

/-- The width-uniform positive lower bound in Theorem 1.4. -/
theorem exists_bulkMeanDensityLimit_lower {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c : ℝ, 0<c ∧ ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z :=
  exists_bulkMeanDensityLimit_lower_of_referenceRingRadialTail hδ hδ'
    (referenceRingRadialTail_gaussian (by positivity : 0<δ/2))


private theorem eventually_crossoverRankOneSpectralDensity_lower
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ)
    (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀)) :
    ∀ᶠ n in atTop, ((k n+1)*(l n+1):ℕ)/(2*Real.pi:ℝ)≤
      crossoverRankOneSpectralDensity (l n) (k n) (a n) := by
  have hRatio := (theorem16_1 hτ l k hl hk hLen hAspect a a₀ ha₀ ha).1
  have hHalf : (1:ℝ)/(2*Real.pi)<Real.pi⁻¹ := by
    rw [inv_eq_one_div]
    exact div_lt_div_of_pos_left zero_lt_one Real.pi_pos (by linarith only [Real.pi_pos])
  filter_upwards [hRatio.eventually (Ici_mem_nhds hHalf)] with n hn
  change 1/(2*Real.pi)≤crossoverRankOneSpectralDensity (l n) (k n) (a n)/
    (crossoverRankOneRingSize (l n) (k n):ℝ) at hn
  have hN : 0<(crossoverRankOneRingSize (l n) (k n):ℝ) :=
    Nat.cast_pos.mpr (crossoverRankOneRingSize_pos _ _)
  have h := (le_div_iff₀ hN).mp hn
  refine le_trans ?_ h
  unfold crossoverRankOneRingSize
  push_cast
  ring_nf
  exact le_rfl

/-- The mixed pin and test energy bound in Lemma 18.3 for the actual
complementary Schur block. The bound is uniform on each microscopic
disk after the width tends to infinity. -/
theorem lemma18_3
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ {τ : ℝ}, 0<τ → τ<T →
      ∀ (l k : ℕ→ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
      (∀ n,3≤l n+1) →
      Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ) →
      ∀ (a : ℕ→ℂ) (a₀ : ℂ), Tendsto a atTop (𝓝 a₀) → δ<1-‖a₀‖^2 →
      ∀ R≥(0:ℝ), ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖≤R →
        let d := crossoverRankOneRingLayout (l n) (k n)
        let q := schurFlagRingPivots d (by omega : 1≤1+k n)
        let N := ((k n+1)*(l n+1):ℕ)
        let z := crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ) (k n+1:ℝ) (a n) u
        let t := Complex.exp ((-(Real.sqrt (N:ℝ):ℂ)*conj (a n))*u)
        ENNReal.ofReal (Real.exp (-‖u‖^2)) *
          (∫⁻ p,ENNReal.ofReal (‖t*crossoverRankOnePinnedDet d q (a n) z p/
            crossoverRankOnePinnedDet d q (a n) (a n) p‖^2)
            ∂crossoverRankOneComplementPalmMeasure d q (a n))≤
          ENNReal.ofReal (A*Real.exp (B*R)) := by
  obtain ⟨A,B,hA,hB,H⟩ := exists_eventually_crossoverRankOneTiltedPalmDet_le hδ hδ₁ hT
  refine ⟨A,B,hA,hB,?_⟩
  intro τ hτ hτT l k hl hk hLen hAspect a a₀ ha hBulk
  have ha₀ : ‖a₀‖<1 := by
    have h := hδ.trans hBulk
    nlinarith only [h,norm_nonneg a₀]
  have hPin := eventually_crossoverRankOneSpectralDensity_lower hτ l k hl hk hLen hAspect
    a a₀ ha₀ ha
  have hL : ∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ) := by
    filter_upwards [hAspect.eventually (Iic_mem_nhds hτT)] with n hn
    have hW : (0:ℝ)<((k n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h : ((l n+1:ℕ):ℝ)≤T*((k n+1:ℕ):ℝ) := (div_le_iff₀ hW).mp hn
    exact ⟨hLen n,by simpa only [Nat.cast_succ] using h⟩
  exact H l k a a₀ hk ha hBulk hL hPin

/-- The finite-size Jensen upper bound in the bulk pair calibration,
with the microscopic complement taken under its actual Palm law. -/
theorem exists_eventually_integrable_and_crossoverRankOnePalm_logarithmicCount_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ {τ : ℝ}, 0<τ → τ<T →
      ∀ (l k : ℕ→ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
      (∀ n,3≤l n+1) →
      Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ) →
      ∀ (a : ℕ→ℂ) (a₀ : ℂ), Tendsto a atTop (𝓝 a₀) → δ<1-‖a₀‖^2 →
      ∀ R>(0:ℝ), ∀ᶠ n in atTop,
        let d := crossoverRankOneRingLayout (l n) (k n)
        let q := schurFlagRingPivots d (by omega : 1≤1+k n)
        let N := ((k n+1)*(l n+1):ℕ)
        let ε := ((Real.sqrt (N:ℝ))⁻¹:ℝ)
        Integrable (fun p ↦ crossoverLogarithmicSpectrumCount R
          ((ε:ℂ)⁻¹ • (crossoverRankOnePinnedComplement d q (a n) p-a n • 1)))
          (crossoverRankOneComplementPalmMeasure d q (a n)) ∧
        (∫ p,crossoverLogarithmicSpectrumCount R
          ((ε:ℂ)⁻¹ • (crossoverRankOnePinnedComplement d q (a n) p-a n • 1))
          ∂crossoverRankOneComplementPalmMeasure d q (a n))≤R^2+B*R+Real.log A := by
  obtain ⟨A,B,hA,hB,H⟩ := lemma18_3 hδ hδ₁ hT
  refine ⟨A,B,hA,hB,?_⟩
  intro τ hτ hτT l k hl hk hLen hAspect a a₀ ha hBulk R hR
  have ha₀ : ‖a₀‖<1 := by
    have h := hδ.trans hBulk
    nlinarith only [h,norm_nonneg a₀]
  have hPositive := eventually_crossoverRankOneSpectralDensity_lower hτ l k hl hk hLen hAspect
    a a₀ ha₀ ha
  filter_upwards [H hτ hτT l k hl hk hLen hAspect a a₀ ha hBulk R hR.le,hPositive]
    with n hBound hIntensity
  dsimp only
  let d := crossoverRankOneRingLayout (l n) (k n)
  let q := schurFlagRingPivots d (by omega : 1≤1+k n)
  let N := ((k n+1)*(l n+1):ℕ)
  let ε := ((Real.sqrt (N:ℝ))⁻¹:ℝ)
  let c : ℂ := -(Real.sqrt (N:ℝ):ℂ)*conj (a n)
  let μ := crossoverRankOneComplementPalmMeasure d q (a n)
  let M := crossoverRankOnePinnedComplement d q (a n)
  have hN : 0<(N:ℝ) := by positivity
  have hε : (ε:ℂ)≠0 := by
    exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr hN).ne')
  have hPos : 0<(crossoverRankOnePinTestIntensity d q (a n) (a n)).toReal := by
    rw [toReal_crossoverRankOnePinTestIntensity_self]
    exact (div_pos hN (by positivity : 0<2*Real.pi)).trans_le hIntensity
  have hI := ENNReal.toReal_pos_iff.mp hPos
  letI : IsProbabilityMeasure μ :=
    isProbabilityMeasure_crossoverRankOneComplementPalmMeasure d q hI.1.ne' hI.2.ne
  have hCircle (u : ℂ) (hu : u∈sphere (0:ℂ) R) :
      (∫⁻ p,ENNReal.ofReal (‖Complex.exp (c*u)*(M p-(a n+(ε:ℂ)*u) • 1).det/
          (M p-a n • 1).det‖^2) ∂μ)≤ENNReal.ofReal (A*Real.exp (R^2+B*R)) := by
    have huR : ‖u‖=R := by simpa only [mem_sphere,dist_zero_right] using hu
    have hz : crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ) (k n+1:ℝ) (a n) u =
        a n+(ε:ℂ)*u := by
      unfold crossoverMicroscopicTestPoint ε N
      rw [Nat.cast_mul,Nat.cast_succ (k n),mul_comm (↑(l n+1):ℝ) (↑(k n)+1)]
    have h := hBound u huR.le
    dsimp only at h
    rw [hz,huR] at h
    change ENNReal.ofReal (Real.exp (-R^2))*_≤_ at h
    have h' := mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (R^2)))) h
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
      add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at h'
    change _≤ENNReal.ofReal (Real.exp (R^2)*(A*Real.exp (B*R))) at h'
    rw [← mul_left_comm A, mul_assoc, ← Real.exp_add] at h'
    simpa only [c,μ,M,crossoverRankOnePinnedDet,← mul_assoc] using h'
  obtain ⟨hInt,h⟩ := integrable_and_integral_crossoverLogarithmicSpectrumCount_le_log_of_circle_bound
    (μ:=μ) (B:=M) (measurable_crossoverRankOnePinnedComplement d q (a n)) c hε
    (ae_crossoverRankOneComplementPalmMeasure_det_ne_zero d q (a n)) hR hCircle
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  exact ⟨hInt,h.trans_eq (by ring)⟩

theorem exists_eventually_crossoverRankOnePalm_logarithmicCount_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ {τ : ℝ}, 0<τ → τ<T →
      ∀ (l k : ℕ→ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
      (∀ n,3≤l n+1) →
      Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ) →
      ∀ (a : ℕ→ℂ) (a₀ : ℂ), Tendsto a atTop (𝓝 a₀) → δ<1-‖a₀‖^2 →
      ∀ R>(0:ℝ), ∀ᶠ n in atTop,
        let d := crossoverRankOneRingLayout (l n) (k n)
        let q := schurFlagRingPivots d (by omega : 1≤1+k n)
        let N := ((k n+1)*(l n+1):ℕ)
        let ε := ((Real.sqrt (N:ℝ))⁻¹:ℝ)
        (∫ p,crossoverLogarithmicSpectrumCount R
          ((ε:ℂ)⁻¹ • (crossoverRankOnePinnedComplement d q (a n) p-a n • 1))
          ∂crossoverRankOneComplementPalmMeasure d q (a n))≤R^2+B*R+Real.log A := by
  obtain ⟨A,B,hA,hB,H⟩ := exists_eventually_integrable_and_crossoverRankOnePalm_logarithmicCount_le hδ hδ₁ hT
  refine ⟨A,B,hA,hB,?_⟩
  intro τ hτ hτT l k hl hk hLen hAspect a a₀ ha hBulk R hR
  exact (H hτ hτT l k hl hk hLen hAspect a a₀ ha hBulk R hR).mono fun _ h ↦ h.2

/-- Bulk pair calibration once the Palm densities and the center
large-disk asymptotics are available. The finite-size Jensen bound is
derived for the actual complementary Palm measure. -/
theorem crossover_pairMultiplier_eq_one_of_reducedPalmLimits
    {δ T τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) (hτ : 0<τ) (hτT : τ<T)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hBulk : δ<1-‖a₀‖^2) (p : ℕ→ℂ→ℝ) (q : ℂ→ℝ) (B : ℝ→ℝ) (θ : ℝ)
    (hp : ∀ᶠ n in atTop,Measurable (p n))
    (hBound : ∀ R>0,∃ M : ℝ,∀ᶠ n in atTop,∀ u∈closedBall (0:ℂ) R,‖p n u‖≤M)
    (hLimit : ∀ u : ℂ,Tendsto (fun n ↦ p n u) atTop (𝓝 (θ*q u)))
    (hPalmDensity : ∀ R>0,∀ᶠ n in atTop,
      let d := crossoverRankOneRingLayout (l n) (k n)
      let pv := schurFlagRingPivots d (by omega : 1≤1+k n)
      let N := ((k n+1)*(l n+1):ℕ)
      let ε := ((Real.sqrt (N:ℝ))⁻¹:ℝ)
      (∫ x,crossoverLogarithmicSpectrumCount R
        ((ε:ℂ)⁻¹ • (crossoverRankOnePinnedComplement d pv (a n) x-a n • 1))
        ∂crossoverRankOneComplementPalmMeasure d pv (a n))=
      2*(∫ z : ℂ,logarithmicDiskWeight R z*p n z))
    (hA : Tendsto (fun s : ℝ ↦
      (2*(∫ z : ℂ,logarithmicDiskWeight (Real.sqrt s) z*q z))/s) atTop (𝓝 1))
    (hB : Tendsto (fun s ↦ B s/s^2) atTop (𝓝 1))
    (hVar : ∀ᶠ s in atTop,0≤θ*B s+s-s^2) : θ=1 := by
  obtain ⟨A,C,_,_,H⟩ := exists_eventually_crossoverRankOnePalm_logarithmicCount_le hδ hδ₁ hT
  refine crossover_pairMultiplier_eq_one_of_palmDensities p q B θ C (Real.log A)
    hp hBound hLimit ?_ hA hB hVar
  intro R hR
  filter_upwards [hPalmDensity R hR,H hτ hτT l k hl hk hLen hAspect a a₀ ha hBulk R hR]
    with n hpR hR'
  exact hpR ▸ hR'

end NHBandPoisson
