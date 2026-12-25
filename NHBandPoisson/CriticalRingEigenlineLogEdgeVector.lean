module

public import NHBandPoisson.CriticalRingEigenlineCoordinateLimit
public import NHBandPoisson.FlatScoreFiniteCovariance
public import NHBandPoisson.GaussianLimitFromCoordinateProducts
public import NHBandPoisson.CriticalRingEigenlineLogEdgeLaw

/-! The local eigenline law has a joint Gaussian limit whenever the
inverse-Hessian entries for the chosen finite set of edges converge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

def ringScaledLogIncrementVector {L : ℕ} (W : ℝ) (j : ι → Fin L) (y : RingIncrements L) : E :=
  WithLp.toLp 2 (fun i ↦ ringScaledLogIncrementCoordinate W (j i) y)

theorem measurable_ringScaledLogIncrementVector {L : ℕ} (W : ℝ) (j : ι → Fin L) :
    Measurable (ringScaledLogIncrementVector W j) := by
  have h : Continuous (WithLp.toLp 2 : (ι → ℝ) → E) := PiLp.continuous_toLp 2 _
  exact h.measurable.comp
    (Measurable.of_eval fun i ↦ measurable_ringScaledLogIncrementCoordinate W (j i))

variable [DecidableEq ι]

def centeredMultivariateGaussianProbability (S : Matrix ι ι ℝ) : ProbabilityMeasure E :=
  ⟨multivariateGaussian 0 S,inferInstance⟩

set_option maxHeartbeats 12500000 in
theorem tendsto_rightEigenlineScaledLogEdgeVector_near_origin_of_referenceLimit
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, ι → Fin (k n+1)) (S : Matrix ι ι ℝ)
    (hRef : ∀ i a, Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n)
      (by have := hk n; omega)).val (j n a-j n i)) atTop (𝓝 (S i a))) :
    S.PosSemidef ∧ Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringScaledLogIncrementVector ((m n+2:ℕ):ℝ) (j n))) atTop
        (𝓝 (centeredMultivariateGaussianProbability S)) := by
  classical
  choose v hV _ _ hRep hTV using fun i : ι ↦
    exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin_at
      m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy (fun n ↦ j n i)
  let σ := nearOriginRingMicroscopicVariance
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  let c (n : ℕ) := Real.sqrt (W n)
  have hc (n : ℕ) : 0 < c n := Real.sqrt_pos.mpr (by dsimp [W]; positivity)
  let q (n : ℕ) := ‖z n‖^2
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hq' (n : ℕ) : q n ≤ 1/2 := by have h := hBulk n; linarith only [h]
  have hqLim : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero hq (fun n ↦ ?_) hEnergy
    exact le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_pos (k n))
  have hk' (n : ℕ) : 1 ≤ k n := by have h := hk n; omega
  have hCov (i a : ι) :
      Tendsto (fun n ↦ (v i n).val (j n a)) atTop (𝓝 (S i a)) := by
    let u (n : ℕ) := ringIncrementCyclicShift (j n i) (v i n)
    have hU (n : ℕ) := ringIncrementCyclicShift_represents_zero (j n i) (v i n) (hRep i n)
    have h := tendsto_flatScoreDirection_of_referenceLimit q hq hq' hqLim k hk' u hU
      (fun n ↦ j n a-j n i) (hRef i a)
    exact h.congr fun n ↦ by change (v i n).val ((j n a-j n i)+j n i) = _; rw [sub_add_cancel]
  have hS : S.PosSemidef :=
    posSemidef_of_tendsto_matrix_entries (fun n i a ↦ (v i n).val (j n a))
      (fun n ↦ posSemidef_flatScoreCoordinateCovariance (hq n) (hBulk n) (j n)
        (fun i ↦ v i n) (fun i ↦ hRep i n)) S hCov
  have hDiag (i : ι) : S i i = σ := by
    have h := tendsto_quadraticRingZeroCoordinateDirection_at_offset hk' hK (fun _ ↦ 0) 0
      (Eventually.of_forall fun _ ↦ rfl)
    have h' := hRef i i
    simp only [sub_self] at h'
    simp only [pow_zero,mul_one] at h
    exact tendsto_nhds_unique h' h
  refine ⟨hS,?_⟩
  let I (n : ℕ) := rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)
  let X (n : ℕ) := ringScaledLogIncrementVector (W n) (j n)
  let P (n : ℕ) := (I n).map (X n)
  let J (i : ι) (n : ℕ) := RingCoordinateKernel (j n i)
  let T (i : ι) (n : ℕ) := ringCoordinateSplit (j n i) (v i n) (hV i n).ne' (c n) (hc n).ne'
  let N (i : ι) (n : ℕ) := ((I n).map (T i n)).map Prod.snd
  let a (i : ι) (n : ℕ) (b : ι) := (v i n).val (j n b)/(v i n).val (j n i)
  let Z (n : ℕ) (i : ι) (y : J i n) := X n y.val
  let R (i : ι) (n : ℕ) := (N i n).map (Z n i)
  have hσ : 0 < σ := nearOriginRingMicroscopicVariance_pos
  have hσ' : (σ.toNNReal : ℝ) = σ := Real.coe_toNNReal _ hσ.le
  have hZ (i : ι) (n : ℕ) : Measurable (Z n i) :=
    (measurable_ringScaledLogIncrementVector _ _).comp measurable_subtype_coe
  have hV₀ : 0 < σ.toNNReal := by
    have h : 0 < (σ.toNNReal : ℝ) := hσ'.symm ▸ hσ
    exact_mod_cast h
  change Tendsto P atTop (𝓝 (⟨multivariateGaussian 0 S,inferInstance⟩ : ProbabilityMeasure E))
  apply tendsto_multivariateGaussian_of_coordinateResamples P σ.toNNReal hV₀
    S hS (fun i ↦ (hDiag i).trans hσ'.symm) a R
  · intro i b
    rw [hσ']
    exact (hCov i b).div (hDiag i ▸ hCov i i) hσ.ne'
  · intro i n
    exact div_self (hV i n).ne'
  · intro i n
    change ∀ᵐ x ∂(N i n : Measure (J i n)).map (Z n i), x i = 0
    rw [ae_map_iff (hZ i n).aemeasurable (measurableSet_eq_fun
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable measurable_const)]
    exact ae_of_all _ fun y ↦ by
      change c n*y.val.val (j n i) = 0
      rw [ringCoordinateKernel_eval,mul_zero]
  · intro i
    have hTV' := hTV i
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hTV'
    let F (p : ℝ × J i n) := X n ((T i n).symm p)
    let B (p : ℝ × E) := p.1 • WithLp.toLp 2 (a i n)+p.2
    let D : ℝ × J i n → ℝ × E := Prod.map id (Z n i)
    have hX : Measurable (X n) := measurable_ringScaledLogIncrementVector _ _
    have hT : Measurable (T i n) := (T i n).continuous.measurable
    have hF : Measurable F := hX.comp (T i n).symm.continuous.measurable
    have hB : Measurable B := ((continuous_fst.smul continuous_const).add continuous_snd).measurable
    have hD : Measurable D := measurable_id.prodMap (hZ i n)
    have hEq : F = B ∘ D := by
      funext p
      ext b
      change c n*((T i n).symm p).val (j n b) = p.1*a i n b+c n*p.2.val.val (j n b)
      rw [show (T i n).symm p = p.2.val+(p.1/(c n*(v i n).val (j n i))) • v i n from
        ringCoordinateSplit_symm_apply _ _ _ _ _ _]
      change c n*(p.2.val.val (j n b)+(p.1/(c n*(v i n).val (j n i)))*(v i n).val (j n b)) = _
      dsimp [a]
      field_simp [(hc n).ne',(hV i n).ne']
      ring
    have hP : ((I n : Measure (RingIncrements (L n))).map (T i n)).map F = (P n : Measure E) := by
      rw [Measure.map_map hF hT]
      congr 1
      funext y
      exact congrArg (X n) ((T i n).symm_apply_apply y)
    let γ := gaussianReal 0 σ.toNNReal
    have hQ : (γ.prod (N i n : Measure (J i n))).map F =
        (gaussianCoordinateResample σ.toNNReal (a i n) (R i n) : Measure E) := by
      rw [hEq,← Measure.map_map hB hD]
      change ((γ.prod (N i n : Measure (J i n))).map D).map B =
        (γ.prod ((N i n : Measure (J i n)).map (Z n i))).map B
      rw [← Measure.map_prod_map γ (N i n : Measure (J i n)) measurable_id (hZ i n),
        Measure.map_id]
    have hMap := tvDist_map_le_of_measurable (↑((I n).map (T i n)) : Measure (ℝ × J i n))
      (γ.prod (N i n : Measure (J i n))) hF
    change tvDist (((I n : Measure (RingIncrements (L n))).map (T i n)).map F)
      ((γ.prod (N i n : Measure (J i n))).map F) ≤ _ at hMap
    rwa [hP,hQ] at hMap

end NHBandPoisson
