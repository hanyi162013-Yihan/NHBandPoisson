module

public import NHBandPoisson.QuadraticRingMassIncrementLowerTail
public import NHBandPoisson.CriticalRingWindowMassIncrements
public import NHBandPoisson.RingDiscreteMassMeanIncrementEnergy

/-! Two-sided reference comparison transfers a positive Gaussian
increment probability to both physical eigenvector orientations. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_eventually_integral_physicalRingMassIncrementSq_ge
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool, ∀ j : Fin (k n+1),
      0 < j.val → blockCoordinate j ≤ 1/2 →
      let μ := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
        Measure (Fin (k n+1) → ℝ))
      C*blockCoordinate j ≤ ∫ x, (x j-x 0)^2 ∂μ := by
  obtain ⟨b,hb,d,hd,hRef⟩ := exists_uniform_quadraticRing_scaledMassIncrement_lowerTail (A := A) hA₀
  obtain ⟨K,hK,e,he,hCmp⟩ := exists_eventually_ringWindowLogMassProbability_comp
    m k hk hWidth hA hUpper r hr hr' hRadius U hU hSub hCount
  let c := d/(2*K)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨b^2*c^2,by positivity,?_⟩
  filter_upwards [hCmp,hLower,hUpper,hCount,he.eventually (Iio_mem_nhds (by positivity : 0 < d/2))]
    with n hn hl hu hCount' he' left j hj hHalf μ
  let W : ℝ := (m n+2:ℕ)
  let L := k n+1
  let P := ringWindowLogMassProbability (W := m n+2) (k n) left (U n)
  let Q := (quadraticRingInterpolatedPathLaw 0 W L : Measure C(unitInterval, ℝ))
  let Q₀ := (quadraticRingGaussianIncrementLaw 0 W (k n) : Measure (RingIncrements L))
  let H := ringScaledBlockMassPath L (Real.sqrt ((L:ℝ)/W))
  let T := ringIncrementPathReadout L (Real.sqrt (W/(L:ℝ)))
  let D (f : C(unitInterval, ℝ)) (i : Fin L) := f (quadraticRingSiteTime i)
  let u := quadraticRingSiteTime j
  let t := b*Real.sqrt (blockCoordinate j)
  let F (x : Fin L → ℝ) := |x j-x 0|
  let V : Set (Fin L → ℝ) := {x | t < F x}
  let E : Set C(unitInterval, ℝ) := {f | t < |H f u-H f 0|}
  have hW : 0 < W := by dsimp [W]; positivity
  have hH := continuous_ringScaledBlockMassPath (Nat.succ_pos (k n)) (Real.sqrt ((L:ℝ)/W))
  have hD : Measurable D := (continuous_pi fun _ ↦ continuous_eval_const _).measurable
  have hF : Continuous F := ((continuous_apply j).sub (continuous_apply 0)).abs
  have hV : MeasurableSet V := measurableSet_lt measurable_const hF.measurable
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (((continuous_eval_const u).comp hH).sub ((continuous_eval_const (0:unitInterval)).comp hH)).abs.measurable
  have hTR : Q₀.map T = Q := congrArg ProbabilityMeasure.toMeasure
    (quadraticRingGaussianIncrementLaw_map_path 0 W (k n))
  have hQ : d ≤ Q.real E := by
    rw [← hTR,map_measureReal_apply (continuous_ringIncrementPathReadout _ _).measurable hE]
    exact hRef le_rfl (by norm_num) hW (k n) hl hu j hj hHalf
  have hL : d ≤ e n+K*Real.sqrt ((P : Measure C(unitInterval, ℝ)).real E) :=
    hQ.trans ((hn left E hE).2)
  have hProb : c^2 ≤ (P : Measure C(unitInterval, ℝ)).real E := by
    have hRoot : c ≤ Real.sqrt ((P : Measure C(unitInterval, ℝ)).real E) := by
      unfold c
      apply (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
      nlinarith only [hL,he']
    exact (pow_le_pow_left₀ hc.le hRoot 2).trans_eq (Real.sq_sqrt measureReal_nonneg)
  have hEq : (P : Measure C(unitInterval, ℝ)).map (D ∘ H) = μ := by
    rw [← Measure.map_map hD hH.measurable]
    have heq : (P : Measure C(unitInterval, ℝ)).map H =
        (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ)) :=
      congrArg ProbabilityMeasure.toMeasure (ringWindowScaledMassProbability_eq_map (k n) left (U n)).symm
    rw [heq]
    exact congrArg ProbabilityMeasure.toMeasure
      (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) left (hU n)
        (fun z hz ↦ (hSub n z hz).trans (hr' n)) hCount')
  have hEeq : (D ∘ H) ⁻¹' V = E := by
    ext f
    have h0 : quadraticRingSiteTime (0:Fin L) = 0 := by
      apply Subtype.ext
      simp [quadraticRingSiteTime]
    change (t < |H f u-H f (quadraticRingSiteTime (0:Fin L))|) ↔ t < |H f u-H f 0|
    rw [h0]
  have hPr : c^2 ≤ μ.real V := by
    rw [← hEq,map_measureReal_apply (hD.comp hH.measurable) hV,hEeq]
    exact hProb
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  have hI : Integrable (fun x : Fin L → ℝ ↦ (x j-x 0)^2) μ := by
    let _ : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
    refine Integrable.of_bound (((continuous_apply j).sub (continuous_apply 0)).fun_pow 2).aestronglyMeasurable
      ((2*(L:ℝ))^2) ?_
    filter_upwards [ae_ringWindowPhysicalBlockMassProbability_abs_sub_one_le_length
      (m n+2) L left (U n)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    have heq : x j-x 0 = (x j-1)-(x 0-1) := by ring
    rw [heq]
    exact (abs_sub _ _).trans ((add_le_add (hx j) (hx 0)).trans_eq (by ring))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hMark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun x ↦ sq_nonneg (x j-x 0))
    hI (t^2)
  have hSubE : V ⊆ {x | t^2 ≤ (x j-x 0)^2} := by
    intro x hx
    have hZ := pow_le_pow_left₀ ht (le_of_lt (show t < |x j-x 0| from hx)) 2
    rwa [sq_abs] at hZ
  have hD₀ : 0 ≤ blockCoordinate j := by unfold blockCoordinate; positivity
  calc
    _ = t^2*c^2 := by
      unfold t
      rw [mul_pow,Real.sq_sqrt hD₀]
      ring
    _ ≤ t^2*μ.real V := mul_le_mul_of_nonneg_left hPr (sq_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (measureReal_mono hSubE (measure_ne_top _ _)) (sq_nonneg _)).trans hMark

end NHBandPoisson
