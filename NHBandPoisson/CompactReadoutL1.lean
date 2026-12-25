module

public import NHBandPoisson.CompactCharacteristicCovarianceTests

/-! Mean distance control between compact observations carries over to
the mean difference of any continuous test. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)]
variable {G : Type*} [PseudoMetricSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G]

theorem tendsto_integral_norm_compactReadout_sub_zero
    (μ : ∀ n,Measure (X n)) [∀ n,IsProbabilityMeasure (μ n)]
    (U V : ∀ n,X n→G) (hU : ∀ n,Measurable (U n)) (hV : ∀ n,Measurable (V n))
    (hI : ∀ n,Integrable (fun x ↦ dist (U n x) (V n x)) (μ n))
    (hD : Tendsto (fun n ↦ ∫ x,dist (U n x) (V n x) ∂μ n) atTop (𝓝 0))
    (f : C(G,ℂ)) :
    Tendsto (fun n ↦ ∫ x,‖f (U n x)-f (V n x)‖ ∂μ n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hClose⟩ := f.uniform_continuity (ε/2) (half_pos hε)
  let C := 2*‖f‖/δ
  have hC : 0≤C := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hδ.le
  have hB (n : ℕ) (x : X n) : ‖f (U n x)-f (V n x)‖≤2*‖f‖ :=
    (norm_sub_le _ _).trans ((add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)).trans_eq
      (two_mul ‖f‖).symm)
  have hE (n : ℕ) (x : X n) :
      ‖f (U n x)-f (V n x)‖≤ε/2+C*dist (U n x) (V n x) := by
    by_cases h : dist (U n x) (V n x)<δ
    · have H := hClose h
      rw [dist_eq_norm] at H
      exact H.le.trans (le_add_of_nonneg_right (mul_nonneg hC dist_nonneg))
    · have hc : 2*‖f‖=C*δ := (div_mul_cancel₀ _ hδ.ne').symm
      exact (hB n x).trans (hc.le.trans ((mul_le_mul_of_nonneg_left (le_of_not_gt h) hC).trans
        (le_add_of_nonneg_left (half_pos hε).le)))
  have hC₀ : Tendsto (fun n ↦ C*(∫ x,dist (U n x) (V n x) ∂μ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hC₀.eventually_lt_const (half_pos hε))
  refine ⟨N,fun n hn ↦ ?_⟩
  have hGm : Measurable (fun x ↦ ‖f (U n x)-f (V n x)‖) :=
    ((f.continuous.measurable.comp (hU n)).sub (f.continuous.measurable.comp (hV n))).norm
  have hG : Integrable (fun x ↦ ‖f (U n x)-f (V n x)‖) (μ n) :=
    (integrable_const (2*‖f‖)).mono' hGm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hB n x)
  have hBound := integral_mono hG ((integrable_const (ε/2)).add ((hI n).const_mul C)) (hE n)
  have hEval : (∫ x,ε/2+C*dist (U n x) (V n x) ∂μ n)=ε/2+C*(∫ x,dist (U n x) (V n x) ∂μ n) := by
    rw [integral_add (integrable_const _) ((hI n).const_mul C),integral_const,probReal_univ,one_smul,
      integral_const_mul]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (hBound.trans_eq hEval).trans_lt ((add_lt_add_right (hN n hn) _).trans_eq (add_halves ε))

end NHBandPoisson
