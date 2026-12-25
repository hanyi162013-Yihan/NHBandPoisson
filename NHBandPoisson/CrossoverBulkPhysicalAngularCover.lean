module

public import NHBandPoisson.CrossoverBulkPhysicalAngularSupport
public import NHBandPoisson.CrossoverCompactEnergyChartCutoff

/-! The physical hard angular chart contains a fixed neighborhood of
the identity at every ring length and bulk parameter in a compact interval. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

set_option maxHeartbeats 4100000 in
theorem exists_crossoverBulkPhysicalAngularChart_of_small_steps
    (k : ℕ) {R b qMax : ℝ} (hR : 0<R) (hb : 0<b) (hQ : 0≤qMax) (hQ₁ : qMax<1) :
    ∃ θ>0,∀ l : ℕ,∀ q∈Icc (0:ℝ) qMax,
      ∀ y : Fin (l+1)→ComplexUnitary (Fin (k+1)),
        (∀ i,ginibreAngularStepEnergy (y i)<θ) →
        y∈crossoverBulkPhysicalAngularChart k l q R b := by
  let F := Fin (k+1)
  let M := Matrix F F ℂ
  let V := F×F→ℝ
  let H := ginibreHermitianCoordinateMap (k+1)
  let g (x : M×M) := ginibreHermitianLogProduct x.1 x.2
  let f (x : M×M) := ginibreAngularStepEnergy
    (ginibreHermitianCoordinateExp (ginibreHermitianCoordinateReadout (k+1) (g x)))
  obtain ⟨r,hr,Hdiff⟩ := exists_ginibreHermitianLogProduct_differentiableAt_real (k:=k+1)
  obtain ⟨r',hr',_,_,Hzero⟩ := exists_ginibreHermitianLogProduct_chart (k:=k+1)
  have hg₀ : g 0=0 := Hzero 0 (by simpa using hr')
  have hg : ContinuousAt g 0 := (Hdiff 0 (by simpa using hr)).continuousAt
  have hf₀ : f 0=0 := by
    simp only [f,hg₀,map_zero,ginibreHermitianCoordinateExp_zero]
    simp [ginibreAngularStepEnergy,ginibreHilbertSchmidtSq]
  have hf : ContinuousAt f 0 := continuous_ginibreAngularStepEnergy.continuousAt.comp
    (continuous_ginibreHermitianCoordinateExp.continuousAt.comp
      ((ginibreHermitianCoordinateReadout (k+1)).continuous.continuousAt.comp hg))
  obtain ⟨s,hs,Hs⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.tendsto.eventually (by rw [hf₀]; exact Iio_mem_nhds hb))
  let C := 1+Real.sqrt ((1+qMax)/(3*(1-qMax)))
  have hC : 0<C := by unfold C; positivity
  let d := min R (s/C/2)
  have hd : 0<d := lt_min hR (half_pos (div_pos hs hC))
  obtain ⟨e,he,He⟩ := Metric.eventually_nhds_iff_ball.mp
    (H.continuous.continuousAt.tendsto.eventually (by rw [map_zero]; exact Metric.ball_mem_nhds _ hd))
  obtain ⟨θ,hθ,Hθ⟩ := exists_ginibreAngularStepEnergy_sublevel_subset_exp_ball (k+1) he
  refine ⟨θ,hθ,?_⟩
  intro l q hq y hy
  choose z hz hzExp using fun i ↦ Hθ (y i) (hy i)
  let v (i : Fin (l+1)×(F×F)) : ℝ := z i.1 i.2
  let a := ginibreAngularIncrementWeight q
  let p := (finRotate (l+1)).symm
  have hB : Real.sqrt ((1+q)/(3*(1-q)))≤Real.sqrt ((1+qMax)/(3*(1-qMax))) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div₀ (by positivity : (0:ℝ)≤1+qMax) (add_le_add_right hq.2 1)
      (by linarith : (0:ℝ)<3*(1-qMax)) (by linarith [hq.2])
  have ha : |a|≤C ∧ |1-a|≤C := by
    have hA : 0≤Real.sqrt ((1+q)/(3*(1-q))) := Real.sqrt_nonneg _
    constructor <;> apply abs_le.mpr <;> unfold a ginibreAngularIncrementWeight C <;> constructor <;>
      linarith only [hA,hB,Real.sqrt_nonneg ((1+qMax)/(3*(1-qMax)))]
  have hF (i : Fin (l+1)) : ‖H (z i)‖<d := by
    have h := He (z i) (hz i)
    simpa only [Metric.mem_ball,dist_zero_right] using h
  refine ⟨v,⟨fun i ↦ (hF i).le.trans (min_le_left _ _),?_⟩,funext hzExp⟩
  intro i
  have hX (c : ℝ) (hc : |c|≤C) (j : Fin (l+1)) : ‖c • H (z j)‖<s := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ C*(s/C/2) := mul_le_mul hc ((hF j).le.trans (min_le_right _ _)) (norm_nonneg _) hC.le
      _ = s/2 := by field_simp [hC.ne']
      _ < s := half_lt_self hs
  have hBall : (a • H (z (p i)),(1-a) • H (z i))∈Metric.ball (0:M×M) s := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (hX _ ha.1 _) (hX _ ha.2 _)
  change f (a • H (z (p i)),(1-a) • H (z i))<b
  exact Hs _ hBall

end NHBandPoisson
