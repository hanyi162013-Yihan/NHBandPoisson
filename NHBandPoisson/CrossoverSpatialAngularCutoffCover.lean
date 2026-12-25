module

public import NHBandPoisson.CrossoverCompactEnergyChartCutoff
public import NHBandPoisson.GinibreCyclicHeatChartCover
public import NHBandPoisson.GinibreAngularHeatCutoff

/-! A fixed neighborhood of the identity belongs to the retained angular
chart, with the heat cutoff identically one, at every ring length. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

theorem exists_crossoverSpatialAngularCutoffCover (k : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ ∀ (l : ℕ) (u : Fin (l+1) → ComplexUnitary (Fin k)),
      (∀ i, ginibreAngularStepEnergy (u i) < q) →
      let a := ginibreAngularIncrementWeight 0
      let T := ginibreCyclicCoordinateTransfer (k:=k) (finRotate (l+1)).symm a (1-a)
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      ∃ v ∈ S, E v = u ∧ ginibreAngularHeatCutoff ε (E (T v)) = 1 := by
  let V := Fin k × Fin k → ℝ
  let M := Matrix (Fin k) (Fin k) ℂ
  let a := ginibreAngularIncrementWeight 0
  let H := ginibreHermitianCoordinateMap k
  let Q (v : V × V) : M × M := (a • H v.1,(1-a) • H v.2)
  let g (v : M × M) := ginibreHermitianLogProduct v.1 v.2
  let f (v : V × V) := ginibreAngularStepEnergy
    (ginibreHermitianCoordinateExp (ginibreHermitianCoordinateReadout k (g (Q v))))
  obtain ⟨r,hr,Hdiff⟩ := exists_ginibreHermitianLogProduct_differentiableAt_real (k:=k)
  obtain ⟨r',hr',_,_,Hzero⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  have hg₀ : g 0 = 0 := Hzero 0 (by simpa using hr')
  have hg : ContinuousAt g 0 := (Hdiff 0 (by simpa using hr)).continuousAt
  have hQ₀ : Q 0 = 0 := by simp [Q]
  have hQ : Continuous Q := by
    unfold Q
    exact ((H.continuous.comp continuous_fst).const_smul a).prodMk
      ((H.continuous.comp continuous_snd).const_smul (1-a))
  have hf₀ : f 0 = 0 := by
    simp only [f,hQ₀,hg₀,map_zero,ginibreHermitianCoordinateExp_zero]
    simp [ginibreAngularStepEnergy,ginibreHilbertSchmidtSq]
  have hf : ContinuousAt f 0 := by
    have h := hg.comp_of_eq hQ.continuousAt hQ₀
    exact continuous_ginibreAngularStepEnergy.continuousAt.comp
      (continuous_ginibreHermitianCoordinateExp.continuousAt.comp
        ((ginibreHermitianCoordinateReadout k).continuous.continuousAt.comp h))
  obtain ⟨b,hb,Hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.tendsto.eventually (by rw [hf₀]; exact Iio_mem_nhds (half_pos hε)))
  obtain ⟨d,hd,Hd⟩ := Metric.eventually_nhds_iff_ball.mp
    (H.continuous.continuousAt.tendsto.eventually (by
      rw [map_zero]
      exact Metric.ball_mem_nhds _ hR))
  let s := min b d
  obtain ⟨q,hq,Hq⟩ := exists_ginibreAngularStepEnergy_sublevel_subset_exp_ball k (lt_min hb hd)
  refine ⟨q,hq,?_⟩
  intro l u hu a' T E S
  choose z hz hzE using fun i ↦ Hq (u i) (hu i)
  let v (i : Fin (l+1) × (Fin k × Fin k)) : ℝ := z i.1 i.2
  have hZ (i : Fin (l+1)) : ‖z i‖ < s := by simpa only [Metric.mem_ball,dist_zero_right] using hz i
  have hS : v ∈ S := by
    intro i
    change ‖H (z i)‖ ≤ R
    exact le_of_lt (by
      have h := Hd (z i) (by simpa only [Metric.mem_ball,dist_zero_right] using (hZ i).trans_le (min_le_right _ _))
      simpa only [Metric.mem_ball,dist_zero_right] using h)
  refine ⟨v,hS,funext hzE,ginibreAngularHeatCutoff_eq_one hε _ ?_⟩
  intro i
  let p := (finRotate (l+1)).symm i
  have hp : (z p,z i) ∈ Metric.ball (0:V×V) b := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt ((hZ p).trans_le (min_le_left _ _)) ((hZ i).trans_le (min_le_left _ _))
  exact (show f (z p,z i) < ε/2 from Hb _ hp).le

end NHBandPoisson
