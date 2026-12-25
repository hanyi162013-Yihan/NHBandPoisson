module

public import NHBandPoisson.CrossoverCompactHaarLocalTranslation
public import NHBandPoisson.GinibreIncrementLogChart
public import NHBandPoisson.GinibreAngularLocalJacobianBlocks

/-! For a fixed previous logarithm, the local compact filter is a
left-translated power map in the exponential chart. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (I→ℝ)

private def logPairReadout (p : V×V) : V :=
  ginibreHermitianCoordinateReadout k
    (ginibreHermitianLogProduct (ginibreHermitianCoordinateMap k p.1) (ginibreHermitianCoordinateMap k p.2))

def crossoverCompactLogCoordinateRight (x : V) (b : ℝ) (y : V) : V :=
  ginibreHermitianCoordinateReadout k
    (ginibreHermitianLogProduct (ginibreHermitianCoordinateMap k x) (ginibreHermitianCoordinateMap k (b • y)))

set_option maxHeartbeats 4900000 in
theorem exists_ginibreExponentialChartDensity_mul_abs_det_localFilter (k₀ : ℕ) :
    ∃ δ>0,∀ (x y : Fin k₀ × Fin k₀→ℝ) (b : ℝ),‖x‖<δ → ‖b • y‖<δ →
      let F := crossoverCompactLogCoordinateRight x b
      ginibreExponentialChartDensity (F y)*|(fderiv ℝ F y).det|=
        |b|^(k₀*k₀)*ginibreExponentialChartDensity (b • y) := by
  let V₀ := Fin k₀ × Fin k₀→ℝ
  let A := Matrix (Fin k₀) (Fin k₀) ℂ
  let H := ginibreHermitianCoordinateMap k₀
  let rd := ginibreHermitianCoordinateReadout k₀
  let E := @ginibreHermitianCoordinateExp k₀
  let θ := @ginibreExponentialCayley k₀
  let C := @ginibreCayleyCoordinateUnitary k₀
  let g : A×A→A := fun p ↦ ginibreHermitianLogProduct p.1 p.2
  let Q := H.prodMap H
  let R := @logPairReadout k₀
  obtain ⟨e,he,hDiff⟩ := exists_ginibreHermitianLogProduct_differentiableAt_real (k:=k₀)
  obtain ⟨d,hd,hExp,hHerm,hZero⟩ := exists_ginibreHermitianLogProduct_chart (k:=k₀)
  have hθ₁ : ∀ᶠ z : V₀ in 𝓝 0,DifferentiableAt ℝ θ z :=
    ((contDiffAt_ginibreExponentialCayley (k:=k₀) 1).eventually (by norm_num)).mono fun _ hz ↦
      hz.differentiableAt (by norm_num)
  obtain ⟨u,hu,hθ⟩ := Metric.eventually_nhds_iff_ball.mp
    (hθ₁.and (eventually_ginibreCayleyCoordinateUnitary_exponential (k:=k₀)))
  have h0 : g 0=0 := hZero 0 (by simpa only [norm_zero] using hd)
  have hR₀ : R 0=0 := by change rd (g (Q 0))=0; rw [map_zero,h0,map_zero]
  have hRg : ContinuousAt R 0 := by
    change ContinuousAt (rd ∘ g ∘ Q) 0
    have hG : ContinuousAt g (Q 0) := by
      rw [map_zero]
      exact (hDiff 0 (by simpa only [norm_zero] using he)).continuousAt
    exact rd.continuous.continuousAt.comp (hG.comp Q.continuous.continuousAt)
  have hRQ : Tendsto R (𝓝 0) (𝓝 0) := hR₀ ▸ hRg.tendsto
  have hQQ : Tendsto Q (𝓝 0) (𝓝 0) := (map_zero Q) ▸ Q.continuous.continuousAt.tendsto
  obtain ⟨v,hv,hSmall⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hRQ.eventually (Metric.ball_mem_nhds 0 hu)).and (hQQ.eventually (Metric.ball_mem_nhds 0 (lt_min he hd))))
  let δ := min u v
  refine ⟨δ,lt_min hu hv,?_⟩
  intro x y b hx hy F
  let p (z : V₀) := (x,b • z)
  let L := ginibreCayleyCoordinateTranslation (E x)
  have hp : ‖p y‖<δ := max_lt hx hy
  have hpBall : p y∈Metric.ball (0:V₀×V₀) v := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hp.trans_le (min_le_right _ _)
  obtain ⟨hOut,hQ⟩ := hSmall (p y) hpBall
  have hIn : b • y∈Metric.ball (0:V₀) u := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hy.trans_le (min_le_left _ _)
  have hpDiff : DifferentiableAt ℝ p y := DifferentiableAt.prodMk
    (differentiableAt_const (c:=x)) (((b:ℝ) • (1:V₀→L[ℝ]V₀)).differentiableAt)
  have hFDiff : DifferentiableAt ℝ F y := by
    change DifferentiableAt ℝ (rd ∘ g ∘ Q ∘ p) y
    have he' : ‖Q (p y)‖<e := by
      have h : ‖Q (p y)‖<min e d := by simpa only [Metric.mem_ball,dist_zero_right] using hQ
      exact h.trans_le (min_le_left _ _)
    exact rd.differentiableAt.comp y ((hDiff _ he').comp y (Q.differentiableAt.comp y hpDiff))
  have hPoint (z : V₀) (hz : ‖p z‖<δ) :
      θ (F z)=L (θ (b • z)) ∧ θ (b • z)∈ginibreCayleyTranslationDomain (E x) := by
    have hB : p z∈Metric.ball (0:V₀×V₀) v := by
      rw [Metric.mem_ball,dist_zero_right]
      exact hz.trans_le (min_le_right _ _)
    obtain ⟨hZ,hQz⟩ := hSmall (p z) hB
    have hBz : b • z∈Metric.ball (0:V₀) u := by
      rw [Metric.mem_ball,dist_zero_right]
      exact ((le_max_right ‖x‖ ‖b • z‖).trans_lt hz).trans_le (min_le_left _ _)
    have hQd : ‖Q (p z)‖<d := by
      have h : ‖Q (p z)‖<min e d := by simpa only [Metric.mem_ball,dist_zero_right] using hQz
      exact h.trans_le (min_le_right _ _)
    have hX : (H x).IsHermitian := by
      dsimp only [H]
      rw [ginibreHermitianCoordinateMap_apply]
      exact isHermitian_ginibreHermitianRealCoordinates _
    have hY : (H (b • z)).IsHermitian := by
      dsimp only [H]
      rw [ginibreHermitianCoordinateMap_apply]
      exact isHermitian_ginibreHermitianRealCoordinates _
    have hXd : ‖H x‖<d := (le_max_left _ _).trans_lt hQd
    have hYd : ‖H (b • z)‖<d := (le_max_right _ _).trans_lt hQd
    have hGroup : E (F z)=E x*E (b • z) := by
      apply Subtype.ext
      simp only [E,ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply]
      change ginibreMatrixExponential (Complex.I • H (F z))=
        ginibreMatrixExponential (Complex.I • H x)*ginibreMatrixExponential (Complex.I • H (b • z))
      have hR : H (F z)=ginibreHermitianLogProduct (H x) (H (b • z)) :=
        ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hHerm _ _ hX hY hXd hYd)
      rw [hR,hExp _ _ hXd hYd]
    have hCout : C (θ (F z)) = E x*E (b • z) := ((hθ (R (p z)) hZ).2).trans hGroup
    have hCIn : C (θ (b • z))=E (b • z) := (hθ (b • z) hBz).2
    have hDom : θ (b • z)∈ginibreCayleyTranslationDomain (E x) := by
      rw [mem_ginibreCayleyTranslationDomain_iff]
      change IsUnit (1+(E x*C (θ (b • z))).val).det
      rw [hCIn,← hCout]
      exact isUnit_det_one_add_ginibreCayleyCoordinateUnitary _
    refine ⟨?_,hDom⟩
    apply ginibreCayleyCoordinateUnitary_injective k₀
    change C (θ (F z))=C (ginibreCayleyCoordinateTranslation (E x) (θ (b • z)))
    exact hCout.trans ((congrArg (fun w ↦ E x*w) hCIn).symm.trans
      (ginibreCayleyCoordinateUnitary_translation _ _ hDom).symm)
  have hLaw : (θ ∘ F)=ᶠ[𝓝 y] (fun z ↦ L (θ (b • z))) := by
    filter_upwards [(continuous_norm.continuousAt.comp hpDiff.continuousAt).eventually (Iio_mem_nhds hp)] with z hz
    exact (hPoint z hz).1
  exact ginibreExponentialChartDensity_mul_abs_det_scaled_leftTranslation (E x) b F y hFDiff
    (hθ (b • y) hIn).1 (hθ (R (p y)) hOut).1 (hPoint y hp).2 hLaw

end NHBandPoisson
