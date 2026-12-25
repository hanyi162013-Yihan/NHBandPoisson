module

public import NHBandPoisson.GinibreLogProductDerivative

/-! The logarithms in the angular increment recursion agree with the exponential chart. -/

@[expose] public noncomputable section

open Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "operatorTopology" =>
  Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem exists_ginibreHermitianLogProduct_chart :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x z : M, ‖x‖ < δ → ‖z‖ < δ →
        ginibreMatrixExponential (Complex.I • ginibreHermitianLogProduct x z) =
          ginibreMatrixExponential (Complex.I • x)*ginibreMatrixExponential (Complex.I • z)) ∧
      (∀ x z : M, x.IsHermitian → z.IsHermitian → ‖x‖ < δ → ‖z‖ < δ →
        (ginibreHermitianLogProduct x z).IsHermitian) ∧
      (∀ z : M, ‖z‖ < δ → ginibreHermitianLogProduct 0 z = z) := by
  let : TopologicalSpace M := operatorTopology
  have hExp : Continuous (ginibreMatrixExponential (k:=k)) := NormedSpace.exp_continuous
  let f (x : M) := ginibreMatrixExponential (Complex.I • x)
  have hS : Continuous (fun x : M ↦ Complex.I • x) := by
    exact (Complex.I • (1 : M →L[ℂ] M)).continuous
  have hf : Continuous f := hExp.comp hS
  let g (p : M × M) := f p.1*f p.2
  have hg : Continuous g := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have h0 : f 0 = 1 := by simp only [f,smul_zero,ginibreMatrixExponential,exp_zero]
  have hg0 : g 0 = 1 := by
    change f 0*f 0=1
    rw [h0,mul_one]
  have hG : Tendsto g (𝓝 (0:M × M)) (𝓝 (1:M)) := by
    rw [← hg0]
    exact hg.continuousAt
  have hE := hG.eventually (eventually_ginibreMatrixExponential_logNear (k:=k))
  have hH := hG.eventually (eventually_ginibreHermitianLogNear_isHermitian (k:=k))
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff_ball.mp (hE.and hH)
  obtain ⟨s,hs,hS⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_ginibreMatrixLogNear_exp (k:=k))
  have hPoint (x z : M) (hx : ‖x‖ < min r s) (hz : ‖z‖ < min r s) :
      (x,z) ∈ Metric.ball (0 : M × M) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (hx.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))
  refine ⟨min r s,lt_min hr hs,fun x z hx hz ↦ ?_,fun x z hxH hzH hx hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · rw [ginibreHermitianLogProduct,ginibre_I_smul_hermitianLogNear]
    exact (hR _ (hPoint x z hx hz)).1
  · have hxU : f x ∈ unitary M := (ginibreHermitianExponential x hxH).property
    have hzU : f z ∈ unitary M := (ginibreHermitianExponential z hzH).property
    exact (hR _ (hPoint x z hx hz)).2 ((unitary M).mul_mem hxU hzU)
  · have hIz : (Complex.I • z) ∈ Metric.ball (0:M) s := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Complex.norm_I,one_mul]
      exact hz.trans_le (min_le_right _ _)
    have h := hS _ hIz
    unfold ginibreHermitianLogProduct ginibreHermitianLogNear
    change (-Complex.I) • ginibreMatrixLogNear (f 0*f z)=z
    rw [h0,one_mul,show f z = ginibreMatrixExponential (Complex.I • z) from rfl,h,
      smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

end NHBandPoisson
