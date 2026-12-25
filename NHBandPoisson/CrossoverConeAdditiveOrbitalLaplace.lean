module

public import NHBandPoisson.GinibreGaussianWeylMeasure

/-! Real linear functionals on additive Haar orbits give the real
Harish-Chandra integral, in the same Frobenius coordinates as the
Gaussian Weyl law. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped InnerProductSpace Matrix.Norms.Elementwise RealInnerProductSpace

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

theorem inner_ginibreHermitianOrbitalReadout_trace {k : ℕ} (x z : V[k]) (u q : U[k]) :
    ⟪ginibreHermitianOrbitalReadout (x,u),ginibreHermitianOrbitalReadout (z,q)⟫ =
      (ginibreHermitianOrbitalMatrix x u*ginibreHermitianOrbitalMatrix z q).trace.re := by
  rw [PiLp.inner_apply]
  have h : (∑ p : GinibreHermitianComponent k, ⟪ginibreHermitianOrbitalReadout (x,u) p,
      ginibreHermitianOrbitalReadout (z,q) p⟫) =
      ∑ p : GinibreHermitianComponent k, ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix x u) p *
        ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix z q) p := by
    apply Finset.sum_congr rfl
    intro p _
    change ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix z q) p *
      ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix x u) p = _
    exact mul_comm _ _
  rw [h,sum_ginibreHermitianFrobeniusReadout_mul
    (isHermitian_ginibreHermitianOrbitalMatrix x u) (isHermitian_ginibreHermitianOrbitalMatrix z q)]

set_option maxHeartbeats 1800000 in
theorem integral_exp_inner_ginibreHermitianOrbitalReadout {k : ℕ} (x z : V[k]) (q : U[k]) :
    (∫ u : U[k], Real.exp ⟪ginibreHermitianOrbitalReadout (x,u),
      ginibreHermitianOrbitalReadout (z,q)⟫ ∂complexUnitaryHaar (Fin k)) =
      ginibreOrbitalRealIntegral x z := by
  let μ := complexUnitaryHaar (Fin k)
  let f (u : U[k]) := Real.exp ⟪ginibreHermitianOrbitalReadout (x,u),ginibreHermitianOrbitalReadout (z,q)⟫
  let D := Matrix.diagonal (fun i ↦ (x i:ℂ))
  let A := Matrix.diagonal (fun i ↦ (z i:ℂ))
  have hF : Continuous f := Real.continuous_exp.comp
    ((continuous_ginibreHermitianOrbitalReadout.comp (continuous_const.prodMk continuous_id)).inner continuous_const)
  change (∫ u, f u ∂μ) = _
  rw [← integral_mul_left_eq_self f q]
  let g (u : U[k]) := f (q*u)
  have hg : Continuous g := hF.comp (continuous_const.mul continuous_id)
  have hI := measurePreserving_inv_complexUnitaryHaar (I := Fin k)
  have hInt := integral_map (μ := μ) hI.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hI.map_eq] at hInt
  change (∫ u, g u ∂μ) = _
  rw [hInt]
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ ?_
  change Real.exp ⟪ginibreHermitianOrbitalReadout (x,q*u⁻¹), ginibreHermitianOrbitalReadout (z,q)⟫ =
    Real.exp (ginibrePairedOrbitalExponent (fun i ↦ (x i:ℂ)) (fun i ↦ (z i:ℂ)) u).re
  rw [inner_ginibreHermitianOrbitalReadout_trace]
  congr 1
  have h : ginibreHermitianOrbitalMatrix x (q*u⁻¹)*ginibreHermitianOrbitalMatrix z q =
      q.val*(u.valᴴ*D*u.val*A)*q.valᴴ := by
    change ((q.val*u.valᴴ)*D*(q.val*u.valᴴ)ᴴ)*(q.val*A*q.valᴴ) = _
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = q.val*(u.valᴴ*D*u.val*(q.valᴴ*q.val)*A)*q.valᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [complexUnitary_conjTranspose_mul,Matrix.mul_one]
  rw [h,Matrix.trace_mul_comm,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]
  rfl

theorem ginibreHermitianOrbitalReadout_smul {k : ℕ} (t : ℝ) (x : V[k]) (u : U[k]) :
    ginibreHermitianOrbitalReadout ((fun i ↦ t*x i),u) =
      t • ginibreHermitianOrbitalReadout (x,u) := by
  have h : ginibreHermitianOrbitalMatrix (fun i ↦ t*x i) u =
      (t:ℂ) • ginibreHermitianOrbitalMatrix x u := by
    change u.val*Matrix.diagonal (fun i ↦ ((t*x i:ℝ):ℂ))*u.valᴴ =
      (t:ℂ) • (u.val*Matrix.diagonal (fun i ↦ (x i:ℂ))*u.valᴴ)
    have hD : Matrix.diagonal (fun i ↦ ((t*x i:ℝ):ℂ)) =
        (t:ℂ) • Matrix.diagonal (fun i ↦ (x i:ℂ)) := by
      rw [← Matrix.diagonal_smul]
      congr 1
      funext i
      rw [Complex.ofReal_mul]
      rfl
    rw [hD,Matrix.mul_smul,Matrix.smul_mul]
  ext p
  change ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix (fun i ↦ t*x i) u) p =
    t*ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix x u) p
  rw [h]
  rcases p with i | p
  · change ((t:ℂ) * ginibreHermitianOrbitalMatrix x u i i).re = _
    simp [ginibreHermitianFrobeniusReadout,ginibreHermitianTangentComponent,hermitianMatrixReadout,Complex.mul_re]
  · rcases p with p | p
    · change Real.sqrt 2*((t:ℂ)*ginibreHermitianOrbitalMatrix x u p.1 p.2.val).re =
        t*(Real.sqrt 2*(ginibreHermitianOrbitalMatrix x u p.1 p.2.val).re)
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    · change Real.sqrt 2*((t:ℂ)*ginibreHermitianOrbitalMatrix x u p.1 p.2.val).im =
        t*(Real.sqrt 2*(ginibreHermitianOrbitalMatrix x u p.1 p.2.val).im)
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      ring

end NHBandPoisson
