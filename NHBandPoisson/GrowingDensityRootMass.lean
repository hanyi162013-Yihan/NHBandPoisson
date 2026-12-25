module

public import NHBandPoisson.KernelPathMass

/-! The common determinant mass prefactor is valid at an arbitrary
root, with both endpoint masses retained in the tilt. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def growingDensityRootMassTilt {n : ℕ} (μ : Fin (n+1)→ℝ) (r : Fin (n+1)) : ℝ :=
  Real.log (μ r/Real.sqrt (μ 0*μ (Fin.last n)))

theorem growingDensityRootMassTilt_exp {n : ℕ} {μ : Fin (n+1)→ℝ}
    (hμ : ∀ i, 0<μ i) (r : Fin (n+1)) :
    Real.exp (growingDensityRootMassTilt μ r)=μ r/(Real.sqrt (μ 0)*Real.sqrt (μ (Fin.last n))) := by
  unfold growingDensityRootMassTilt
  rw [Real.sqrt_mul (hμ 0).le,
    Real.exp_log (div_pos (hμ r) (mul_pos (Real.sqrt_pos.2 (hμ 0)) (Real.sqrt_pos.2 (hμ _))))]

/-- The factor remaining after extracting all bond masses is
`exp(H) D_r` for the root neighbor mass `S_r`. -/
theorem growingDensityKernelPathMassFactor_eq_rootTilt {n : ℕ}
    (μ : Fin (n+1)→ℝ) (hμ : ∀ i, 0<μ i) (r : Fin (n+1)) (Sr : ℝ) :
    Sr/(∏ i,μ i)*(∏ e : Fin n,Real.sqrt (μ e.castSucc*μ e.succ)) =
      Real.exp (growingDensityRootMassTilt μ r)*(Sr/μ r) := by
  rw [path_edgeSqrtMassProduct n μ hμ,growingDensityRootMassTilt_exp hμ r]
  have hP : (∏ i,μ i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (hμ i).ne')
  field_simp [hP,(hμ r).ne',(Real.sqrt_pos.2 (hμ 0)).ne',
    (Real.sqrt_pos.2 (hμ (Fin.last n))).ne']

end NHBandPoisson
