module

public import NHBandPoisson.GinibreBandedGramInverse
public import NHBandPoisson.GinibreL2InversePerturbation
public import NHBandPoisson.CyclicBlockGeometry

/-! A uniformly invertible reference gives local inverse bounds on a periodic band. -/

@[expose] public noncomputable section

open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

theorem isUnit_det_and_norm_entry_inv_ginibrePeriodicPerturbation
    {ℓ : ℕ} [NeZero ℓ] (site : I → Fin ℓ) {r : ℕ} (hr : 0<r)
    (A₀ A : M) (hU : IsUnit A₀.det)
    (hBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance (site i) (site j)) r A)
    {N K : ℝ} (hN : 1≤N) (hK : 1≤K) (hA₀ : ‖A₀‖≤N) (hA₀Inv : ‖A₀⁻¹‖≤K)
    (hPert : ‖A-A₀‖≤(2*K)⁻¹) :
    IsUnit A.det ∧ ‖A‖≤N+1 ∧ ‖A⁻¹‖≤2*K ∧
      ∀ i j : I, ‖A⁻¹ i j‖ ≤
        (1-(((N+1)*(2*K))^2)⁻¹)^((cyclicBlockDistance (site i) (site j)-r)/(r+r)) *
          ((N+1)*(2*K)^2) := by
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hρ : ‖A₀⁻¹‖*‖A-A₀‖≤1/2 := by
    refine (mul_le_mul hA₀Inv hPert (norm_nonneg _) hK₀.le).trans_eq ?_
    field_simp
  obtain ⟨hUnit,hInv⟩ := isUnit_det_ginibrePerturbed_and_inverse_le A₀ A hU
    (show (1/2:ℝ)<1 by norm_num) hρ
  have hInv' : ‖A⁻¹‖≤2*K := by
    norm_num at hInv
    linarith
  have hNorm : ‖A‖≤N+1 := by
    have hb : ‖A-A₀‖≤1 :=
      hPert.trans ((inv_le_one₀ (by positivity)).mpr (by linarith))
    calc
      ‖A‖ = ‖A₀+(A-A₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A₀‖+‖A-A₀‖ := norm_add_le _ _
      _ ≤ N+1 := add_le_add hA₀ hb
  refine ⟨hUnit,hNorm,hInv',fun i j ↦ ?_⟩
  exact norm_entry_inv_ginibreBanded_decay
    (fun u ↦ cyclicBlockDistance_self (site u))
    (fun u v ↦ cyclicBlockDistance_comm (site u) (site v))
    (fun u v w ↦ cyclicBlockDistance_triangle (site u) (site v) (site w))
    hr A hUnit hBand (by linarith) (by linarith) hNorm hInv' i j

end NHBandPoisson
