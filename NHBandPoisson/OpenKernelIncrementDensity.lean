module

public import NHBandPoisson.OpenKernelAlignedEnergy

/-! Cancellation of the radial and constraint-volume factors in the
actual projected kernel density on free path increments. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix

namespace NHBandPoisson

theorem pinnedProfileMass_pos_of_log {n : ℕ} (x : Fin n → ℝ) (b : Fin (n+1)) :
    0 < pinnedProfileMass x b := by
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [pinnedProfileMass]
  · exact Real.exp_pos _

theorem exp_sum_logProfile_eq_prod_mass_pow {n : ℕ} (x : Fin n → ℝ) (W : ℕ) :
    Real.exp ((W : ℝ) * ∑ j, x j) = ∏ b, (pinnedProfileMass x b)^W := by
  rw [Fin.prod_univ_succ]
  simp only [pinnedProfileMass,Fin.cons_zero,Fin.cons_succ,one_pow,one_mul,Finset.mul_sum,Real.exp_sum,
    Real.exp_nat_mul]

noncomputable def kernelGammaNormalization (k n : ℕ) : ℝ≥0∞ :=
  (((k.factorial : ℕ) : ℝ≥0∞)⁻¹)^(n+1) *
    ((((k+1)*(n+1)-1).factorial : ℕ) : ℝ≥0∞)

/-- Exact aligned increment density before averaging the last-row
cofactors. All dependence on the mass scale cancels. -/
theorem pinnedGammaProfileDensity_mul_projectedWeight {k n : ℕ}
    (z : ℂ) (a : Fin (k+1)) (x : Fin n → ℝ)
    (o : Fin (k+1) → ℂ) (ho : directionLengthSq o = 1) :
    let i : Site (k+1) (n+1) := (Fin.last n,a)
    let μ := pinnedProfileMass x
    let v := alignedVector a μ
    let θ := ‖o a‖^2
    pinnedGammaProfileDensity k n x * openKernelProjectedWeight z i o v =
      kernelGammaNormalization k n *
        ENNReal.ofReal (openKernelThetaConstant z i θ * (openKernelNeighborMass v i.1 / μ i.1) *
          Real.exp (-((k+1 : ℕ) : ℝ) * openKernelEnergyWithOmission (‖z‖^2) θ i v)) *
        ∫⁻ A, ENNReal.ofReal (‖∑ d, kernelAnchoredRowCofactor
          (openKernelFullResidual v (shiftedBandMatrix A z)) i d * o d‖^2) ∂openMatrixLaw (k+1) (n+1) := by
  let W := k+1
  let m := W*(n+1)
  let i : Site W (n+1) := (Fin.last n,a)
  let μ := pinnedProfileMass x
  let v := alignedVector a μ
  let θ := ‖o a‖^2
  let D := ∑ b, μ b
  let P := ∏ b, (μ b)^W
  let Q := ∏ b, (μ b)⁻¹^W
  let C := openKernelThetaConstant z i θ
  let S := openKernelNeighborMass v i.1
  let E := Real.exp (-(W : ℝ)*openKernelEnergyWithOmission (‖z‖^2) θ i v)
  let J := ∫⁻ A, ENNReal.ofReal (‖∑ d, kernelAnchoredRowCofactor
    (openKernelFullResidual v (shiftedBandMatrix A z)) i d * o d‖^2) ∂openMatrixLaw W (n+1)
  let G := kernelGammaNormalization k n
  have hW : 0 < W := Nat.succ_pos k
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log x b
  have hD : 0 < D := Finset.sum_pos (fun b _ ↦ hμ b) Finset.univ_nonempty
  have hP : 0 < P := Finset.prod_pos fun b _ ↦ pow_pos (hμ b) W
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun b _ ↦ pow_nonneg (inv_nonneg.mpr (hμ b).le) W
  have hC : 0 ≤ C := by unfold C openKernelThetaConstant; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hcard : Fintype.card (DeletedSite i) = m-1 := by
    simp [DeletedSite,Fintype.card_subtype_compl,m,Nat.mul_comm]
  have hm : 0 < m := Nat.mul_pos hW (Nat.succ_pos n)
  have hDcancel : D⁻¹^m * D^(m-1) * D = 1 := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hm,← mul_pow,inv_mul_cancel₀ hD.ne',one_pow]
  have hPQ : P * Q = 1 := by
    unfold P Q
    simp_rw [inv_pow,Finset.prod_inv_distrib]
    exact mul_inv_cancel₀ hP.ne'
  have hg : pinnedGammaProfileDensity k n x = G * ENNReal.ofReal (P*D⁻¹^m) := by
    unfold pinnedGammaProfileDensity
    rw [exp_sum_logProfile_eq_prod_mass_pow x W]
    rfl
  have hp : openKernelProjectedWeight z i o v =
      ENNReal.ofReal (D^(m-1)) * ENNReal.ofReal (C*(S*Q)*E) *
        (ENNReal.ofReal (D / μ i.1)*J) := by
    unfold openKernelProjectedWeight
    rw [directionLengthSq_alignedVector _ _ (fun b ↦ (hμ b).le), hcard,
      openKernelProjectedActionDensity_eq_alignedEnergy hW z i o μ hμ,
      openKernelProjectedGramWeight_eq_alignedCofactors z i o ho μ hμ]
  change pinnedGammaProfileDensity k n x * openKernelProjectedWeight z i o v =
    G * ENNReal.ofReal (C*(S/μ i.1)*E) * J
  rw [hg,hp]
  calc
    _ = G * (ENNReal.ofReal (P*D⁻¹^m) * ENNReal.ofReal (D^(m-1)) *
        ENNReal.ofReal (C*(S*Q)*E) * ENNReal.ofReal (D/μ i.1)) * J := by ac_rfl
    _ = G * ENNReal.ofReal ((P*D⁻¹^m) * D^(m-1) * (C*(S*Q)*E) * (D/μ i.1)) * J := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hP.le (pow_nonneg (inv_nonneg.mpr hD.le) _)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (P*D⁻¹^m)*D^(m-1)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (P*D⁻¹^m)*D^(m-1)*(C*(S*Q)*E))]
    _ = _ := by
      have he : (P*D⁻¹^m) * D^(m-1) * (C*(S*Q)*E) * (D/μ i.1) = C*(S/μ i.1)*E := by
        calc
          _ = (P*Q) * (D⁻¹^m * D^(m-1)*D) * (C*(S/μ i.1)*E) := by ring
          _ = _ := by rw [hPQ,hDcancel,one_mul,one_mul]
      rw [he]

end NHBandPoisson
