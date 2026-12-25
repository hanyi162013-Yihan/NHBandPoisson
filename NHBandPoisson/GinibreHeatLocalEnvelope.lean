module

public import NHBandPoisson.GinibreHeatAngularEnergy
public import NHBandPoisson.GinibreSpectralHeatBridge

/-! The local Gaussian formula controls positive test integrals
supported on a fixed Hilbert–Schmidt neighborhood of the identity. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "A" => AddCircle (2*Real.pi)

theorem exists_ginibreHeatAngleReadout_gaussian_upper (rank : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (t : ℝ) (θ : Fin rank → ℝ), 0<t → t≤1 →
      (∀ i, |θ i|<ginibreHeatChartRadius rank) →
      ‖ginibreHeatAngleReadout t θ‖ ≤
        C*t^(-((rank:ℝ)^2/2))*Real.exp (-(∑ i : Fin rank, (θ i)^2)/(2*t)) := by
  obtain ⟨B,hB,hRel⟩ := exists_norm_ginibreHeatAngleReadout_relative rank
  let p := (rank:ℝ)^2/2
  let E := ginibreWeylZeroEnergy rank
  let δ := ginibreHeatChartRadius rank
  let D := Real.exp ((Fintype.card (FlagLowerEntry rank):ℝ)*δ^2)
  let c := (ginibreFlatCompactVolumeConstant rank*(2*Real.pi)^p)⁻¹
  have hc : 0<c := by unfold c ginibreFlatCompactVolumeConstant; positivity
  refine ⟨(1+B)*D*c*Real.exp (E/2),by positivity,fun t θ ht ht₁ hθ ↦ ?_⟩
  let s := ginibreUnitaryWrapSinc θ
  let G := ginibreHeatDiagonalGaussian t θ
  let P := ginibreHeatAnglePrefactor rank t
  let K := ginibreHeatAngleReadout t θ
  have hδ : 0≤δ := (ginibreHeatChartRadius_pos rank).le
  have hδ₁ : δ≤1/2 := ((ginibreHeatChartRadius_lt rank).le.trans (ginibreHeatCauchyRadius_le_half rank))
  have hs : 0<s := (ginibreUnitaryWrapSinc_neg_log_bounds θ hδ hδ₁ (fun i ↦ (hθ i).le)).1
  have hsB : s⁻¹≤D := (ginibreUnitaryWrapSinc_inverse_bounds θ hδ hδ₁ (fun i ↦ (hθ i).le)).2
  have hQ : 0<P*G := mul_pos (ginibreHeatAnglePrefactor_pos rank t ht) (Real.exp_pos _)
  have hRat : ‖(s:ℂ)*K/((P*G:ℝ):ℂ)‖≤1+B := by
    let z := (s:ℂ)*K/((P*G:ℝ):ℂ)
    have he : Real.exp (-1/(2*t))≤1 := (Real.exp_le_one_iff).mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    calc
      ‖z‖ = ‖(z-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_one,add_comm 1 B]
        exact add_le_add_left (le_trans (hRel t θ ht ht₁ hθ)
          ((mul_le_mul_of_nonneg_left he hB.le).trans_eq (mul_one _))) 1
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hs.le,Real.norm_of_nonneg hQ.le] at hRat
  have hKn : ‖K‖ ≤ (1+B)*s⁻¹*(P*G) := by
    have he := (div_le_iff₀ hQ).mp hRat
    have hD : ‖K‖ ≤ ((1+B)*(P*G))/s :=
      (le_div_iff₀ hs).mpr ((mul_comm ‖K‖ s).le.trans he)
    exact hD.trans_eq (by rw [div_eq_mul_inv]; ring) 
  have hG : 0≤G := Real.exp_nonneg _
  have hE : 0≤E := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hExp : Real.exp (t*E/2)≤Real.exp (E/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right ht₁ hE]
  have hPg : P=c*t^(-p)*Real.exp (t*E/2) := by
    dsimp only [P,ginibreHeatAnglePrefactor]
    rw [ginibreHeatGaussianPrefactor_eq_haarVolume rank t ht,
      Real.mul_rpow (by positivity : 0≤2*Real.pi) ht.le,← mul_assoc,mul_inv,
      ← Real.rpow_neg ht.le]
  calc
    _ ≤ (1+B)*s⁻¹*(P*G) := hKn
    _ ≤ (1+B)*D*(P*G) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsB (by positivity)) hQ.le
    _ ≤ (1+B)*D*((c*t^(-p)*Real.exp (E/2))*G) := by rw [hPg]; gcongr
    _ = _ := by dsimp [p,G,ginibreHeatDiagonalGaussian]; ring

end NHBandPoisson
