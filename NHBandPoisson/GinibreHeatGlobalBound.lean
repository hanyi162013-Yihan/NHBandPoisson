module

public import NHBandPoisson.GinibreHeatWrappedMajorant

/-! A uniform principal-angle bound for the absolute heat density
multiplied by the squared circular Vandermonde. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "P" => ginibreTriangularDimension k

theorem norm_ginibreHeatWrappedScale_mul_pow (t : ℝ) (ht : 0<t) :
    ‖ginibreWeylHeatWrappedScale k t‖*(4*Real.pi/Real.sqrt t)^P =
      (∏ j : F, (j.val.factorial:ℝ))*(4*Real.pi)^P*ginibreHeatGaussianPrefactor k t := by
  let r := Real.sqrt t
  have hr : 0<r := Real.sqrt_pos.mpr ht
  have hF : (∏ j : F, (j.val.factorial:ℝ))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by exact_mod_cast i.val.factorial_ne_zero)
  have hPow : (r⁻¹)^P = ∏ i : F, (r⁻¹)^i.val := by
    rw [Finset.prod_pow_eq_pow_sum,ginibreTriangularDimension]
  unfold ginibreWeylHeatWrappedScale ginibreHeatGaussianPrefactor ginibreHeatHermiteRowScale
  simp only [norm_prod,norm_mul,norm_pow,Complex.norm_real]
  change (∏ i : F, ‖Real.sqrt (2*Real.pi)/r‖*‖r⁻¹‖^i.val)*(4*Real.pi/r)^P=_
  have hScale : (4*Real.pi/r)^P=(4*Real.pi)^P*(∏ i : F, (r⁻¹)^i.val) := by
    rw [div_eq_mul_inv,mul_pow,hPow]
  rw [Real.norm_of_nonneg (by positivity : 0≤Real.sqrt (2*Real.pi)/r),
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le),hScale]
  rw [mul_left_comm,← Finset.prod_mul_distrib]
  let D := ∏ j : F, (j.val.factorial:ℝ)
  let V := ∏ i : F, Real.sqrt (2*Real.pi)/r*((r^i.val)⁻¹)^2
  change (4*Real.pi)^P*(∏ i : F,
    Real.sqrt (2*Real.pi)/r*(r⁻¹)^i.val*(r⁻¹)^i.val)=D*(4*Real.pi)^P*(V/D)
  have hRows : (∏ i : F, Real.sqrt (2*Real.pi)/r*(r⁻¹)^i.val*(r⁻¹)^i.val)=V := by
    unfold V
    apply Finset.prod_congr rfl
    intro i _
    rw [inv_pow,sq,mul_assoc]
  rw [hRows]
  field_simp [show D≠0 from hF]

theorem norm_ginibreHeatCircularVandermonde_le (x : F → A) :
    ‖(Matrix.vandermonde (fun i ↦ (AddCircle.toCircle (x i):ℂ))).det‖ ≤ 2^P := by
  rw [det_ginibreVandermonde_pairs,norm_prod]
  calc
    _ ≤ ∏ _ : FlagLowerEntry k, (2:ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro p _
      exact (norm_sub_le _ _).trans (by norm_num)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,card_ginibreFlagLowerEntry]

theorem exists_ginibreHeatAngleReadout_weighted_bound (rank : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (t : ℝ) (θ : Fin rank → ℝ), 0<t → t≤1 →
      (∀ i, |θ i|≤Real.pi) →
      ‖(Matrix.vandermonde (fun i ↦ (AddCircle.toCircle (θ i:A):ℂ))).det‖^2 *
        ‖ginibreHeatAngleReadout t θ‖ ≤
      C*t^(-(rank:ℝ)^2/2)*Real.exp (-(∑ i : Fin rank, (θ i)^2)/(4*t)) := by
  let S := ∑' n : Fin rank → ℤ, ginibreHeatLiftWeight rank n
  let Q := ginibreFlatCompactVolumeConstant rank
  let E := ginibreWeylZeroEnergy rank
  let e := (rank:ℝ)^2/2
  have hS : 0≤S := tsum_nonneg (fun _ ↦ by unfold ginibreHeatLiftWeight; positivity)
  have hQ : 0<Q := by unfold Q ginibreFlatCompactVolumeConstant; positivity
  have hE : 0≤E := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  refine ⟨2^(ginibreTriangularDimension rank)*Real.exp (E/2)*(4*Real.pi)^(ginibreTriangularDimension rank)*(1+S)/
    (Q*(2*Real.pi)^e), by positivity, fun t θ ht ht₁ hθ ↦ ?_⟩
  let Δ := (Matrix.vandermonde (fun i : Fin rank ↦ (AddCircle.toCircle (θ i:A):ℂ))).det
  let D := ∏ j : Fin rank, (j.val.factorial:ℝ)
  let K := ginibreHeatAngleReadout t θ
  let L := ginibreWeylHeatWrappedScale rank t
  let G := Real.exp (-(∑ i : Fin rank, (θ i)^2)/(4*t))
  let B := (4*Real.pi/Real.sqrt t)^(ginibreTriangularDimension rank)
  let T := ginibreWeylHeatWrappedTerm t θ
  have hD : 0<D := Finset.prod_pos (fun i _ ↦ by exact_mod_cast i.val.factorial_pos)
  have hB : 0≤B := by dsimp [B]; positivity
  have hG : 0≤G := Real.exp_nonneg _
  have hSum : ‖∑' n : Fin rank → ℤ, T n‖ ≤ B*G*S := by
    have hMaj := (summable_ginibreHeatLiftWeight rank).mul_left (B*G)
    have hpt (n : Fin rank → ℤ) : ‖T n‖ ≤ (B*G)*ginibreHeatLiftWeight rank n :=
      ginibreHeatWrappedTerm_majorant t θ n ht ht₁ hθ
    have hT := hMaj.of_nonneg_of_le (fun n ↦ norm_nonneg (T n)) hpt
    exact (norm_tsum_le_tsum_norm hT).trans (by
      rw [← tsum_mul_left]
      exact hT.tsum_le_tsum hpt hMaj)
  have hNorm : D*(‖Δ‖*‖K‖) = Real.exp (t*E/2)*‖L‖*‖∑' n : Fin rank → ℤ, T n‖ := by
    have h := congrArg (fun z : ℂ ↦ ‖z‖) (ginibreUnitarySpectralHeat_wrapped t ht θ)
    simpa only [norm_mul,norm_prod,Complex.norm_natCast,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _),mul_assoc,D,Δ,K,L,T,E,ginibreHeatAngleReadout] using h
  have hBScale : ‖L‖*B = D*(4*Real.pi)^(ginibreTriangularDimension rank)*ginibreHeatGaussianPrefactor rank t :=
    norm_ginibreHeatWrappedScale_mul_pow t ht
  have hRad : ginibreHeatGaussianPrefactor rank t = (Q*(2*Real.pi)^e)⁻¹*t^(-e) := by
    rw [ginibreHeatGaussianPrefactor_eq_haarVolume rank t ht,
      Real.mul_rpow (by positivity : 0≤2*Real.pi) ht.le,← mul_assoc, mul_inv,
      Real.rpow_neg ht.le]
  have hV : ‖Δ‖ ≤ 2^(ginibreTriangularDimension rank) := norm_ginibreHeatCircularVandermonde_le (fun i ↦ (θ i:A))
  have hF : 0<ginibreHeatGaussianPrefactor rank t := ginibreHeatGaussianPrefactor_pos rank t ht
  have hExp : Real.exp (t*E/2)≤Real.exp (E/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right ht₁ hE]
  have hm : ‖Δ‖*‖K‖ ≤ Real.exp (t*E/2)*(4*Real.pi)^(ginibreTriangularDimension rank)*ginibreHeatGaussianPrefactor rank t*G*S := by
    apply le_of_mul_le_mul_left ?_ hD
    calc
      _ = Real.exp (t*E/2)*‖L‖*‖∑' n : Fin rank → ℤ, T n‖ := hNorm
      _ ≤ Real.exp (t*E/2)*‖L‖*(B*G*S) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = _ := by
        rw [show Real.exp (t*E/2)*‖L‖*(B*G*S) =
          (‖L‖*B)*(Real.exp (t*E/2)*G*S) by ring,hBScale]
        ring
  change ‖Δ‖^2*‖K‖ ≤ _
  rw [sq,mul_assoc]
  calc
    _ ≤ 2^(ginibreTriangularDimension rank)*(Real.exp (t*E/2)*(4*Real.pi)^(ginibreTriangularDimension rank)*ginibreHeatGaussianPrefactor rank t*G*S) :=
      mul_le_mul hV hm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ ≤ 2^(ginibreTriangularDimension rank)*(Real.exp (E/2)*(4*Real.pi)^(ginibreTriangularDimension rank)*ginibreHeatGaussianPrefactor rank t*G*(1+S)) := by
      gcongr
      linarith
    _ = _ := by rw [hRad]; dsimp [e,G]; ring

end NHBandPoisson
