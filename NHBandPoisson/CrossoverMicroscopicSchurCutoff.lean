module

public import NHBandPoisson.CrossoverCanonicalMicroscopicCoordinates
public import NHBandPoisson.GinibrePhysicalSchurGaussianBound

/-! A fixed bound on the physical prefix turns the Schur energy
tail into a Euclidean cutoff on each microscopic triangular coordinate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "B" => FlagLowerEntry (k+1)
local notation "T" => B→ℂ
local notation "J" => Fin (l+1)
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => J→M
local notation "Y" => J→ComplexUnitary F

theorem ginibreCanonicalMicroscopicSchur_coordinate_energy_le (x : X)
    {b : ℝ} (hb : 0<b) (hB : ∀ i,‖ginibreFramePhysicalPrefix x i‖≤b)
    (d : F→ℂ) (u : T) {W : ℝ} (hW : 0<W) (j : B) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    (‖u j‖/b)^2≤W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d u) := by
  intro σ
  let A := (σ:ℂ) • schurFlagUpperOfSpectral d u
  let N := (l+1:ℝ)*W
  have hN : 0<N := mul_pos (by positivity) hW
  have hσ : 0<σ := inv_pos.mpr (Real.sqrt_pos.mpr hN)
  have hScale : σ^2=N⁻¹ := by
    unfold σ
    rw [inv_pow,Real.sq_sqrt hN.le]
  have hj : A j.1 j.2.val=(σ:ℂ)*u j := by
    rw [show A=(σ:ℂ) • schurFlagUpperOfSpectral d u from rfl,
      Matrix.smul_apply,smul_eq_mul,schurFlagUpperOfSpectral_strict]
  have hHS : ‖A j.1 j.2.val‖^2≤ginibreComplexFrobeniusSq A := by
    rw [ginibreComplexFrobeniusSq,Finset.sum_comm]
    have h₁ := Finset.single_le_sum (f:=fun i : F ↦ ‖A j.1 i‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j.2.val)
    have h₂ := Finset.single_le_sum (f:=fun i : F ↦ ∑ v : F,‖A i v‖^2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j.1)
    exact h₁.trans h₂
  rw [hj,norm_mul,Complex.norm_real,Real.norm_of_nonneg hσ.le,mul_pow] at hHS
  have hLower := ginibreRingPhysicalSchurCost_lower_height x A hb hB
  have hMult : 0≤W*((l+1:ℝ)*(b^2)⁻¹) := by positivity
  have hProd : W*((l+1:ℝ)*(b^2)⁻¹)=N*(b^2)⁻¹ := by
    unfold N
    ac_rfl
  calc
    _ = (W*((l+1:ℝ)*(b^2)⁻¹))*(σ^2*‖u j‖^2) := by
      rw [hProd,hScale,div_pow,div_eq_mul_inv]
      symm
      calc
        _ = (N*N⁻¹)*((b^2)⁻¹*‖u j‖^2) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel₀ hN.ne',one_mul,mul_comm]
    _ ≤ (W*((l+1:ℝ)*(b^2)⁻¹))*ginibreComplexFrobeniusSq A := mul_le_mul_of_nonneg_left hHS hMult
    _ ≤ _ := by
      rw [mul_assoc W]
      exact mul_le_mul_of_nonneg_left hLower hW.le

theorem lintegral_complexCoordinateScale_restrict_le
    {I : Type*} [Fintype I] (N : ℝ) (hN : 0<N)
    (f : (I→ℂ)→ℝ≥0∞) (hf : Measurable f)
    (K E : Set (I→ℂ)) (hK : MeasurableSet K) (hE : MeasurableSet E)
    (hMap : K⊆(fun t : I→ℂ ↦ (((Real.sqrt N)⁻¹:ℝ):ℂ) • t) ⁻¹' E) :
    (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card I*
      (∫⁻ t in K,f ((((Real.sqrt N)⁻¹:ℝ):ℂ) • t))≤
        (ENNReal.ofReal (N/Real.pi))^Fintype.card I*(∫⁻ t in E,f t) := by
  let σ := (Real.sqrt N)⁻¹
  let m := Fintype.card I
  have hσ : 0<σ := inv_pos.mpr (Real.sqrt_pos.mpr hN)
  have hσ₂ : σ^2=N⁻¹ := by unfold σ; rw [inv_pow,Real.sq_sqrt hN.le]
  have hσc : (σ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hBound := lintegral_complexCoordinateScale (σ:ℂ) hσc (hf.indicator hE)
  have hInt : (∫⁻ u in K,f ((σ:ℂ) • u))≤
      ∫⁻ u,E.indicator f ((σ:ℂ) • u) := by
    rw [← lintegral_indicator hK]
    refine lintegral_mono fun u ↦ ?_
    by_cases hu : u∈K
    · have hv : (σ:ℂ) • u ∈ E := hMap hu
      rw [indicator_of_mem hu,indicator_of_mem hv]
    · rw [indicator_of_notMem hu]
      exact zero_le
  have hFactor : (ENNReal.ofReal (Real.pi⁻¹))^m=
      (ENNReal.ofReal (N/Real.pi))^m*(ENNReal.ofReal (‖(σ:ℂ)‖^2))^m := by
    have hEq : (N/Real.pi)*N⁻¹=Real.pi⁻¹ := by
      rw [div_eq_mul_inv,mul_comm N,mul_assoc,mul_inv_cancel₀ hN.ne',mul_one]
    rw [Complex.norm_real,Real.norm_of_nonneg hσ.le,hσ₂,← mul_pow,
      ← ENNReal.ofReal_mul (by positivity : 0≤N/Real.pi),hEq]
  change (ENNReal.ofReal (Real.pi⁻¹))^m*(∫⁻ u in K,f ((σ:ℂ) • u))≤
    (ENNReal.ofReal (N/Real.pi))^m*(∫⁻ u in E,f u)
  refine (mul_le_mul' le_rfl hInt).trans_eq ?_
  rw [hFactor,mul_assoc,← ENNReal.ofReal_pow (sq_nonneg _),← hBound,lintegral_indicator hE]

end NHBandPoisson
