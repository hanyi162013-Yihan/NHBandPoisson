module

public import NHBandPoisson.CrossoverBulkAngularDecodedMean
public import NHBandPoisson.GinibreGeometricMemoryMoments

/-! The decoded left logs have uniformly bounded total squared
matrix energy under the spectral heat bridge. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

set_option maxHeartbeats 5500000 in
theorem exists_integrable_and_eventually_integral_crossoverBulkDecodedAngularEnergy_le
    {T b C s : ℝ} (hT : 0<T) (hb : 0≤b) (hb' : b<1) (hC : 0≤C) (hs : 0≤s)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (ζ : G→M) (hNorm : ∀ x,ginibreMatrixOperatorNorm (ζ x)≤s) {D : ℝ} (hD : 0≤D)
    (hMom : open scoped Matrix.Norms.Operator in
      ∀ v : ℝ,0<v → v≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
        MemLp ζ 2 η ∧ eLpNorm ζ 2 η≤ENNReal.ofReal (D*Real.sqrt v))
    (Z : ∀ n,(J[l n]→G)→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (a : ∀ n,(J[l n]→G)→G)
    (hMem : ∀ n x i,ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (Z n x) i)≤
      C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) i) :
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let E n (x : J[l n]→G) := ∑ i,‖crossoverCenterPhysicalAngularLog (a n x) (Z n x) i‖^2
    (∀ n,Integrable (E n) (ν n)) ∧
      ∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,(∫ x,E n x ∂ν n)≤B := by
  intro ν E
  let K := (((k+1:ℝ)*C)/(1-b))^2
  have hK : 0≤K := sq_nonneg _
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let X n (x : J[l n]→G) := ginibreCyclicCoordinateMatrix (Z n x)
  let F n (x : J[l n]→G) := ∑ i,ginibreMatrixOperatorNorm (ζ (x i))^2
  have hX n : Measurable (X n) := by
    change Measurable (fun x : J[l n]→G ↦ ginibreCyclicCoordinateMatrix (Z n x))
    exact measurable_crossoverCenterAngularChartMatrix (k:=k+1) (l:=l n) (hZ n)
  have hEq n x : E n x=∑ i,‖X n x i‖^2 := by simp only [E,X,norm_crossoverCenterPhysicalAngularLog_eq]
  have hE n : Measurable (E n) := by
    rw [show E n=(fun x ↦ ∑ i,‖X n x i‖^2) from funext (hEq n)]
    exact Finset.measurable_sum _ fun i _ ↦ (((measurable_pi_apply i).comp (hX n)).norm).pow_const 2
  have hE₀ n x : 0≤E n x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBound n x : E n x≤K*F n x := by
    rw [hEq]
    refine (sum_pow_ginibreGeometricMemory_bounds (finRotate (l n+1)).symm hb hb'
      (show 0≤(k+1:ℝ)*C by positivity) (fun i ↦ ‖X n x i‖)
      (fun i ↦ ginibreMatrixOperatorNorm (ζ (x i))) (fun _ ↦ norm_nonneg _) (fun _ ↦ NNReal.coe_nonneg _) ?_).1
    intro i
    exact (l2_norm_le_rank_mul_ginibreMatrixOperatorNorm _).trans
      ((mul_le_mul_of_nonneg_left (hMem n x i) (by positivity)).trans_eq (by ring))
  have hI n : Integrable (E n) (ν n) := by
    refine (integrable_const (K*((l n+1:ℝ)*s^2))).mono' (hE n).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hE₀ n x)]
    refine (hBound n x).trans (mul_le_mul_of_nonneg_left ?_ hK)
    calc
      F n x ≤ ∑ _ : J[l n],s^2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (NNReal.coe_nonneg _) (hNorm (x i)) 2
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨hI,?_⟩
  obtain ⟨B,hB,hPower⟩ := exists_eventually_integral_crossoverCompactBridge_logPower_le
    (k+1) hT l t ht ht₀ hTime hl ζ (p:=2) (by decide) hD hMom
  refine ⟨K*B*(T+1),by positivity,?_⟩
  filter_upwards [hPower,hTime.eventually_le_const (show T<T+1 by linarith)] with n hn htn
  refine (integral_mono (hI n) (hn.1.const_mul K) (hBound n)).trans ?_
  have hFn : (∫ x,F n x ∂ν n)≤B*(l n+1:ℝ)*t n := by
    have h := hn.2
    change (∫ x,F n x ∂ν n)≤B*(l n+1:ℝ)*(Real.sqrt (t n))^2 at h
    rwa [Real.sq_sqrt (ht n).le] at h
  change (∫ x,K*F n x ∂ν n)≤_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hFn hK).trans ?_
  calc
    _ = (K*B)*((l n+1:ℝ)*t n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htn (mul_nonneg hK hB)

end NHBandPoisson
