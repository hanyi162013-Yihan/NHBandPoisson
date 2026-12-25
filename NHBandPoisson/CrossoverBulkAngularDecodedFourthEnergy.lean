module

public import NHBandPoisson.CrossoverBulkAngularHeatFourthEnergy
public import NHBandPoisson.GinibreGeometricMemoryMoments

/-! The same step moments control the nonlinear decoded logarithms
through their geometric memory bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

theorem exists_eventually_integral_crossoverBulkAngularDecodedFourthEnergy_le
    {T b D : ℝ} (hT : 0<T) (hb : 0≤b) (hb' : b<1) (hD : 0≤D)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (ζ : G→M) {C : ℝ} (hC : 0≤C)
    (hMom : open scoped Matrix.Norms.Operator in
      ∀ u : ℝ, 0<u → u≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) u)
        MemLp ζ 4 η ∧ eLpNorm ζ 4 η≤ENNReal.ofReal (C*Real.sqrt u))
    (X : ∀ n,(J[l n]→G)→J[l n]→M) (hX : ∀ n,Measurable (X n))
    (hMem : ∀ᶠ n in atTop,∀ x i,
      ginibreMatrixOperatorNorm (X n x i)≤D*ginibreGeometricMemory (finRotate (l n+1)).symm b
        (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) i) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,
      let ν := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let E (x : J[l n]→G) := ∑ i,‖X n x i‖^4
      Integrable E ν ∧ (∫ x,E x ∂ν)≤B*(l n+1:ℝ)*(t n)^2 := by
  obtain ⟨A,hA,hMom₄⟩ := exists_eventually_integral_crossoverCompactBridge_logPower_le
    (k+1) hT l t ht ht₀ hTime hl ζ (p:=4) (by decide) hC hMom
  let D₀ := (k+1:ℝ)*D
  let K := (D₀/(1-b))^4
  have hD₀ : 0≤D₀ := by unfold D₀; positivity
  have hK : 0≤K := by unfold K; positivity
  refine ⟨K*A,mul_nonneg hK hA,?_⟩
  filter_upwards [hMom₄,hMem] with n hn hm ν E
  let F (x : J[l n]→G) := ∑ i,ginibreMatrixOperatorNorm (ζ (x i))^4
  have hE : Measurable E := Finset.measurable_sum _ fun i _ ↦
    (((measurable_pi_apply i).comp (hX n)).norm).pow_const 4
  have h₀ (x : J[l n]→G) : 0≤E x := Finset.sum_nonneg fun i _ ↦ pow_nonneg (norm_nonneg _) _
  have hBound (x : J[l n]→G) : E x≤K*F x := by
    refine (sum_pow_ginibreGeometricMemory_bounds (finRotate (l n+1)).symm hb hb' hD₀
      (fun i ↦ ‖X n x i‖) (fun i ↦ ginibreMatrixOperatorNorm (ζ (x i))) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ NNReal.coe_nonneg _) ?_).2
    intro i
    exact (l2_norm_le_rank_mul_ginibreMatrixOperatorNorm (X n x i)).trans
      ((mul_le_mul_of_nonneg_left (hm x i) (by positivity)).trans_eq (by unfold D₀; ring))
  have hI : Integrable E ν := (hn.1.const_mul K).mono' hE.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (h₀ x)]; exact hBound x)
  refine ⟨hI,(integral_mono hI (hn.1.const_mul K) hBound).trans ?_⟩
  rw [integral_const_mul]
  have h := hn.2
  change (∫ x,F x ∂ν)≤A*(l n+1:ℝ)*(Real.sqrt (t n))^4 at h
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (ht n).le] at h
  exact (mul_le_mul_of_nonneg_left h hK).trans_eq (by ring)

end NHBandPoisson
