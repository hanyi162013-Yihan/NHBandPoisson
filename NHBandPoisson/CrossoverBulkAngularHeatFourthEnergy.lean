module

public import NHBandPoisson.CrossoverBulkAngularHeatLag
public import NHBandPoisson.CrossoverCenterPhysicalJointRemainder
public import NHBandPoisson.CrossoverCompactBridgeLogEnergy
public import NHBandPoisson.CrossoverCyclicInverseFourthEnergy

/-! The fourth moment of a heat step transfers to the moving-bulk
inverse-filtered chart, uniformly away from the edge. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

theorem sum_fourth_norm_crossoverBulkAngularFilteredLog_le
    {δ q : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hBulk : q≤1-δ)
    (ζ : G→M) (x : J[l]→G) :
    (∑ i,‖crossoverBulkAngularFilteredLog q ζ x i‖^4)≤
      (((k+1:ℝ)*(2/(1-(1-δ/2))^2))^4)*(∑ i,(ginibreMatrixOperatorNorm (ζ (x i)))^4) := by
  let r := 1-δ/2
  let C := 2/(1-r)^2
  let a := ginibreAngularIncrementWeight q
  let b := 1-a
  let Y := crossoverBulkAngularFilteredLog q ζ x
  have hr₀ : 0≤r := by unfold r; linarith
  have hr₁ : r<1 := by unfold r; linarith
  have hq₁ : q<1 := by linarith
  have hb : 1/2≤b := (ginibreAngularIncrementWeight_contracts q hq hq₁).1
  have ha : |(-a/b)|≤r := by
    change |(-ginibreAngularIncrementWeight q/(1-ginibreAngularIncrementWeight q))|≤r
    rw [← crossoverScalarARParameter_eq_compact q hq hq₁]
    exact (crossoverScalarAR_coefficients hq hδ hδ₁ hBulk).2.1
  have hFilter :
      (∑ i,ginibreMatrixOperatorNorm (Y i)^4)≤C^4*(∑ i,ginibreMatrixOperatorNorm (ζ (x i))^4) := by
    open scoped Matrix.Norms.Operator in
    have h := sum_fourth_norm_ginibreCyclicLinearFilterInverse_le (E:=M) (finRotate (l+1)).symm a b
      (l+1) (Nat.succ_pos _) hr₀ hr₁ hb ha (ζ ∘ x)
    exact h
  calc
    _ ≤ ∑ i,(k+1:ℝ)^4*ginibreMatrixOperatorNorm (Y i)^4 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (l2_norm_le_rank_mul_ginibreMatrixOperatorNorm (Y i)) 4
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hFilter (by positivity)).trans_eq (by unfold C r; ring)

theorem exists_eventually_integral_crossoverBulkAngularHeatFourthEnergy_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T)
    (q : ℕ→ℝ) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (ζ : G→M) (hζ : Measurable ζ) {C : ℝ} (hC : 0≤C)
    (hMom : open scoped Matrix.Norms.Operator in
      ∀ u : ℝ, 0<u → u≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) u)
        MemLp ζ 4 η ∧ eLpNorm ζ 4 η≤ENNReal.ofReal (C*Real.sqrt u)) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,
      let ν := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let E (x : J[l n]→G) := ∑ i,‖crossoverBulkAngularFilteredLog (q n) ζ x i‖^4
      Integrable E ν ∧ (∫ x,E x ∂ν)≤B*(l n+1:ℝ)*(t n)^2 := by
  obtain ⟨D,hD,hMom₄⟩ := exists_eventually_integral_crossoverCompactBridge_logPower_le
    (k+1) hT l t ht ht₀ hTime hl ζ (p:=4) (by decide) hC hMom
  let K := ((k+1:ℝ)*(2/(1-(1-δ/2))^2))^4
  have hK : 0≤K := by unfold K; positivity
  refine ⟨K*D,mul_nonneg hK hD,?_⟩
  filter_upwards [hMom₄,hBulk] with n hn hq ν E
  let D₀ (x : J[l n]→G) := ∑ i,ginibreMatrixOperatorNorm (ζ (x i))^4
  have hE : Measurable E := Finset.measurable_sum _ fun i _ ↦
    (((measurable_pi_apply i).comp (measurable_crossoverBulkAngularFilteredLog (q n) ζ hζ)).norm).pow_const 4
  have h₀ (x : J[l n]→G) : 0≤E x := Finset.sum_nonneg fun i _ ↦ pow_nonneg (norm_nonneg _) _
  have hBound (x : J[l n]→G) : E x≤K*D₀ x :=
    sum_fourth_norm_crossoverBulkAngularFilteredLog_le hδ hδ₁ hq.1 hq.2 ζ x
  have hI : Integrable E ν := (hn.1.const_mul K).mono' hE.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (h₀ x)]; exact hBound x)
  refine ⟨hI,(integral_mono hI (hn.1.const_mul K) hBound).trans ?_⟩
  rw [integral_const_mul]
  have h := hn.2
  change (∫ x,D₀ x ∂ν)≤D*(l n+1:ℝ)*(Real.sqrt (t n))^4 at h
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (ht n).le] at h
  exact (mul_le_mul_of_nonneg_left h hK).trans_eq (by ring)

end NHBandPoisson
