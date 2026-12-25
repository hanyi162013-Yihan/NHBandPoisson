module

public import NHBandPoisson.CrossoverSpatialFullPinComparison
public import NHBandPoisson.CrossoverSpatialPinProductMeasure
public import NHBandPoisson.CrossoverSpatialMicroscopicRightProfile

/-! The microscopic source comparison is uniform on bounded spectral
and source sets and applies to bounded tests of the right profile. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])
local notation "Ω[" k "," l "]" => X[k,l] × ((P[k] → ℂ) × C[k,l])

theorem lintegral_crossoverSpatialPinCoordinateDifference_norm (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ) :
    (∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateDifference k l W ξ a p‖
      ∂crossoverSpatialPinProductMeasure k l W) =
      ∫⁻ x, crossoverSpatialMicroscopicPinDifferenceMassOn k l W x (crossoverSpatialPhysicalComplement x)
        ξ a univ ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0 := by
  rw [lintegral_crossoverSpatialPinProductMeasure k l W _ 
    (measurable_crossoverSpatialPinCoordinateDifference k l W ξ a).norm.ennreal_ofReal]
  apply lintegral_congr
  intro x
  unfold crossoverSpatialMicroscopicPinDifferenceMassOn
  rw [Measure.restrict_univ]
  rfl

theorem ginibreHilbertSchmidtSq_diagonal_sub_scalar_le {k : ℕ}
    (ξ : F[k] → ℂ) (a : ℂ) {B K : ℝ} (hB : ‖Matrix.diagonal ξ‖ ≤ B) (hK : ‖a‖ ≤ K) :
    ginibreHilbertSchmidtSq (Matrix.diagonal ξ-a • (1:M[k])) ≤ ((k+1:ℝ)*(B+K))^2 := by
  let A := Matrix.diagonal ξ-a • (1:M[k])
  have hA : ‖A‖ ≤ B+K := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_one, mul_one]
    exact add_le_add hB hK
  have hBK : 0 ≤ B+K := (norm_nonneg A).trans hA
  rw [ginibreHilbertSchmidtSq_eq_sum]
  calc
    _ ≤ ∑ _ : F[k], ∑ _ : F[k], (B+K)^2 := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) 
        ((norm_entry_le_ginibreL2OperatorNorm A i j).trans hA) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]; ring

set_option maxHeartbeats 6500000 in
theorem tendsto_crossoverSpatialPinCoordinateDifference_norm (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ)
    (hSource : ∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B ∧ (∀ i, ‖a n i‖ ≤ K)) :
    Tendsto (fun n ↦ ∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateDifference k (l n) (W n) (ξ n) (a n) p‖
      ∂crossoverSpatialPinProductMeasure k (l n) (W n)) atTop (𝓝 0) := by
  simp_rw [lintegral_crossoverSpatialPinCoordinateDifference_norm]
  let D₀ := ((k+1:ℝ)*(B+K))^2
  apply tendsto_crossoverSpatialMicroscopicPinDifferenceMass k hγ hK hB (sq_nonneg ((k+1:ℝ)*(B+K))) 
    l W hl hW hWpos hRatio ξ a
  refine hSource.mono fun n h ↦ ⟨h.1,h.2,fun i ↦ ginibreHilbertSchmidtSq_diagonal_sub_scalar_le
    (ξ n) (a n i) h.1 (h.2 i),?_⟩
  simpa only [zero_smul,sub_zero] using ginibreHilbertSchmidtSq_diagonal_sub_scalar_le
    (ξ n) (0:ℂ) h.1 (by simpa only [norm_zero] using hK)

set_option maxHeartbeats 6500000 in
theorem eventually_crossoverSpatialPinCoordinateDifference_norm_le_uniform (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ (ξ : F[k] → ℂ) (a : J[l n] → ℂ),
      ‖Matrix.diagonal ξ‖ ≤ B → (∀ i, ‖a i‖ ≤ K) →
      (∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateDifference k (l n) (W n) ξ a p‖
        ∂crossoverSpatialPinProductMeasure k (l n) (W n)) ≤ η := by
  classical
  let f (n : ℕ) (ξ : F[k] → ℂ) (a : J[l n] → ℂ) :=
    ∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateDifference k (l n) (W n) ξ a p‖
      ∂crossoverSpatialPinProductMeasure k (l n) (W n)
  let bad (n : ℕ) := ∃ ξ a, ‖Matrix.diagonal ξ‖ ≤ B ∧ (∀ i, ‖a i‖ ≤ K) ∧ η < f n ξ a
  have hChoice (n : ℕ) : ∃ ξ a, ‖Matrix.diagonal ξ‖ ≤ B ∧ (∀ i, ‖a i‖ ≤ K) ∧
      (bad n → η < f n ξ a) := by
    by_cases hn : bad n
    · obtain ⟨ξ,a,hξ,ha,hErr⟩ := hn
      exact ⟨ξ,a,hξ,ha,fun _ ↦ hErr⟩
    · have hz : Matrix.diagonal (0 : F[k] → ℂ) = 0 := by
        ext i j
        simp [Matrix.diagonal_apply]
      exact ⟨0,0,by rw [hz,norm_zero]; exact hB,
        fun _ ↦ by simpa only [Pi.zero_apply,norm_zero] using hK,fun h ↦ (hn h).elim⟩
  choose ξ a hξ ha hbad using hChoice
  have hL := tendsto_crossoverSpatialPinCoordinateDifference_norm k hγ hK hB l W hl hW hWpos hRatio ξ a
    (.of_forall fun n ↦ ⟨hξ n,ha n⟩)
  filter_upwards [hL.eventually_le_const hη] with n hn
  intro ξ' a' hξ' ha'
  exact le_of_not_gt fun h ↦ not_lt_of_ge hn (hbad n ⟨ξ',a',hξ',ha',h⟩)

set_option maxHeartbeats 7200000 in
theorem tendsto_crossoverSpatialPinCoordinateDifference_test (k : ℕ)
    {γ K B M : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ)
    (hSource : ∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B ∧ (∀ i, ‖a n i‖ ≤ K))
    (g : (n : ℕ) → Ω[k,l n] → ℂ) (hg : ∀ n p, ‖g n p‖ ≤ M) :
    Tendsto (fun n ↦ ∫ p, g n p*crossoverSpatialPinCoordinateDifference k (l n) (W n) (ξ n) (a n) p
      ∂crossoverSpatialPinProductMeasure k (l n) (W n)) atTop (𝓝 0) := by
  let f (n : ℕ) := ∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateDifference k (l n) (W n) (ξ n) (a n) p‖
    ∂crossoverSpatialPinProductMeasure k (l n) (W n)
  have hF : Tendsto f atTop (𝓝 0) :=
    tendsto_crossoverSpatialPinCoordinateDifference_norm k hγ hK hB l W hl hW hWpos hRatio ξ a hSource
  have hUpper : Tendsto (fun n ↦ ENNReal.ofReal M*f n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hF (Or.inr ENNReal.ofReal_ne_top)
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [hUpper.eventually_lt_const (ENNReal.ofReal_pos.mpr hr)] with n hn
  rw [dist_zero_right]
  apply (ENNReal.ofReal_lt_ofReal_iff hr).mp
  rw [ofReal_norm]
  exact (enorm_integral_crossoverSpatialPinCoordinateDifference_test_le k (l n) (W n) (ξ n) (a n)
    (g n) hM (hg n)).trans_lt hn

end NHBandPoisson
