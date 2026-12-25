module

public import NHBandPoisson.CrossoverBulkPositiveReferenceReadout
public import NHBandPoisson.CrossoverCenterPositiveGaussianCentering
public import NHBandPoisson.HermitianMatrixCongruence

/-! Coordinate-level identification of the unrestricted marginal
and the squared error from removing its spatial mean. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Fin.CommRing Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "I" => (F×F)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "M" => Matrix F F ℂ
local notation "Pair" => (Fin l→X)×(J→X)
local notation "μ" => Measure.pi (fun _ : J×I ↦ gaussianReal 0 1)

theorem crossoverBulkPositiveGaussianReference_eq_readout (w : ℕ→ℝ) (W : ℝ) (x : J×I→ℝ) (i : J) :
    crossoverBulkPositiveGaussianReference w W x i=
      (Real.sqrt W)⁻¹ • hermitianMatrixReadout (crossoverSourceFilteredHermitian (Finset.range (l+1)) w x i) := by
  unfold crossoverBulkPositiveGaussianReference
  rw [map_smul]
  congr 1
  rw [crossoverSourceFilteredHermitian,
    ← hermitianMatrixOfCoordinates_tangent_eq_crossoverCompactFrobeniusCoordinates,
    hermitianMatrixReadout_ofCoordinates]
  rfl

theorem measurable_crossoverBulkPositiveGaussianReference (w : ℕ→ℝ) (W : ℝ) :
    Measurable (crossoverBulkPositiveGaussianReference (l:=l) (k:=k) w W) := by
  apply Measurable.of_eval
  intro i
  simp only [crossoverBulkPositiveGaussianReference_eq_readout]
  exact ((continuous_hermitianMatrixReadout _).measurable.comp
    (continuous_crossoverSourceFilteredHermitian (k:=k+1) (Finset.range (l+1)) w i).measurable).const_smul (Real.sqrt W)⁻¹

set_option maxHeartbeats 4200000 in
theorem map_snd_crossoverHierarchicalFrameCoupling_eq_crossoverBulkPositiveGaussianReference
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (hL : 2≤l+1) :
    (crossoverHierarchicalFrameCoupling l q W (k+1)).map Prod.snd=
      (μ).map (crossoverBulkPositiveGaussianReference (k:=k) (l:=l) (crossoverScalarARWeight q (l+1)) W) := by
  let ρ := crossoverHierarchicalFrameCoupling l q W (k+1)
  let w := crossoverScalarARWeight q (l+1)
  let s := Real.sqrt W
  let T (Y : J→M) (i : J) := s⁻¹ • hermitianMatrixReadout (Y i)
  let A (z : Pair) (i : J) := hermitianMatrixOfCoordinates (s • z.2 i)
  let F₀ := crossoverSourceFilteredHermitian (k:=k+1) (L:=l+1) (Finset.range (l+1)) w
  have hLaw : ρ.map A=(μ).map F₀ :=
    map_crossoverSource_standardizedUnrestrictedFrame_eq_FrobeniusFilter hq hδ hδ₁ hBulk hW hL
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun Y : J→M ↦ s⁻¹ • hermitianMatrixReadout (Y i))
    exact ((continuous_hermitianMatrixReadout (k+1)).measurable.comp
      (measurable_pi_apply i)).const_smul s⁻¹
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro i
    have h : Measurable (fun z : Pair ↦ s • z.2 i) :=
      (continuous_const_smul s).measurable.comp ((measurable_pi_apply i).comp measurable_snd)
    exact (continuous_hermitianMatrixOfCoordinates _).measurable.comp h
  have hF₀ : Measurable F₀ := Measurable.of_eval fun i ↦
    (continuous_crossoverSourceFilteredHermitian _ _ i).measurable
  have hSnd : T ∘ A=Prod.snd := by
    funext z i
    change s⁻¹ • hermitianMatrixReadout (hermitianMatrixOfCoordinates (s • z.2 i))=z.2 i
    rw [hermitianMatrixReadout_ofCoordinates,smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr hW).ne',one_smul]
  have hRef : T ∘ F₀=crossoverBulkPositiveGaussianReference w W := by
    funext z i
    exact (crossoverBulkPositiveGaussianReference_eq_readout w W z i).symm
  have h := congrArg (fun ν : Measure (J→M) ↦ ν.map T) hLaw
  rwa [Measure.map_map hT hA,Measure.map_map hT hF₀,hSnd,hRef] at h

set_option maxHeartbeats 4700000 in
theorem integrable_and_integral_crossoverBulkPositiveGaussianReference_centering_le
    (w : ℕ→ℝ) {W : ℝ} (hW : 0<W) :
    let X₁ := crossoverBulkPositiveGaussianReference (l:=l) (k:=k) w W
    let X₂ := crossoverBulkPositiveGaussianReference (l:=l) (k:=k) (crossoverPinnedScalarFilter (l+1) w) W
    let E (z : J×I→ℝ) := ∑ i,‖X₁ z i-X₂ z i‖^2
    let T := (hermitianMatrixReadoutLinear (k+1)).toContinuousLinearMap
    Integrable E μ ∧ (∫ x,E x ∂μ)≤
      (‖T‖^2/W)*(((k+1:ℕ):ℝ)^2*(∑ j ∈ Finset.range (l+1),w j)^2) := by
  intro X₁ X₂ E T
  let A := crossoverSourceFilteredHermitian (k:=k+1) (L:=l+1) (Finset.range (l+1)) w
  let m (z : J×I→ℝ) := crossoverCenterPositiveMassMean (A z)
  let D (z : J×I→ℝ) := ((l+1:ℕ):ℝ)*ginibreHilbertSchmidtSq (m z)
  have hMean : Integrable D μ ∧ (∫ z,D z ∂μ)=((k+1:ℕ):ℝ)^2*(∑ j ∈ Finset.range (l+1),w j)^2 :=
    integrable_and_integral_crossoverCenterPositiveGaussianMean k l w
  have hE : Measurable E := Finset.measurable_fun_sum _ fun i _ ↦
    ((((measurable_pi_apply i).comp (measurable_crossoverBulkPositiveGaussianReference w W)).sub
      ((measurable_pi_apply i).comp (measurable_crossoverBulkPositiveGaussianReference _ W))).norm).pow_const 2
  have hDiff (z : J×I→ℝ) (i : J) : X₁ z i-X₂ z i=(Real.sqrt W)⁻¹ • T (m z) := by
    change crossoverBulkPositiveGaussianReference w W z i-
      crossoverBulkPositiveGaussianReference (crossoverPinnedScalarFilter (l+1) w) W z i=_
    simp only [crossoverBulkPositiveGaussianReference_eq_readout,crossoverSourceFilteredHermitian_pinned_eq_centered]
    change (Real.sqrt W)⁻¹ • T (A z i)-(Real.sqrt W)⁻¹ • T (A z i-m z)=_
    rw [← smul_sub,← map_sub,sub_sub_cancel]
  have hDom (z : J×I→ℝ) : E z≤(‖T‖^2/W)*D z := by
    have hT : ‖T (m z)‖^2≤‖T‖^2*ginibreHilbertSchmidtSq (m z) := calc
      _ ≤ (‖T‖*‖m z‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
      _ = ‖T‖^2*‖m z‖^2 := mul_pow _ _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (pow_le_pow_left₀ (norm_nonneg _) (l2_norm_le_sqrt_ginibreHilbertSchmidtSq (m z)) 2).trans_eq
          (Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' (m z)))
    simp only [E,hDiff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,
      Real.sq_sqrt hW.le,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hW.le))
      (Nat.cast_nonneg _)).trans_eq (by unfold D; ring)
  have hI : Integrable E μ := (hMean.1.const_mul (‖T‖^2/W)).mono' hE.aestronglyMeasurable
    (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hDom z)
  refine ⟨hI,(integral_mono hI (hMean.1.const_mul (‖T‖^2/W)) hDom).trans_eq ?_⟩
  rw [integral_const_mul,hMean.2]

end NHBandPoisson
