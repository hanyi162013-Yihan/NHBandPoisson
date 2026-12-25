module

public import NHBandPoisson.BoxUnmarkedSpectralDensity
public import NHBandPoisson.InverseSpectralMarkDimension

/-! Convert marked inverse moments to unweighted eigenpair integrals
with arbitrary matrix-dependent tests. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem boxMarkedSpectralSum_inversePow_eq_joint
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hR : ∀ b, R b b)
    (A : BandMatrix W ℓ) (a : Site W ℓ) (hS : A.charpoly.Separable)
    (hC : ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly)
    (k : ℕ) (F : ℂ × BandMatrix W ℓ → ℝ≥0∞) :
    boxMarkedSpectralSum (fun p ↦ R p.1.1 p.2.1)
      (fun p ↦ boxSpectralInversePowerMark R (k+1) p*F p) A =
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*∑ j, (boxTotalSpectralMark R A (orderedEigenvalues A j))⁻¹^k*
        F (orderedEigenvalues A j,A) := by
  let Z (j : Fin (Fintype.card (Site W ℓ))) := orderedEigenvalues A j
  let E (i : Site W ℓ) : AdjacentRowColumns R i ↪ Site W ℓ :=
    Function.Embedding.subtype (fun x : Site W ℓ ↦ R i.1 x.1)
  let M (z : ℂ) := boxTotalSpectralMark R A z
  change (((W*ℓ:ℕ):ℝ≥0∞)⁻¹) * (∑ i, ∑ j,
      gaussianRowSpectralMark W A (Z j) i (E i) * ((M (Z j))⁻¹^(k+1)*F (Z j,A))) = _
  apply congrArg (fun v : ℝ≥0∞ ↦ (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*v)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  change M (Z j)*((M (Z j))⁻¹^(k+1)*F (Z j,A))=(M (Z j))⁻¹^k*F (Z j,A)
  have hM : M (Z j)≠0 := boxTotalSpectralMark_ne_zero_of_regular R hW hR A _ a
    (mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j)
  rw [pow_succ,mul_comm ((M (Z j))⁻¹^k),← mul_assoc,← mul_assoc,
    ENNReal.mul_inv_cancel hM (boxTotalSpectralMark_ne_top R A _),one_mul]

theorem lintegral_openMarkedInversePow_eq_joint (hW : 0<W) (hℓ : 0<ℓ) (k : ℕ)
    {F : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, boxMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1)
      (fun p ↦ boxSpectralInversePowerMark OpenAdjacent (k+1) p*F p) z)=
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*∫⁻ A, (∑ j, (boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j))⁻¹^k*
        F (orderedEigenvalues A j,A)) ∂openMatrixLaw W ℓ := by
  let a : Site W ℓ := (⟨0,hℓ⟩,⟨0,hW⟩)
  have hS := ae_openCharpoly_separable (ℓ:=ℓ) hW
  have hC := ae_openCharpoly_coprime_principalMinors (ℓ:=ℓ) hW
  have hMeas : Measurable (fun A : BandMatrix W ℓ ↦ (∑ j,
      (boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j))⁻¹^k*F (orderedEigenvalues A j,A))) := by
    apply Finset.measurable_fun_sum
    intro j _
    have hP : Measurable (fun A : BandMatrix W ℓ ↦ (orderedEigenvalues A j,A)) :=
      (measurable_orderedEigenvalues.eval (a:=j)).prodMk measurable_id
    exact ((measurable_boxTotalSpectralMark OpenAdjacent |>.comp hP).inv.pow_const k).mul (hF.comp hP)
  have hH : Measurable (fun p ↦ boxSpectralInversePowerMark OpenAdjacent (k+1) p*F p) :=
    (measurable_boxSpectralInversePowerMark OpenAdjacent _).mul hF
  rw [← lintegral_openMarkedSpectralSum hW hH,← lintegral_const_mul _ hMeas]
  apply lintegral_congr_ae
  filter_upwards [hS,hC] with A hSep hCo
  exact boxMarkedSpectralSum_inversePow_eq_joint OpenAdjacent hW (fun _ ↦ Or.inl rfl) A a hSep hCo k F

/-- The irregular contribution to the second inverse moment is controlled
by the corresponding ordinary counting intensity times the dimension. -/
theorem lintegral_openMarkedSecondInv_le_dimension_mul_joint (hW : 0<W) (hℓ : 0<ℓ)
    {F : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, boxMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1)
      (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*F p) z)≤
      ENNReal.ofReal (3*(W:ℝ)*ℓ)*((((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*
        ∫⁻ A, (∑ j, F (orderedEigenvalues A j,A)) ∂openMatrixLaw W ℓ) := by
  rw [lintegral_openMarkedInversePow_eq_joint hW hℓ 1 hF]
  let D := ENNReal.ofReal (3*(W:ℝ)*ℓ)
  let a : Site W ℓ := (⟨0,hℓ⟩,⟨0,hW⟩)
  let G (A : BandMatrix W ℓ) := ∑ j, F (orderedEigenvalues A j,A)
  have hG : Measurable G := Finset.measurable_fun_sum _ fun j _ ↦
    hF.comp ((measurable_orderedEigenvalues.eval (a:=j)).prodMk measurable_id)
  have hI :
      (∫⁻ A, (∑ j, (boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j))⁻¹^1*
        F (orderedEigenvalues A j,A)) ∂openMatrixLaw W ℓ)≤
        D*(∫⁻ A, G A ∂openMatrixLaw W ℓ) := by
    rw [← lintegral_const_mul D hG]
    apply lintegral_mono_ae
    filter_upwards [ae_openCharpoly_separable (ℓ:=ℓ) hW,
      ae_openCharpoly_coprime_principalMinors (ℓ:=ℓ) hW] with A hSep hCo
    unfold G
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [pow_one]
    apply mul_le_mul_of_nonneg_right _ zero_le
    have hReg := mem_boxSpectralRegularSet_orderedEigenvalues A hSep hCo j
    exact inv_boxTotalSpectralMark_le_dimension OpenAdjacent hW (fun _ ↦ Or.inl rfl) A hSep hReg.2.1 a
      (fun i ↦ (eval_principalMinor_charpoly_ne_zero_iff A i _).mp (hReg.2.2 i))
  change _≤D*((((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A, G A ∂openMatrixLaw W ℓ))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hI zero_le

end NHBandPoisson
