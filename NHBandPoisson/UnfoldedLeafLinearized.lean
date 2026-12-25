module

public import NHBandPoisson.ScaledSpectralDiskCount
public import NHBandPoisson.IndependentBoxLaplace

/-! The linearized first moment of the independent array equals the
first moment of the cut configuration on the original probability space. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

namespace OpenPathPartition

variable {W ℓ : ℕ}

theorem integral_unfoldedRingLeafTest_eq_sum (P : OpenPathPartition ℓ)
    (s : ℝ) (z : ℂ) {g : ℂ → ℝ} (hg : Measurable g)
    (hg₀ : ∀ w, 0≤g w) (hg₁ : ∀ w, g w≤1) :
    (∫ A : BandMatrix W ℓ, ∑ j, g (P.unfoldedRingLeafEigenvalues s z A j) ∂matrixLaw W ℓ) =
      ∑ l : P.Leaf, ∫ A : BandMatrix W (P.leafLength l),
        ∑ j, g ((s:ℂ)*(orderedEigenvalues A j-z)) ∂openMatrixLaw W (P.leafLength l) := by
  let μ := matrixLaw W ℓ
  let G (l : P.Leaf) (A : BandMatrix W (P.leafLength l)) :=
    ∑ j, g ((s:ℂ)*(orderedEigenvalues A j-z))
  let T (l : P.Leaf) (A : BandMatrix W ℓ) := P.leafMatrix (cutPeriodicWrap A) l
  have hT (l : P.Leaf) : MeasurePreserving (T l) μ (openMatrixLaw W (P.leafLength l)) :=
    (measurePreserving_eval (μ := fun i ↦ openMatrixLaw W (P.leafLength i)) l).comp
      (P.measurePreserving_ringLeafMatrix W)
  have hS (l : P.Leaf) :
      Integrable (fun A ↦ G l (T l A)) μ := by
    have hm : Measurable (fun A ↦
        fun j ↦ (s:ℂ)*(orderedEigenvalues (T l A) j-z)) :=
      (measurable_unfoldedRingEigenvalues s z).comp (hT l).measurable
    exact integrable_configurationTest_sum μ hm hg hg₀ hg₁
  have hG (l : P.Leaf) : Measurable (G l) :=
    Finset.measurable_fun_sum _ (fun j _ ↦
      hg.comp (((measurable_orderedEigenvalues.eval (a := j)).sub_const z).const_mul _))
  have he (A : BandMatrix W ℓ) :
      (∑ j, g (P.unfoldedRingLeafEigenvalues s z A j)) = ∑ l, G l (T l A) := by
    rw [Fintype.sum_sigma]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ ↦ hS l)]
  apply Finset.sum_congr rfl
  intro l _
  change (∫ A, G l (T l A) ∂μ) = ∫ A, G l A ∂openMatrixLaw W (P.leafLength l)
  rw [← (hT l).map_eq, integral_map (hT l).measurable.aemeasurable (hG l).aestronglyMeasurable]

theorem sum_expectedBoxLinearized_eq_integral_unfoldedRingLeafTest (P : OpenPathPartition ℓ)
    (s : ℝ) (z : ℂ) {f : ℂ → ℝ} (hf : Measurable f) (hf₀ : ∀ w, 0≤f w) :
    (∑ l : P.Leaf, expectedBoxLinearized (fun l ↦ openMatrixLaw W (P.leafLength l))
      (fun l (A : BandMatrix W (P.leafLength l)) j ↦ f ((s:ℂ)*(orderedEigenvalues A j-z))) l) =
    ∫ A : BandMatrix W ℓ, ∑ j, (1-Real.exp (-f (P.unfoldedRingLeafEigenvalues s z A j)))
      ∂matrixLaw W ℓ := by
  let g (w : ℂ) := 1-Real.exp (-f w)
  have hg : Measurable g := measurable_const.sub (Real.measurable_exp.comp hf.neg)
  have h₀ (w : ℂ) : 0≤g w := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ w)))
  have h₁ (w : ℂ) : g w≤1 := sub_le_self _ (Real.exp_nonneg _)
  rw [integral_unfoldedRingLeafTest_eq_sum P s z hg h₀ h₁]
  rfl

end OpenPathPartition

end NHBandPoisson
