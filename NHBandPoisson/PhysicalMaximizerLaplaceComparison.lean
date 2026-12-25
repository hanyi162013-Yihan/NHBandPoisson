module

public import NHBandPoisson.PhysicalMaximizerFiniteObservation

/-! Replacing both barycenters by block-mass maximizers perturbs a
Laplace test by at most its location modulus times the window count. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Classical NNReal

namespace NHBandPoisson

open FiniteBorelObservation

variable {W L : ℕ}

theorem periodicBarycenterActiveCard (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) :
    ((Finset.univ.filter (fun i ↦ (periodicBarycenterAtoms s z A i).2.1∈B)).card:ℝ)=
      2*(scaledBandWindowCount s z B A:ℝ) := by
  rw [Finset.card_filter,Nat.cast_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [apply_ite,Nat.cast_one,Nat.cast_zero]
  have hR := scaledBandWindowCount_cast_eq_sum s z B A
  simp only [indicator,Pi.one_apply] at hR
  change ((∑ j,if (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)∈B then (1:ℝ) else 0)+
    ∑ j,if (s:ℂ)*(orderedEigenvalues A j-z)∈B then (1:ℝ) else 0)=_
  rw [sum_unfoldedAdjoint_windowIndicator_eq,← hR,two_mul]

theorem abs_laplace_maximizer_sub_barycenter_le
    (hL : 0<L) (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L)
    (hSep : A.charpoly.Separable) (hSep' : Aᴴ.charpoly.Separable) {d ξ : ℝ}
    (hGood : periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) d A)
    (f : Test OrientedBarycenterPoint)
    (hMod : ∀ (b : Bool),∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d →
      |barycenterLaplaceSection f b (w,x)-barycenterLaplaceSection f b (w,y)|≤ξ) :
    |(laplace (periodicMaximizerObservation s z B A) f:ℝ)-
      (laplace (periodicBarycenterObservation s z B A) f:ℝ)|≤(2*ξ)*(scaledBandWindowCount s z B A:ℝ) := by
  let J := Finset.univ.filter (fun i ↦ (periodicBarycenterAtoms s z A i).2.1∈B)
  let x := periodicMaximizerAtoms s z A
  let y := periodicBarycenterAtoms s z A
  change |(laplace (ofAtoms J x) f:ℝ)-(laplace (ofAtoms J y) f:ℝ)|≤_
  rw [laplace_ofAtoms,laplace_ofAtoms]
  apply (abs_exp_neg_sub_exp_neg_le (Finset.sum_nonneg fun i _ ↦ (f (x i)).property)
    (Finset.sum_nonneg fun i _ ↦ (f (y i)).property)).trans
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i∈J,ξ := by
      apply Finset.sum_le_sum
      intro i hi
      have hB : (y i).2.1∈B := (Finset.mem_filter.mp hi).2
      have hN := abs_periodicMaximizerAtoms_sub_barycenter_le hL s z B A hSep hSep' hGood i hB
      have hx := periodicMaximizerAtoms_mark_mem_unitInterval s z A i
      have hy := periodicBarycenterAtoms_mark_mem_unitInterval s z A i
      rcases i with ⟨b,j⟩
      cases b
      · exact hMod false (y (false,j)).2.1 hB _ hx _ hy hN
      · exact hMod true (y (true,j)).2.1 hB _ hx _ hy hN
    _ = ξ*(J.card:ℝ) := by simp [nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [show (J.card:ℝ)=2*(scaledBandWindowCount s z B A:ℝ) from periodicBarycenterActiveCard s z B A]
      ring

theorem integral_abs_maximizerLaplace_sub_barycenter_le
    (hW : 0<W) (hL : 0<L) (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    {d ξ : ℝ} (hξ : 0≤ξ) (f : Test OrientedBarycenterPoint)
    (hMod : ∀ (b : Bool),∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d →
      |barycenterLaplaceSection f b (w,x)-barycenterLaplaceSection f b (w,y)|≤ξ) :
    let μ := matrixLaw W L
    (∫ A,|(laplace (periodicMaximizerObservation s z B A) f:ℝ)-
      (laplace (periodicBarycenterObservation s z B A) f:ℝ)| ∂μ)≤
      (2*ξ)*(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ)+
      μ.real {A | ¬periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) d A} := by
  intro μ
  let S := {A : BandMatrix W L | periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) d A}
  let F (A : BandMatrix W L) := (laplace (periodicMaximizerObservation s z B A) f:ℝ)
  let G (A : BandMatrix W L) := (laplace (periodicBarycenterObservation s z B A) f:ℝ)
  let K (A : BandMatrix W L) := (2*ξ)*(scaledBandWindowCount s z B A:ℝ)
  have hM : Measurable (fun q : BarycenterObservation ↦ (laplace q f:ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable
  have hF : Measurable F := hM.comp (measurable_periodicMaximizerObservation s z hB)
  have hG : Measurable G := hM.comp (measurable_periodicBarycenterObservation s z hB)
  have hK : Measurable K := ((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_scaledBandWindowCount s z hB)).const_mul _
  have hI : Integrable K μ := (integrable_scaledBandWindowCount_real μ s z hB).const_mul _
  change (∫ A,|F A-G A| ∂μ)≤(2*ξ)*(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ)+μ.real Sᶜ
  rw [← integral_const_mul]
  refine integral_abs_sub_le_of_ae_le_off μ hF hG hK hI
    (fun A ↦ mul_nonneg (mul_nonneg zero_le_two hξ) (Nat.cast_nonneg _))
    (fun A ↦ (laplace (periodicMaximizerObservation s z B A) f).property)
    (fun A ↦ (laplace (periodicBarycenterObservation s z B A) f).property) S ?_
  filter_upwards [ae_charpoly_separable (ℓ:=L) hW,ae_charpoly_adjoint_separable W L hW] with A hA hA' hAS
  exact abs_laplace_maximizer_sub_barycenter_le hL s z B A hA hA' hAS f hMod

theorem abs_integral_maximizerLaplace_sub_barycenter_le
    (hW : 0<W) (hL : 0<L) (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    {d ξ : ℝ} (hξ : 0≤ξ) (f : Test OrientedBarycenterPoint)
    (hMod : ∀ (b : Bool),∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d →
      |barycenterLaplaceSection f b (w,x)-barycenterLaplaceSection f b (w,y)|≤ξ) :
    let μ := matrixLaw W L
    |(∫ A,(laplace (periodicMaximizerObservation s z B A) f:ℝ) ∂μ)-
      (∫ A,(laplace (periodicBarycenterObservation s z B A) f:ℝ) ∂μ)|≤
      (2*ξ)*(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ)+
      μ.real {A | ¬periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) d A} := by
  intro μ
  have hM : Measurable (fun q : BarycenterObservation ↦ (laplace q f:ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable
  have hI := abs_integral_sub_le_integral_abs μ
    (hM.comp (measurable_periodicMaximizerObservation s z hB))
    (hM.comp (measurable_periodicBarycenterObservation s z hB))
    (fun _ ↦ Subtype.property _) (fun _ ↦ Subtype.property _)
  exact hI.trans (integral_abs_maximizerLaplace_sub_barycenter_le hW hL s z hB hξ f hMod)

end NHBandPoisson
