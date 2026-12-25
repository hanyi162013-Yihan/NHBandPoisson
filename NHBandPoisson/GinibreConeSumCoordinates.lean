module

public import NHBandPoisson.SchurFlagConeAnchor

/-! Splitting a positive field by its sum uses a translation in the omitted coordinate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin n → X)
local notation "S" => (Fin (n+1) → X)
local notation "F" => (Fin (n+1) → M)

def ginibreConeSumSlice (s : X) (y : V) : S :=
  Fin.cons (s-∑ i, y i) y

theorem sum_ginibreConeSumSlice (s : X) (y : V) : (∑ i, ginibreConeSumSlice s y i)=s := by
  rw [Fin.sum_univ_succ]
  simp [ginibreConeSumSlice]

theorem measurable_ginibreConeSumSlice :
    Measurable (fun p : X × V ↦ ginibreConeSumSlice p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact measurable_fst.sub ((Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j).comp measurable_snd)
  · exact (measurable_pi_apply j).comp measurable_snd

theorem lintegral_ginibreConeSumCoordinates {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : S, f x) = ∫⁻ s : X, ∫⁻ y : V, f (ginibreConeSumSlice s y) := by
  let : (volume : Measure X).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin k → ℝ)) (volume : Measure (FlagLowerEntry k → ℂ))
  let : SigmaFinite (volume : Measure X) :=
    inferInstanceAs (SigmaFinite ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (FlagLowerEntry k → ℂ))))
  let : SFinite (volume : Measure X) := inferInstance
  let F₁ (p : X × V) := f (Fin.cons p.1 p.2)
  let F₂ (p : X × V) := f (ginibreConeSumSlice p.1 p.2)
  have h₁ : Measurable F₁ := by
    apply hf.comp
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have h₂ : Measurable F₂ := hf.comp measurable_ginibreConeSumSlice
  change (∫⁻ x : S, f x ∂Measure.pi (fun _ : Fin (n+1) ↦ (volume : Measure X))) = _
  rw [lintegral_pi_fin_cons _ n hf]
  change (∫⁻ s : X, ∫⁻ y : V, F₁ (s,y)) = ∫⁻ s : X, ∫⁻ y : V, F₂ (s,y)
  rw [lintegral_lintegral_swap (μ:=(volume : Measure X)) (ν:=(volume : Measure V)) (f:=fun s y ↦ F₁ (s,y)) h₁.aemeasurable,
    lintegral_lintegral_swap (μ:=(volume : Measure X)) (ν:=(volume : Measure V)) (f:=fun s y ↦ F₂ (s,y)) h₂.aemeasurable]
  apply lintegral_congr
  intro y
  rw [← lintegral_add_right_eq_self (μ:=(volume : Measure X)) (f:=fun s ↦ F₂ (s,y)) (∑ i, y i)]
  apply lintegral_congr
  intro s
  simp [F₁,F₂,ginibreConeSumSlice]

def ginibreConeTupleDensity (G : F → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  (∏ i, hermitianConeWeight (x i))*G (fun i ↦ hermitianMatrixOfCoordinates (x i))

theorem measurable_ginibreConeTupleDensity {G : F → ℝ≥0∞} (hG : Measurable G) :
    Measurable (ginibreConeTupleDensity G) :=
  (Finset.measurable_fun_prod _ (fun i _ ↦ (measurable_hermitianConeWeight k).comp (measurable_pi_apply i))).mul
    (hG.comp (measurable_pi_iff.mpr fun i ↦
      (continuous_hermitianMatrixOfCoordinates k).measurable.comp (measurable_pi_apply i)))

theorem lintegral_ginibreConeTuple_sum (N : ℕ) {G : F → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x : S, complexWishartConeWeight N (∑ i, hermitianMatrixOfCoordinates (x i)) *
      G (fun i ↦ hermitianMatrixOfCoordinates (x i))
        ∂Measure.pi (fun _ : Fin (n+1) ↦ hermitianConeMeasure k)) =
    ∫⁻ s : X, complexWishartConeWeight N (hermitianMatrixOfCoordinates s) *
      ∫⁻ y : V, ginibreConeTupleDensity G (ginibreConeSumSlice s y) := by
  let A := hermitianMatrixOfCoordinatesLinear k
  let C (s : X) := complexWishartConeWeight N (hermitianMatrixOfCoordinates s)
  let D := ginibreConeTupleDensity G
  let K (x : S) := G (fun i ↦ hermitianMatrixOfCoordinates (x i))
  let W (x : S) := ∏ i, hermitianConeWeight (x i)
  have hC : Measurable C := (measurable_complexWishartConeWeight k N).comp
    (continuous_hermitianMatrixOfCoordinates k).measurable
  have hK : Measurable K := hG.comp (measurable_pi_iff.mpr fun i ↦
    (continuous_hermitianMatrixOfCoordinates k).measurable.comp (measurable_pi_apply i))
  have hW : Measurable W := Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_hermitianConeWeight k).comp (measurable_pi_apply i)
  have hSum : Measurable (fun x : S ↦ ∑ i, x i) :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  have hMeasure : Measure.pi (fun _ : Fin (n+1) ↦ hermitianConeMeasure k) =
      (volume : Measure S).withDensity W :=
    pi_eq_withDensity_prod_of_sigmaFinite (fun _ ↦ hermitianConeWeight)
      (fun _ ↦ measurable_hermitianConeWeight k) (fun _ ↦ inferInstanceAs (SigmaFinite (hermitianConeMeasure k)))
  have hA (x : S) : (∑ i, hermitianMatrixOfCoordinates (x i)) = hermitianMatrixOfCoordinates (∑ i, x i) :=
    (map_sum A _ _).symm
  simp_rw [hA]
  change (∫⁻ x, C (∑ i, x i)*K x ∂Measure.pi (fun _ : Fin (n+1) ↦ hermitianConeMeasure k)) = _
  have hCK : Measurable (fun x : S ↦ C (∑ i, x i)*K x) := (hC.comp hSum).mul hK
  rw [hMeasure,lintegral_withDensity_eq_lintegral_mul _ hW hCK]
  let P (x : S) := C (∑ i, x i)*D x
  have hP : Measurable P := (hC.comp hSum).mul (measurable_ginibreConeTupleDensity hG)
  have hRearrange (x : S) : W x*(C (∑ i, x i)*K x)=P x := by
    change W x*(C (∑ i, x i)*K x)=C (∑ i, x i)*(W x*K x)
    ac_rfl
  change (∫⁻ x : S, W x*(C (∑ i, x i)*K x))=_
  simp_rw [hRearrange]
  rw [lintegral_ginibreConeSumCoordinates hP]
  apply lintegral_congr
  intro s
  have hInner : Measurable (fun y : V ↦ D (ginibreConeSumSlice s y)) :=
    (measurable_ginibreConeTupleDensity hG).comp
      (measurable_ginibreConeSumSlice.comp (measurable_const.prodMk measurable_id))
  simp only [P,sum_ginibreConeSumSlice,lintegral_const_mul _ hInner]
  rfl

end NHBandPoisson
