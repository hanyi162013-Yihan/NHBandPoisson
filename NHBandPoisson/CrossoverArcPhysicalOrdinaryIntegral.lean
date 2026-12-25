module

public import NHBandPoisson.CrossoverArcPhysicalRadialMean
public import NHBandPoisson.CrossoverRankOneSchurOrdinary

/-! The angular chart turns the actual companion integrand into
the marked physical determinant with an integrated ordinary factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "X" => F×F
local notation "K" => X×Fin l
local notation "M" => Matrix F F ℂ

def crossoverArcCompanionRadialJacobian (b : J→ℝ) : ℂ :=
  ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
    crossoverNormalBorderSign (K⊕K) (X⊕X)

theorem crossoverArcPhysicalCompanionFactor_eq_radialIntegrand (hL : 3≤l+1)
    (k : ℕ) (b y : J→ℝ) (hb : (∑ i,b i)=0) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ))
    (a g : J→ℂ) (w : ℂ) (r : J→ℝ) :
    crossoverArcPhysicalCompanionFactor b a g w
      (fun i ↦ crossoverRankOneScalarMatrix (r i:ℂ)) (crossoverRankOneAngularFrame y) k=
      crossoverArcCompanionRadialJacobian b*crossoverArcCenteredCompanionRadialIntegrand k b y a g w r := by
  unfold crossoverArcPhysicalCompanionFactor
  rw [crossoverArcPhysicalCompanionSpecial_eq_canonicalWeightedBorder b y hb m hy a g w (fun i ↦ (r i:ℂ))]
  change (((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
    (crossoverNormalBorderSign (K⊕K) (X⊕X)*
      (crossoverArcCenteredCompanionMatrix b y a g w (fun i ↦ (r i:ℂ))).det))*
    (∏ i : J, (ginibreRingOrdinaryRedistributedFactor (fun _ : F ↦ a i+w*g i)
      (fun j ↦ crossoverRankOneScalarMatrix (r j:ℂ)) (crossoverRankOneAngularFrame y) i)^k)=_
  simp only [crossoverRankOneOrdinaryRedistributedFactor_eq hL _ r y m hy,
    crossoverArcCompanionRadialJacobian,crossoverArcCenteredCompanionRadialIntegrand]
  ring

theorem integral_crossoverArcPhysicalCompanionFactor_angularFrame_eq_radial (hL : 3≤l+1)
    (k : ℕ) (b y : J→ℝ) (hb : (∑ i,b i)=0) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ))
    (a g : J→ℂ) (w : ℂ) :
    let W := ((1+k:ℕ):ℝ≥0)
    (∫ R : J→M,crossoverArcPhysicalCompanionFactor b a g w R (crossoverRankOneAngularFrame y) k
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1))=
      crossoverArcCompanionRadialJacobian b*
        ∫ r,crossoverArcCenteredCompanionRadialIntegrand k b y a g w r
          ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ)) := by
  intro W
  let f (x : ℝ) := crossoverRankOneScalarMatrix (x:ℂ)
  have hW : 0<(W:ℝ) := by unfold W; positivity
  have hf : Measurable f := ((Complex.continuous_ofReal).smul (continuous_const (y := (1:M)))).measurable
  let : IsProbabilityMeasure (expMeasure (W:ℝ)) := isProbabilityMeasure_expMeasure hW
  have hν : MeasurePreserving (fun (r : J→ℝ) i ↦ f (r i))
      (Measure.pi (fun _ : J ↦ expMeasure (W:ℝ)))
      (Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)) := by
    have hLaw := ginibreScaledWishartLaw_rankOne_eq_expMap hW
    rw [hLaw]
    exact measurePreserving_pi _ _ fun _ ↦ ⟨hf,rfl⟩
  have hF : Continuous (fun R : J→M ↦ crossoverArcPhysicalCompanionFactor b a g w R (crossoverRankOneAngularFrame y) k) := by
    have hDiag : Continuous (fun R : J→M ↦ ginibreRingFlavorDiagonal
        (fun i ↦ R i*(crossoverRankOneAngularFrame y i).val)) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      by_cases hij : (i.1,i.2.1)=(j.1,j.2.1)
      · simp only [ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,hij,ite_true]
        fun_prop
      · simpa only [ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,hij,ite_false,Matrix.zero_apply] using
          (continuous_const : Continuous fun _ : J→M ↦ (0:ℂ))
    unfold crossoverArcPhysicalCompanionFactor crossoverArcPhysicalCompanionSpecial ginibreFormalOrdinaryMatrix
    dsimp only
    fun_prop
  let : OpensMeasurableSpace (J→M) := inferInstanceAs (OpensMeasurableSpace (J→F→F→ℂ))
  rw [← hν.map_eq,integral_map hν.measurable.aemeasurable hF.aestronglyMeasurable]
  have hW' : (W:ℝ)=(k+1:ℝ) := by unfold W; push_cast; ring
  rw [hW']
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun r ↦ crossoverArcPhysicalCompanionFactor_eq_radialIntegrand hL k b y hb m hy a g w r

theorem integral_crossoverArcPhysicalCompanionFactor_angularFrame_eq_mean (hL : 3≤l+1)
    (k : ℕ) (b y : J→ℝ) (hb : (∑ i,b i)=0) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ))
    (a g : J→ℂ) (w : ℂ) (h₀ : ∀ i,crossoverArcCompanionRadialMoment k 0 a g w y i≠0) :
    let W := ((1+k:ℕ):ℝ≥0)
    (∫ R : J→M,crossoverArcPhysicalCompanionFactor b a g w R (crossoverRankOneAngularFrame y) k
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1))=
      crossoverArcCompanionRadialJacobian b*
        ((∏ i,crossoverArcCompanionRadialMoment k 0 a g w y i)*
          (crossoverArcCenteredCompanionMatrix b y a g w (crossoverArcCompanionRadialMean k a g w y)).det) := by
  intro W
  rw [integral_crossoverArcPhysicalCompanionFactor_angularFrame_eq_radial hL k b y hb m hy a g w,
    integral_crossoverArcCenteredCompanionRadialIntegrand_eq_mean k b y a g w h₀]

end NHBandPoisson
