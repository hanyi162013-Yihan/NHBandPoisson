module

public import NHBandPoisson.CrossoverRankOneRegularLikelihoodLaw
public import NHBandPoisson.CrossoverPalmGaussianCancellation

/-! The real and imaginary cubic factors contribute reciprocal
Gaussian expectations to the regular crossover integral. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

private theorem measurePreserving_group_pairs {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure γ] [IsFiniteMeasure δ] :
    MeasurePreserving (fun p : (A × B) × (C × D) ↦ ((p.1.1,p.2.1),p.1.2,p.2.2))
      ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h₀ := measurePreserving_prodAssoc α β (γ.prod δ)
  have h₁ := MeasurePreserving.symm _ (measurePreserving_prodAssoc β γ δ)
  have h₂ := (Measure.measurePreserving_swap (μ:=β) (ν:=γ)).prod (MeasurePreserving.id δ)
  have h₃ := measurePreserving_prodAssoc γ β δ
  have h₄ := MeasurePreserving.symm _ (measurePreserving_prodAssoc α γ (β.prod δ))
  exact h₄.comp (((MeasurePreserving.id α).prod (h₃.comp (h₂.comp h₁))).comp h₀)

theorem integral_crossoverCubicGaussian_exponential (v : ℝ≥0) :
    let μ := gaussianReal 0 v
    (∫ x : ℝ × ℝ, Complex.exp (-(x.1:ℂ)+Complex.I*(x.2:ℂ)) ∂μ.prod μ)=1 := by
  intro μ
  let f (x : ℝ) := -x
  have hLaw : HasLaw f μ μ := ⟨continuous_neg.measurable.aemeasurable,by
    unfold f μ
    rw [gaussianReal_map_neg,neg_zero]⟩
  have hI : Integrable (fun x ↦ Real.exp (f x)) μ := by
    simpa only [f,neg_one_mul] using (integrable_exp_mul_gaussianReal (μ:=0) (v:=v) (-1))
  let : NeZero μ := ⟨IsProbabilityMeasure.ne_zero _⟩
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hI
  have h := crossover_gaussian_exponential_phase_cancellation hLaw (fun _ ↦ (1:ℂ))
  rw [integral_const,probReal_univ,one_smul] at h
  simp only [mul_one,f,Complex.ofReal_neg,Complex.ofReal_exp,neg_neg] at h
  simp_rw [mul_comm (b:=Complex.I)] at h
  simp_rw [Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ ↦ Complex.exp (-(x:ℂ))) (fun x : ℝ ↦ Complex.exp (Complex.I*(x:ℂ))),mul_comm]
  exact h

local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneRegularWeightedReadout (φ : P × P → ℂ)
    (u : ℂ × ℂ × ℂ × (P × P)) : ℂ :=
  Complex.exp u.1*u.2.1*u.2.2.1*φ u.2.2.2

theorem continuous_crossoverRankOneRegularWeightedReadout {φ : P × P → ℂ} (hφ : Continuous φ) :
    Continuous (crossoverRankOneRegularWeightedReadout φ) := by
  unfold crossoverRankOneRegularWeightedReadout
  fun_prop

theorem integral_crossoverRankOneRegularWeightedReadout_limit (μ₁ μ₂ : ProbabilityMeasure P)
    (v : ℝ≥0) (z : ℝ) (d : ℂ) (φ : P × P → ℂ) (hφ : Continuous φ) :
    let G := gaussianReal 0 v
    let B₁ := (μ₁ : Measure P)
    let B₂ := (μ₂ : Measure P)
    (∫ u : (ℝ × P) × (ℝ × P), crossoverRankOneRegularWeightedReadout φ
      (crossoverRankOneRegularLimitReadout z d u) ∂(G.prod B₁).prod (G.prod B₂)) =
      (Complex.exp (z:ℂ)*d)*(∫ p, crossoverSpatialOverlapReadout unitIntervalPathMean p*φ p ∂B₁.prod B₂) := by
  intro G B₁ B₂
  let R (u : ℝ × ℝ) := Complex.exp (-(u.1:ℂ)+Complex.I*(u.2:ℂ))
  let H (p : P × P) := crossoverSpatialOverlapReadout unitIntervalPathMean p*φ p
  let T (x : (ℝ × P) × (ℝ × P)) := ((x.1.1,x.2.1),x.1.2,x.2.2)
  let K (x : (ℝ × ℝ) × (P × P)) := R x.1*H x.2
  have hR : Continuous R := by unfold R; fun_prop
  have hH : Continuous H := (continuous_crossoverSpatialOverlapReadout _).mul hφ
  have hK : Continuous K := hR.fst'.mul hH.snd'
  have h := measurePreserving_group_pairs G B₁ G B₂
  have hT : ((G.prod B₁).prod (G.prod B₂)).map T=(G.prod G).prod (B₁.prod B₂) := h.map_eq
  have hF : (fun u : (ℝ × P) × (ℝ × P) ↦ crossoverRankOneRegularWeightedReadout φ
      (crossoverRankOneRegularLimitReadout z d u)) =
      fun u ↦ (Complex.exp (z:ℂ)*d)*K (T u) := by
    funext u
    unfold crossoverRankOneRegularWeightedReadout crossoverRankOneRegularLimitReadout K T R H
    dsimp only
    rw [Complex.exp_add]
    ring
  rw [hF,integral_const_mul,← integral_map h.measurable.aemeasurable hK.aestronglyMeasurable,hT]
  change _*(∫ u, R u.1*H u.2 ∂(G.prod G).prod (B₁.prod B₂))=_
  rw [integral_prod_mul,integral_crossoverCubicGaussian_exponential,one_mul]

end NHBandPoisson
