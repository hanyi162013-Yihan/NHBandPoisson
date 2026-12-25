module

public import NHBandPoisson.CrossoverArcCanonicalSourceBound
public import NHBandPoisson.CrossoverRankOneRadialSubstitution
public import NHBandPoisson.CrossoverRankOneRadialDeterminantTransfer

/-! Exact integration of the site-dependent ordinary weights in the
centered physical companion determinant on regular angular charts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "S" => J⊕J
local notation "I" => S⊕(Unit⊕Unit)
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverArcCenteredCompanionMatrix (b y : J→ℝ) (a g : J→ℂ) (w : ℂ) (R : J→ℂ) :
    Matrix I I ℂ :=
  crossoverArcCanonicalWeightedBorder b y g (crossoverRankOneRegularSiteEdge b y R 0)
    (crossoverArcActualCanonicalSource b a (fun i ↦ w*g i))

def crossoverArcCompanionRadialMoment (k p : ℕ) (a g : J→ℂ) (w : ℂ) (y : J→ℝ) (i : J) : ℂ :=
  crossoverRankOneRadialMoment k p (k+1:ℝ) ((‖a i+w*g i‖^2:ℝ):ℂ)
    (crossoverRankOneAngularFactor (y (Prev i)) (y i))

def crossoverArcCompanionRadialMean (k : ℕ) (a g : J→ℂ) (w : ℂ) (y : J→ℝ) (i : J) : ℂ :=
  crossoverArcCompanionRadialMoment k 1 a g w y i/crossoverArcCompanionRadialMoment k 0 a g w y i

def crossoverArcCompanionRadialColumn (i : J) : I→ℂ :=
  Pi.single (Sum.inl (Sum.inl i)) 1

theorem crossoverArcCenteredCompanionMatrix_eq_rankOne
    (b y : J→ℝ) (a g : J→ℂ) (w : ℂ) (R : J→ℂ) :
    crossoverArcCenteredCompanionMatrix b y a g w R =
      crossoverArcCenteredCompanionMatrix b y a g w 0 +
        ∑ i : J, R i • Matrix.vecMulVec (crossoverArcCompanionRadialColumn i) (crossoverArcCompanionRadialColumn i) := by
  have hD : crossoverRankOneRegularSiteEdge b y R 0 =
      crossoverRankOneRegularSiteEdge b y 0 0+Matrix.diagonal (Sum.elim R fun _ : J ↦ 0) := by
    have h := crossoverRankOneRegularSiteEdge_sub_radials 0 b y R 0
    simpa only [Pi.zero_apply,sub_zero] using (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  unfold crossoverArcCenteredCompanionMatrix crossoverArcCanonicalWeightedBorder
  rw [hD]
  ext (i|i) (j|j)
  all_goals
    simp only [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.vecMulVec_apply,crossoverArcCompanionRadialColumn,Pi.single_apply]
  · rcases i with i|i <;> rcases j with j|j
    · by_cases h : i=j
      · subst j
        simp
        abel
      · simp [h]
    all_goals simp [Matrix.diagonal_apply]
  all_goals simp

def crossoverArcCenteredCompanionRadialIntegrand (k : ℕ) (b y : J→ℝ)
    (a g : J→ℂ) (w : ℂ) (R : J→ℝ) : ℂ :=
  (∏ i : J, (((‖a i+w*g i‖^2:ℝ):ℂ)+
    crossoverRankOneAngularFactor (y (Prev i)) (y i)*(R i:ℂ))^k)*
    (crossoverArcCenteredCompanionMatrix b y a g w (fun i ↦ (R i:ℂ))).det

set_option maxHeartbeats 4800000 in
theorem integral_crossoverArcCenteredCompanionRadialIntegrand_eq_mean
    (k : ℕ) (b y : J→ℝ) (a g : J→ℂ) (w : ℂ)
    (h₀ : ∀ i, crossoverArcCompanionRadialMoment k 0 a g w y i≠0) :
    (∫ R,crossoverArcCenteredCompanionRadialIntegrand k b y a g w R
      ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))) =
      (∏ i,crossoverArcCompanionRadialMoment k 0 a g w y i)*
      (crossoverArcCenteredCompanionMatrix b y a g w (crossoverArcCompanionRadialMean k a g w y)).det := by
  let W := (k+1:ℝ)
  have hW : 0<W := by unfold W; positivity
  let : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure hW
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e := crossoverRadialScalingEquiv J W hW.ne'
  have he : MeasurePreserving e (Measure.pi (fun _ : J ↦ expMeasure 1))
      (Measure.pi (fun _ : J ↦ expMeasure W)) := by
    exact measurePreserving_crossoverUnitExpScale_pi hW
  rw [← he.integral_comp e.measurableEmbedding]
  let A := crossoverArcCenteredCompanionMatrix b y a g w 0
  let q (i : J) := ((‖a i+w*g i‖^2:ℝ):ℂ)
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  let f (i : J) (x : ℝ) := (q i+T i*(x/W:ℝ))^k
  let s (_ : J) (x : ℝ) := ((x/W:ℝ):ℂ)
  let E (R : J→ℂ) := (A+∑ i : J, R i • Matrix.vecMulVec (crossoverArcCompanionRadialColumn i)
    (crossoverArcCompanionRadialColumn i)).det
  have hE (R : J→ℂ) : (crossoverArcCenteredCompanionMatrix b y a g w R).det=E R :=
    congrArg Matrix.det (crossoverArcCenteredCompanionMatrix_eq_rankOne b y a g w R)
  change (∫ x : J→ℝ, (∏ i, f i (x i))*
      (crossoverArcCenteredCompanionMatrix b y a g w (fun i ↦ s i (x i))).det
      ∂Measure.pi (fun _ : J ↦ expMeasure 1))=_
  simp_rw [hE]
  simpa only [E,crossoverArcCompanionRadialMean,crossoverArcCompanionRadialMoment,
    crossoverRankOneRadialMoment,pow_zero,mul_one,pow_one,W,q,T,f,s] using
    integral_weightedRankOneDet_eq_mean (fun _ : J ↦ expMeasure 1) A
    crossoverArcCompanionRadialColumn crossoverArcCompanionRadialColumn f s
    (fun i ↦ by simpa only [f,pow_zero,mul_one] using integrable_crossoverRankOneRadialMoment k 0 W (q i) (T i))
    (fun i ↦ by simpa only [f,s,pow_one] using integrable_crossoverRankOneRadialMoment k 1 W (q i) (T i))
    (fun i ↦ by simpa only [crossoverArcCompanionRadialMoment,crossoverRankOneRadialMoment,pow_zero,mul_one] using h₀ i)

end NHBandPoisson
