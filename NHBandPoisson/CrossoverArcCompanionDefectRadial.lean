module

public import NHBandPoisson.CrossoverArcPhysicalRadialMean
public import NHBandPoisson.CrossoverRankOneMixedDefectRadialIntegral

/-! A set of unresolved defect radials can be held fixed while all
remaining site-dependent ordinary weights are integrated exactly. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => (J⊕J)⊕(Unit⊕Unit)
local notation "Prev" => Equiv.symm (finRotate (l+1))

set_option maxHeartbeats 2700000 in
theorem crossoverArcCenteredCompanionMatrix_replaceRadials
    (b y : J→ℝ) (a g : J→ℂ) (w : ℂ) (S : Finset J) (R : J→ℂ) (z : S→ℂ) :
    crossoverArcCenteredCompanionMatrix b y a g w (crossoverRankOneReplaceRadials S z R)=
      crossoverArcCenteredCompanionMatrix b y a g w (crossoverRankOneReplaceRadials S 0 R)+
        ∑ i : S,z i • Matrix.vecMulVec (crossoverArcCompanionRadialColumn i.val)
          (crossoverArcCompanionRadialColumn i.val) := by
  let V (i : J) := Matrix.vecMulVec (crossoverArcCompanionRadialColumn i)
    (crossoverArcCompanionRadialColumn i)
  let F (i : J) : Matrix I I ℂ := if h : i∈S then z ⟨i,h⟩ • V i else 0
  have h (i : J) : crossoverRankOneReplaceRadials S z R i • V i=
      crossoverRankOneReplaceRadials S 0 R i • V i+F i := by
    by_cases hi : i∈S <;> simp [F,crossoverRankOneReplaceRadials,hi]
  have hSum : (∑ i : J,F i)=∑ i : S,z i • V i.val := by
    have hFilter : Finset.univ.filter (fun i : J ↦ i∈S)=S := by ext i; simp
    calc
      _=∑ i∈(Finset.univ.filter (fun i : J ↦ i∈S)),F i := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i∈S <;> simp [F,hi]
      _=_ := by
        rw [hFilter,← Finset.sum_attach S]
        simp only [F,Subtype.property,dite_true]
        rw [show S.attach=Finset.univ by ext i; simp]
  rw [crossoverArcCenteredCompanionMatrix_eq_rankOne b y a g w (crossoverRankOneReplaceRadials S z R),
    crossoverArcCenteredCompanionMatrix_eq_rankOne b y a g w (crossoverRankOneReplaceRadials S 0 R)]
  change _+(∑ i : J,crossoverRankOneReplaceRadials S z R i • V i)=
    _+(∑ i : J,crossoverRankOneReplaceRadials S 0 R i • V i)+∑ i : S,z i • V i.val
  simp_rw [h,Finset.sum_add_distrib]
  rw [hSum,add_assoc]

theorem integral_crossoverArcCenteredCompanionRadialRetained_eq_mean
    (k : ℕ) (b y : J→ℝ) (a g : J→ℂ) (w : ℂ) (S : Finset J) (R : J→ℂ)
    (h₀ : ∀ i∈S,crossoverArcCompanionRadialMoment k 0 a g w y i≠0) :
    let W := (k+1:ℝ)
    let q (i : J) := ((‖a i+w*g i‖^2:ℝ):ℂ)
    let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
    (∫ r : S→ℝ,(∏ i : S,(q i.val+T i.val*(r i:ℂ))^k)*
      (crossoverArcCenteredCompanionMatrix b y a g w
        (crossoverRankOneReplaceRadials S (fun i ↦ (r i:ℂ)) R)).det
      ∂Measure.pi (fun _ : S ↦ expMeasure W))=
      (∏ i : S,crossoverArcCompanionRadialMoment k 0 a g w y i.val)*
      (crossoverArcCenteredCompanionMatrix b y a g w
        (crossoverRankOneReplaceRadials S (fun i ↦ crossoverArcCompanionRadialMean k a g w y i.val) R)).det := by
  intro W q T
  have hW : 0<W := by unfold W; positivity
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e := crossoverRadialScalingEquiv S W hW.ne'
  have he : MeasurePreserving e (Measure.pi (fun _ : S ↦ expMeasure 1))
      (Measure.pi (fun _ : S ↦ expMeasure W)) := measurePreserving_crossoverUnitExpScale_pi hW
  rw [← he.integral_comp']
  let A := crossoverArcCenteredCompanionMatrix b y a g w (crossoverRankOneReplaceRadials S 0 R)
  let v (i : S) := crossoverArcCompanionRadialColumn i.val
  let f (i : S) (x : ℝ) := (q i.val+T i.val*(x/W:ℝ))^k
  let s (_ : S) (x : ℝ) := ((x/W:ℝ):ℂ)
  let E (r : S→ℂ) := (A+∑ i : S,r i • Matrix.vecMulVec (v i) (v i)).det
  have hE (r : S→ℂ) : (crossoverArcCenteredCompanionMatrix b y a g w
      (crossoverRankOneReplaceRadials S r R)).det=E r :=
    congrArg Matrix.det (crossoverArcCenteredCompanionMatrix_replaceRadials b y a g w S R r)
  change (∫ x : S→ℝ,(∏ i,f i (x i))*(crossoverArcCenteredCompanionMatrix b y a g w
      (crossoverRankOneReplaceRadials S (fun i ↦ s i (x i)) R)).det ∂Measure.pi (fun _ : S ↦ expMeasure 1))=_
  simp_rw [hE]
  simpa only [E,crossoverArcCompanionRadialMean,crossoverArcCompanionRadialMoment,
    crossoverRankOneRadialMoment,pow_zero,mul_one,pow_one,W,q,T,f,s] using
    integral_weightedRankOneDet_eq_mean (fun _ : S ↦ expMeasure 1) A v v f s
    (fun i ↦ by simpa only [f,pow_zero,mul_one] using integrable_crossoverRankOneRadialMoment k 0 W (q i.val) (T i.val))
    (fun i ↦ by simpa only [f,s,pow_one] using integrable_crossoverRankOneRadialMoment k 1 W (q i.val) (T i.val))
    (fun i ↦ by simpa only [crossoverArcCompanionRadialMoment,crossoverRankOneRadialMoment,pow_zero,mul_one] using h₀ i.val i.property)

end NHBandPoisson
