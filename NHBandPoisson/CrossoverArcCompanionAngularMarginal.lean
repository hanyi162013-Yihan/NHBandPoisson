module

public import NHBandPoisson.CrossoverArcCompanionChartRemoval
public import NHBandPoisson.CrossoverRankOneMixedSchurFreeCoordinates

/-! Integrate the compact increments at fixed positive increments. This keeps
the real positive part in the same order as in the spatial Schur density. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin l → ℝ
local notation "V" => Fin l → ℝ × ℝ

def crossoverArcCompanionAngularMarginal (k : ℕ) (a g : J → ℂ) (w gauge : ℂ) (S : ℤ → Set V) (x : X) : ℂ :=
  ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1), ∫ y : X,
    (S m).indicator (crossoverArcCompanionPinnedSignedFactor m k a g w gauge) (fun i ↦ (x i,y i))

set_option maxHeartbeats 1000000 in
private theorem measurable_pinnedSigned (hl : 3≤l+1) (m : ℤ) (k : ℕ) (a g : J → ℂ) (w gauge : ℂ) :
    Measurable (crossoverArcCompanionPinnedSignedFactor m k a g w gauge) := by
  let T (v : V) := (crossoverPinnedRankOnePositive m v,crossoverPinnedRankOneAngle m v)
  let F (x : (J→ℝ)×(J→ℝ)) := crossoverArcCompanionSignedFactor k x.1 x.2 a g w gauge
  have hT : Measurable T := (continuous_crossoverPinnedRankOnePositive m).measurable.prodMk
    (continuous_crossoverPinnedRankOneAngle m).measurable
  have hF : Measurable F := measurable_crossoverArcCompanionSignedFactor hl k a g w gauge
  change Measurable (F ∘ T)
  exact hF.comp hT

theorem measurable_crossoverArcCompanionAngularMarginal (hl : 3≤l+1) (k : ℕ)
    (a g : J → ℂ) (w gauge : ℂ) {S : ℤ → Set V} (hS : ∀ m, MeasurableSet (S m)) :
    Measurable (crossoverArcCompanionAngularMarginal k a g w gauge S) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)
  apply Finset.measurable_fun_sum
  intro m _
  have hm := ((measurable_pinnedSigned hl m k a g w gauge).indicator (hS m)).comp e.symm.measurable
  let F (x y : X) := (S m).indicator (crossoverArcCompanionPinnedSignedFactor m k a g w gauge)
    (fun i ↦ (x i,y i))
  have hF : StronglyMeasurable (Function.uncurry F) := hm.stronglyMeasurable
  exact (hF.integral_prod_right' (ν:=volume)).measurable

theorem integrable_crossoverArcCompanionAngularMarginal_mul_test (k : ℕ) (a g : J → ℂ) (w gauge : ℂ)
    (S : ℤ → Set V) (f : X → ℂ)
    (hInt : ∀ m ∈ crossoverRankOneAdmissibleWindings (l+1), Integrable ((S m).indicator
      (fun v ↦ crossoverArcCompanionPinnedSignedFactor m k a g w gauge v*f (fun i ↦ (v i).1))) volume) :
    Integrable (fun x ↦ crossoverArcCompanionAngularMarginal k a g w gauge S x*f x) volume ∧
      (∫ x,crossoverArcCompanionAngularMarginal k a g w gauge S x*f x) =
        (crossoverRankOnePhysicalNormalization l k 0:ℂ)*
          crossoverArcCompanionChartIntegral k a g w gauge (fun _ v ↦ f (fun i ↦ (v i).1)) S := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)
  have he : MeasurePreserving e volume volume := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin l)
  let U := crossoverRankOneAdmissibleWindings (l+1)
  let F (m : ℤ) (v : V) := (S m).indicator
    (fun v ↦ crossoverArcCompanionPinnedSignedFactor m k a g w gauge v*f (fun i ↦ (v i).1)) v
  let H (m : ℤ) (x : X) := ∫ y : X,F m (e.symm (x,y))
  have hI (m : ℤ) (hm : m∈U) : Integrable (F m ∘ e.symm) ((volume : Measure X).prod volume) :=
    ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr (hInt m hm)
  have hH (m : ℤ) (hm : m∈U) : Integrable (H m) volume := (hI m hm).integral_prod_left
  have hEq (x : X) : crossoverArcCompanionAngularMarginal k a g w gauge S x*f x=∑ m∈U,H m x := by
    unfold crossoverArcCompanionAngularMarginal
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    let v : V := fun i ↦ (x i,y i)
    change (S m).indicator _ v*f x= (S m).indicator _ v
    by_cases hv : v∈S m
    · rw [indicator_of_mem hv,indicator_of_mem hv]
    · rw [indicator_of_notMem hv,indicator_of_notMem hv,zero_mul]
  refine ⟨(integrable_finsetSum U hH).congr (ae_of_all _ fun x ↦ (hEq x).symm),?_⟩
  simp_rw [hEq]
  rw [integral_finsetSum U hH]
  have hC := crossoverRankOnePhysicalNormalization_pos (δ:=1) zero_lt_one le_rfl l k 0 (by norm_num)
  unfold crossoverArcCompanionChartIntegral
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC.ne')]
  apply Finset.sum_congr rfl
  intro m hm
  change (∫ x : X,∫ y : X,(F m ∘ e.symm) (x,y))=∫ v,F m v
  rw [← integral_prod _ (hI m hm)]
  exact (he.symm e).integral_comp e.symm.measurableEmbedding _

theorem crossoverArcPrincipalAngularMarginal_scaled_re (hl : 0<l) (k : ℕ)
    (a g : J → ℂ) (w gauge : ℂ) (x : X) :
    let b := crossoverRankOneFreeArray x
    ((2*Real.pi)⁻¹)^l*(crossoverArcCompanionAngularMarginal k a g w gauge
      crossoverPinnedRankOnePrincipalChart x).re =
      (Real.exp (-(k+1:ℝ)*periodicEnergy 0 b) *
        Real.exp (-crossoverArcSpatialBlockPinAction (1+k) a (crossoverArcPhysicalMassShares b)) *
        ‖Complex.exp gauge‖^2) * (crossoverArcPhysicalSignedWindingMoment k b a g w).re := by
  intro b
  let P := Real.exp (-(k+1:ℝ)*periodicEnergy 0 b)
  let E := Real.exp (-crossoverArcSpatialBlockPinAction (1+k) a (crossoverArcPhysicalMassShares b))
  let G := ‖Complex.exp gauge‖^2
  let A := P*E*G
  let U := crossoverRankOneAdmissibleWindings (l+1)
  let R (m : ℤ) (y : X) := crossoverArcCompanionRadialJacobian b*
    ∫ t,crossoverArcCenteredCompanionRadialIntegrand k b (crossoverRankOneRealWindingArray m y) a g w t
      ∂Measure.pi (fun _ : J ↦ ProbabilityTheory.expMeasure (k+1:ℝ))
  let I := ∑ m∈U,∫ y in crossoverRankOneOpenWindingChart m,R m y
  have hInner (m : ℤ) : (∫ y : X,(crossoverPinnedRankOnePrincipalChart m).indicator
      (crossoverArcCompanionPinnedSignedFactor m k a g w gauge) (fun i ↦ (x i,y i))) =
      (A:ℂ)*(∫ y in crossoverRankOneOpenWindingChart m,R m y) := by
    rw [← integral_const_mul,← integral_indicator (measurableSet_crossoverRankOneOpenWindingChart m)]
    apply integral_congr_ae
    filter_upwards [ae_crossoverRankOneOpenWindingChart_iff hl m] with y hy
    let v : V := fun i ↦ (x i,y i)
    have hPair := crossoverRankOneFreeCoordinates_pair m (x,y)
    change crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) v=_ at hPair
    have hb : crossoverPinnedRankOnePositive m v=b := by unfold crossoverPinnedRankOnePositive; rw [hPair]; rfl
    have hY : crossoverPinnedRankOneAngle m v=crossoverRankOneRealWindingArray m y := by
      unfold crossoverPinnedRankOneAngle; rw [hPair]; rfl
    have hMem : v∈crossoverPinnedRankOnePrincipalChart m ↔ y∈crossoverRankOneOpenWindingChart m := by
      unfold crossoverPinnedRankOnePrincipalChart
      rw [mem_ofPred_eq,hY]
      exact hy.symm
    by_cases h : y∈crossoverRankOneOpenWindingChart m
    · change (crossoverPinnedRankOnePrincipalChart m).indicator _ v = _
      rw [indicator_of_mem (hMem.mpr h),indicator_of_mem h]
      unfold crossoverArcCompanionPinnedSignedFactor
      rw [hb,hY]
      rfl
    · change (crossoverPinnedRankOnePrincipalChart m).indicator _ v = _
      rw [indicator_of_notMem (mt hMem.mp h),indicator_of_notMem h]
  have hMarg : crossoverArcCompanionAngularMarginal k a g w gauge crossoverPinnedRankOnePrincipalChart x=(A:ℂ)*I := by
    unfold crossoverArcCompanionAngularMarginal
    simp_rw [hInner]
    rw [← Finset.mul_sum]
  let τ := ((2*Real.pi)⁻¹)^l
  have hWind : crossoverArcPhysicalSignedWindingMoment k b a g w=(τ:ℂ)*I := by
    unfold crossoverArcPhysicalSignedWindingMoment τ
    push_cast
    rfl
  rw [hMarg,hWind,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  change τ * (A * I.re) = A * (τ * I.re)
  ring

theorem crossoverArcFreeCompanionIntegrand_eq_angularMarginal (hl : 0<l) (k : ℕ)
    (a g : J → ℂ) (w gauge : ℂ) (x : X) :
    crossoverArcFreeCompanionIntegrand k a g w gauge x =
      ENNReal.ofReal (((2*Real.pi)⁻¹)^l*(crossoverArcCompanionAngularMarginal k a g w gauge
        crossoverPinnedRankOnePrincipalChart x).re) := by
  rw [crossoverArcPrincipalAngularMarginal_scaled_re hl k a g w gauge x]
  unfold crossoverArcFreeCompanionIntegrand
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

end NHBandPoisson
