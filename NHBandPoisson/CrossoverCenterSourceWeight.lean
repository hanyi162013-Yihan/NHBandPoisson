module

public import NHBandPoisson.CrossoverCenterOrdinaryAngularPath
public import NHBandPoisson.CrossoverSourcePositiveActualCost
public import NHBandPoisson.CrossoverSchurDeterminantIntegration
public import NHBandPoisson.CrossoverSourceCompactWindingTest
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! Both centered source terms combine into a bounded path mark on the
interpolated compact paths and the limiting unitary loops. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator BoundedContinuousFunction

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "E" => EuclideanSpace ℂ (F×F)
local notation "P" => C(unitInterval,E)
local notation "X" => (C(unitInterval,F→ℝ)×C(unitInterval,F→F→ℂ))

def crossoverCenterSourceContinuumWeight (a : G) (d : F→ℂ) (A : M) (z : X×P) : ℂ :=
  Complex.exp (crossoverCenterAngularContinuumAction a d z.2 -
    (crossoverSourcePositiveContinuumCost A z.1 : ℂ))

set_option maxHeartbeats 1800000 in
theorem continuous_crossoverCenterSourceContinuumWeight (a : G) (d : F→ℂ) (A : M) :
    Continuous (crossoverCenterSourceContinuumWeight a d A) := by
  let A₁ : (F → ℂ) × P → ℂ := fun z ↦ crossoverCenterAngularContinuumAction a z.1 z.2
  let A₂ : X → ℝ := crossoverSourcePositiveContinuumCost A
  let D₁ : X × P → (F → ℂ) × P := fun z ↦ (d,z.2)
  let D₂ : X × P → X := Prod.fst
  have hA₁ : Continuous A₁ := continuous_crossoverCenterAngularContinuumAction a
  have hA₂ : Continuous A₂ := continuous_crossoverSourcePositiveContinuumCost A
  have hD₁ : Continuous D₁ := continuous_const.prodMk continuous_snd
  have hD₂ : Continuous D₂ := continuous_fst
  change Continuous (Complex.exp ∘ fun z ↦ (A₁ ∘ D₁) z - (A₂ ∘ D₂) z)
  exact Complex.continuous_exp.comp ((hA₁.comp hD₁).sub
    (Complex.continuous_ofReal.comp (hA₂.comp hD₂)))

def crossoverCenterSourceWeightRadius (d : F→ℂ) : ℝ :=
  Real.exp ((k+1:ℝ)*‖Matrix.diagonal d‖^2)

theorem crossoverCenterSourceWeightRadius_pos (d : F→ℂ) :
    0 < crossoverCenterSourceWeightRadius d := Real.exp_pos _

def crossoverCenterSourceContinuumTest (a : G) (d : F→ℂ) (A : M) : (X×P)→ᵇℂ :=
  (crossoverComplexClip (crossoverCenterSourceWeightRadius d) (crossoverCenterSourceWeightRadius_pos d)).compContinuous
    ⟨_,continuous_crossoverCenterSourceContinuumWeight a d A⟩

theorem norm_crossoverCenterAnchoredAngularPath_le_of_unitaries (a : G) (p : P)
    (hp : ∀ t,p t ∈ range (crossoverCompactUnitaryEmbedding (k:=k+1))) (t : unitInterval) :
    ‖crossoverCenterAnchoredAngularPath a p t‖ ≤ 1 := by
  obtain ⟨g,hg⟩ := hp t
  change ‖a.val * crossoverCompactAngularMatrix (p t)‖ ≤ 1
  rw [← hg, show crossoverCompactAngularMatrix (crossoverCompactUnitaryEmbedding g) = g.val from rfl]
  exact (CStarRing.norm_coe_unitary_mul a g.val).trans_le (CStarRing.norm_coe_unitary g).le

set_option maxHeartbeats 3400000 in
theorem norm_crossoverCenterAnchoredAngularPath_interpolated_le {l : ℕ}
    (a : G) (γ : Fin (l+1) → G) (t : unitInterval) :
    ‖crossoverCenterAnchoredAngularPath a (crossoverCompactBridgeInterpolatedPath l γ) t‖ ≤ 1 := by
  let j := crossoverLatticeCell l t
  let s := (l+1:ℝ)*(t:ℝ)-(j.val:ℝ)
  have h := (crossoverLatticeCell_bounds l t).2
  have hs₀ : 0 ≤ s := sub_nonneg.mpr h.1
  have hs₁ : s ≤ 1 := by unfold s; linarith only [h.2]
  let z := crossoverCompactBridgeGrid l γ
  let L : E →L[ℝ] M := (crossoverSourceCompactMatrixDecode (k+1)).restrictScalars ℝ
  let g (i : Fin (l+2)) : G := ginibreGroupIntervalProduct γ 0 i.val
  have hL (i : Fin (l+2)) : L (z i) = (g i).val := rfl
  change ‖a.val * L (crossoverLatticeInterpolatedPath l z t)‖ ≤ 1
  rw [CStarRing.norm_coe_unitary_mul a, crossoverLatticeInterpolatedPath_in_cell l z j t h.1 h.2]
  change ‖L ((1-s) • z j.castSucc + s • z j.succ)‖ ≤ 1
  rw [map_add, map_smul, map_smul, hL, hL]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs₁),Real.norm_of_nonneg hs₀,
    CStarRing.norm_coe_unitary,CStarRing.norm_coe_unitary,mul_one,mul_one,sub_add_cancel]

set_option maxHeartbeats 3700000 in
theorem re_crossoverCenterAngularContinuumAction_le (a : G) (d : F→ℂ) (v : P)
  (hU : ∀ t, ‖crossoverCenterAnchoredAngularPath a v t‖ ≤ 1) :
  (crossoverCenterAngularContinuumAction a d v).re ≤ (k+1:ℝ)*‖Matrix.diagonal d‖^2 := by
  let D := Matrix.diagonal d
  let p := projIcc (0:ℝ) 1 zero_le_one
  let f := crossoverCenterAngularOrbitalTrace a d v
  have hF : Continuous (fun t : ℝ ↦ f (p t)) := f.continuous.comp continuous_projIcc
  have hInt : IntervalIntegrable (fun t ↦ f (p t)) volume 0 1 := hF.intervalIntegrable _ _
  have hLoc (t : ℝ) : (f (p t)).re ≤ (k+1:ℝ)*‖D‖^2 := by
    let u := crossoverCenterAnchoredAngularPath a v (p t)
    change (uᴴ*D*u*Dᴴ).trace.re ≤ _
    refine (le_abs_self _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := norm_mul_le (uᴴ*D*u) Dᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h
    calc
      _ ≤ ‖uᴴ*D*u‖*‖D‖ := h
      _ ≤ (‖uᴴ*D‖*‖u‖)*‖D‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ((‖uᴴ‖*‖D‖)*‖u‖)*‖D‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ((1*‖D‖)*1)*‖D‖ := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr <;> exact hU _
      _ = _ := by ring
  change Complex.reCLM (∫ t : ℝ in 0..1,f (p t)) ≤ _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hInt]
  have hReal : IntervalIntegrable (fun t : ℝ ↦ (f (p t)).re) volume 0 1 :=
    (Complex.continuous_re.comp hF).intervalIntegrable _ _
  have hConst : IntervalIntegrable (fun _ : ℝ ↦ (k+1:ℝ)*‖D‖^2) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on zero_le_one hReal hConst (fun t _ ↦ hLoc t)
  change (∫ t : ℝ in 0..1,(f (p t)).re) ≤ _
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using h

theorem norm_exp_crossoverCenterAngularContinuumAction_le (a : G) (d : F→ℂ) (v : P)
    (hU : ∀ t, ‖crossoverCenterAnchoredAngularPath a v t‖ ≤ 1) :
    ‖Complex.exp (crossoverCenterAngularContinuumAction a d v)‖ ≤ crossoverCenterSourceWeightRadius d := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (re_crossoverCenterAngularContinuumAction_le a d v hU)

theorem norm_crossoverCenterSourceContinuumWeight_le (a : G) (d : F→ℂ) (A : M) (z : X×P)
    (hU : ∀ t, ‖crossoverCenterAnchoredAngularPath a z.2 t‖ ≤ 1) :
    ‖crossoverCenterSourceContinuumWeight a d A z‖ ≤ crossoverCenterSourceWeightRadius d := by
  have hAng := re_crossoverCenterAngularContinuumAction_le a d z.2 hU
  unfold crossoverCenterSourceContinuumWeight crossoverCenterSourceWeightRadius
  rw [Complex.norm_exp,Complex.sub_re,Complex.ofReal_re]
  exact Real.exp_le_exp.mpr ((sub_le_self _ (crossoverSourcePositiveContinuumCost_nonneg A z.1)).trans hAng)

theorem crossoverCenterSourceContinuumTest_eq_of_norm_le (a : G) (d : F→ℂ) (A : M) (z : X×P)
    (hU : ∀ t, ‖crossoverCenterAnchoredAngularPath a z.2 t‖ ≤ 1) :
    crossoverCenterSourceContinuumTest a d A z = crossoverCenterSourceContinuumWeight a d A z :=
  crossoverComplexClip_eq_self_of_norm_le (crossoverCenterSourceWeightRadius_pos d)
    (norm_crossoverCenterSourceContinuumWeight_le a d A z hU)

end NHBandPoisson
