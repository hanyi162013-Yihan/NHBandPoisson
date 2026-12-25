module

public import NHBandPoisson.CrossoverBulkRetainedRadialMark
public import NHBandPoisson.CrossoverShiftedSchurAngularWeight

/-! The physical source factors are jointly measurable in the
compact anchor and the radial, angular and positive coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V" => J×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "E[" Ω "]" => (J→M)×(Ω×(Fin l→X))

set_option maxHeartbeats 5200000 in
theorem measurable_crossoverBulkPhysicalShiftedRadialDeterminant_joint_anchor
    {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω→V) (hZ : Measurable Z) (a : ℂ) (d : F→ℂ) :
    Measurable (fun p : G×E[Ω] ↦ crossoverBulkPhysicalShiftedRadialDeterminant
      (fun _ ↦ p.1) Z a d p.2) := by
  let readout (p : G×E[Ω]) : E[G×Ω] := (p.2.1,((p.1,p.2.2.1),p.2.2.2))
  have hM : Measurable readout := (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  let anchor : G×Ω→G := Prod.fst
  let Z₀ : G×Ω→V := Z ∘ Prod.snd
  have hD : Measurable (crossoverBulkPhysicalShiftedRadialDeterminant anchor Z₀ a d) :=
    measurable_crossoverBulkPhysicalShiftedRadialDeterminant
      (show Measurable anchor from measurable_fst) (hZ.comp measurable_snd) a d
  have hEq : (fun p : G×E[Ω] ↦ crossoverBulkPhysicalShiftedRadialDeterminant (fun _ ↦ p.1) Z a d p.2) =
      crossoverBulkPhysicalShiftedRadialDeterminant anchor Z₀ a d ∘ readout := rfl
  rw [hEq]
  exact hD.comp hM

theorem measurable_crossoverSchurShiftedRadialExponent_joint_anchor
    {Ω : Type*} [MeasurableSpace Ω] (γ : Ω→J→G) (hγ : Measurable γ)
    (a : ℂ) (d : F→ℂ) (W : ℝ) :
    Measurable (fun p : G×Ω ↦ crossoverSchurShiftedRadialExponent a d W
      (fun i : J ↦ p.1*ginibreGroupIntervalProduct (γ p.2) 0 i.val)) :=
  (measurable_crossoverSchurShiftedRadialExponent a d W).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.mul
      ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp (hγ.comp measurable_snd)))

theorem measurable_crossoverBulkPhysicalBorderDeterminant_joint_anchor
    {Ω : Type*} [MeasurableSpace Ω] (Z : Ω→V) (hZ : Measurable Z)
    (W : ℝ) (a : ℂ) (ha : ‖a‖^2<1) (z : F→ℂ) (D A : M) :
    let γ (y : Ω) := crossoverCompactDecodedChartIncrements (Z y)
    let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm
    Measurable (fun p : G×E[Ω] ↦ crossoverBulkPhysicalBorderDeterminant a z
      (x p.2.2.2) (ginibreClosedHeightReadout p.1 (γ p.2.2.1)) p.2.1 W D A) := by
  intro γ x
  have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
  have hx : Measurable (fun p : G×E[Ω] ↦ x p.2.2.2) :=
    x.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hy : Measurable (fun p : G×E[Ω] ↦ ginibreClosedHeightReadout p.1 (γ p.2.2.1)) :=
    (measurable_ginibreClosedHeightReadout l).comp (measurable_fst.prodMk
      (hγ.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  exact measurable_crossoverBulkPhysicalBorderDeterminant_joint hx hy
    (measurable_fst.comp measurable_snd) W a ha z measurable_const measurable_const

end NHBandPoisson
