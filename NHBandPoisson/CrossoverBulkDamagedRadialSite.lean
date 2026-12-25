module

public import NHBandPoisson.GinibreOutsideChartIntegrand
public import NHBandPoisson.CrossoverWishartRadialDefectMass
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! An angularly damaged pair can keep the original radial integration.
A real shift dominates its ordinary determinant by a Wishart density
and preserves an exponential price for the angular gap. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "J" => Fin (l+1)
local notation "H" => HermitianMatrixCoordinates k

theorem posSemidef_sub_scalar_of_norm_sub_one_le (R : M) (hR : R.IsHermitian)
    {r v : ℝ} (h : ‖R-1‖≤r) (hv : v≤1-r) : (R-v • (1:M)).PosSemidef := by
  let D := R-1
  have hSelf : IsSelfAdjoint (-D) := ((hR.sub Matrix.isHermitian_one).isSelfAdjoint).neg
  have hP := Matrix.le_iff.mp (hSelf.le_algebraMap_norm_self)
  rw [norm_neg,Algebra.algebraMap_eq_smul_one,sub_neg_eq_add] at hP
  have hQ : ((1-v-‖D‖:ℝ) • (1:M)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by change 0≤1-v-‖R-1‖; linarith)
  have he : ((1-v-‖D‖:ℝ) • (1:M))+(‖D‖ • (1:M)+D)=R-v • (1:M) := by
    unfold D
    rw [sub_smul,sub_smul,one_smul]
    abel
  exact he ▸ hQ.add hP

def crossoverBulkDamagedRadialPenalty (n : ℕ) (r c : ℝ) (A : M) : ℝ≥0∞ :=
  if r<‖A-1‖ then ENNReal.ofReal (Real.exp (c*(n:ℝ)*(8*(k:ℝ)^2))) else 1

theorem measurable_crossoverBulkDamagedRadialPenalty (n : ℕ) (r c : ℝ) :
    Measurable (crossoverBulkDamagedRadialPenalty (k:=k) n r c) :=
  measurable_const.ite (measurableSet_lt measurable_const
    ((continuous_id.sub continuous_const).norm.measurable)) measurable_const

set_option maxHeartbeats 5200000 in
theorem lintegral_crossoverBulkDamagedRadialSite_le (hL : 3≤l+1) (n : ℕ) {w : ℝ} (hw : 0<w)
    (z : Fin k→ℂ) (Y : J→U) (i : J) {e qMax r c : ℝ} (he : 0≤e) (hz : ∀ i,‖z i‖≤e)
    (heq : e^2≤qMax) (hr : 0<r) (hrq : 2*r≤1-qMax) (hc : 0≤c)
    (hc' : c≤ginibreRingRadialAngularRate k r qMax) (f : M→ℝ≥0∞) (hf : Measurable f) :
    let Δ := ((e^2:ℝ):ℂ) • (1:M)
    let g := ginibreRingAngularGap Y i
    ginibreScaledWishartDensityConstant w k n *
      (∫⁻ x in ginibreRadialCone k 0,
        ENNReal.ofReal (Real.exp (-w*(hermitianMatrixOfCoordinates x).trace.re) *
          ‖ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ hermitianMatrixOfCoordinates x) Y i‖^n) *
          f (hermitianMatrixOfCoordinates x+Δ)) ≤
      ENNReal.ofReal (Real.exp (w*(k:ℝ)*e^2-c*(n:ℝ)*g)) *
        ∫⁻ A, crossoverBulkDamagedRadialPenalty n r c A*f A ∂ginibreScaledWishartLaw w (k+n) k := by
  classical
  intro Δ g
  let b := hermitianMatrixReadout Δ
  let F (A : M) := crossoverBulkDamagedRadialPenalty n r c A*f A
  let R := @hermitianMatrixOfCoordinates k
  let T := ENNReal.ofReal (Real.exp (w*(k:ℝ)*e^2-c*(n:ℝ)*g))
  let K (x : H) := ginibreScaledWishartWeight w n x*F (R x)
  have hF : Measurable F := (measurable_crossoverBulkDamagedRadialPenalty _ _ _).mul hf
  have hK : Measurable K := (measurable_ginibreScaledWishartWeight w k n).mul
    (hF.comp (continuous_hermitianMatrixOfCoordinates k).measurable)
  have hAdd : MeasurePreserving (fun x : H ↦ x+b) volume volume :=
    (measurePreserving_add_right (volume : Measure (Fin k→ℝ)) b.1).prod
      (measurePreserving_add_right (volume : Measure (FlagLowerEntry k→ℂ)) b.2)
  rw [lintegral_ginibreScaledWishartLaw_eq_density w hw k n hF,mul_left_comm]
  apply mul_le_mul' le_rfl
  change _ ≤ T*(∫⁻ x,K x)
  rw [← hAdd.lintegral_comp hK,← lintegral_const_mul' T _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' (measurableSet_ginibreRadialCone k 0) ?_).trans
    (setLIntegral_le_lintegral _ _)
  intro x hx
  have hPos : (R x).PosDef := by
    simpa only [ginibreRadialCone,Set.mem_ofPred_eq,zero_smul,sub_zero] using hx
  have hΔ : Δ.PosSemidef := Matrix.PosSemidef.one.smul
    (Complex.nonneg_iff.mpr ⟨sq_nonneg e,rfl⟩)
  have hSum : R (x+b)=R x+Δ := by
    rw [show R (x+b)=R x+R b from (hermitianMatrixOfCoordinatesLinear k).map_add x b,
      show R b=Δ from hermitianMatrixOfCoordinates_readout _ hΔ.isHermitian]
  have hPos' : (R (x+b)).PosDef := hSum ▸ hPos.add_posSemidef hΔ
  have hTrace : Δ.trace.re=(k:ℝ)*e^2 := by
    unfold Δ
    rw [Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin]
    change (Complex.ofReal (e^2)*Complex.ofReal (k:ℝ)).re=_
    rw [← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
  have hPow := norm_ginibreRingOrdinaryRedistributedFactor_pow_le hL n z (fun _ ↦ R x) Y i
    hPos.posSemidef he hz hr heq hc hc'
  let A := R x+Δ
  let a := Real.exp (c*(n:ℝ)*(8*(k:ℝ)^2))
  let P (v : M) := if r<‖v-1‖ then a else 1
  have ha : 1≤a := Real.one_le_exp (by positivity)
  have hA : A.PosDef := hPos.add_posSemidef hΔ
  have hDet : 0≤A.det.re^n := pow_nonneg (Complex.nonneg_iff.mp hA.posSemidef.det_nonneg).1 _
  have hCone : ‖A-1‖≤r → (R x-(r:ℂ) • (1:M)).PosSemidef := by
    intro h
    have h₁ := posSemidef_sub_scalar_of_norm_sub_one_le A hA.isHermitian h
      (show e^2+r≤1-r by linarith)
    have hEq : A-(e^2+r:ℝ) • (1:M)=R x-(r:ℂ) • (1:M) := by
      simp only [A, Δ, ← Complex.coe_smul,add_smul]
      abel
    exact hEq ▸ h₁
  have hPrice :
      (if (R x-(r:ℂ) • (1:M)).PosSemidef then 1 else a)≤P A := by
    by_cases h : r<‖A-1‖
    · simp only [P,ite_eq_left h]
      split_ifs <;> first | exact ha | exact le_rfl
    · simp only [P,ite_eq_right h,ite_eq_left (hCone (le_of_not_gt h))]; exact le_rfl
  have hPoint : ‖ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R x) Y i‖^n≤
      A.det.re^n*Real.exp (-c*(n:ℝ)*g)*P A :=
    hPow.trans (mul_le_mul_of_nonneg_left hPrice (by positivity))
  have hPen : crossoverBulkDamagedRadialPenalty n r c A=ENNReal.ofReal (P A) := by
    unfold crossoverBulkDamagedRadialPenalty P a
    split_ifs <;> simp
  change _ ≤ T*(ginibreScaledWishartWeight w n (x+b)*F (R (x+b)))
  unfold F
  rw [hSum,hPen]
  have hDensity : ginibreScaledWishartWeight w n (x+b) =
      ENNReal.ofReal (Real.exp (-w*(A.trace.re))*A.det.re^n) := by
    unfold ginibreScaledWishartWeight
    dsimp only
    rw [ite_eq_left hPos',show hermitianMatrixOfCoordinates (x+b)=A from hSum]
  rw [hDensity,← mul_assoc,← mul_assoc]
  apply mul_le_mul' _ le_rfl
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPoint (Real.exp_nonneg _))).trans_eq ?_
  unfold T
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul
    (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) hDet))]
  congr 1
  have hExp : Real.exp (w*(k:ℝ)*e^2-c*(n:ℝ)*g)*Real.exp (-w*A.trace.re) =
      Real.exp (-w*(R x).trace.re)*Real.exp (-c*(n:ℝ)*g) := by
    rw [← Real.exp_add,← Real.exp_add,show A.trace.re=(R x).trace.re+(k:ℝ)*e^2 by
      unfold A; rw [Matrix.trace_add,Complex.add_re,hTrace]]
    congr 1
    ring
  change Real.exp (-w*(R x).trace.re) * ((A.det.re^n*Real.exp (-c*(n:ℝ)*g))*P A) =
    Real.exp (w*(k:ℝ)*e^2-c*(n:ℝ)*g)*(Real.exp (-w*A.trace.re)*A.det.re^n)*P A
  rw [← mul_assoc (Real.exp (w*(k:ℝ)*e^2-c*(n:ℝ)*g)),hExp]
  ring

end NHBandPoisson
