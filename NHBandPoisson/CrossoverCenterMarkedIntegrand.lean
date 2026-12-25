module

public import NHBandPoisson.CrossoverCenterExactAngularAction
public import NHBandPoisson.CrossoverCenterPhysicalBorderMeasurable
public import NHBandPoisson.CrossoverCenterPhysicalDeterminantMeasurable
public import NHBandPoisson.CrossoverCenterSourceWeight

/-! The bounded centered integrand is jointly measurable in the
independent Haar anchor, strict entries, and finite chart variables. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => J×(F×F)→ℝ
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

def crossoverCenterBoundedMarkedIntegrand {Ω : Type*}
    (W : ℕ) (d : F→ℂ) (Z : Ω→V) (p : Ω→ℂ)
    (clip f fEdge : ℂ→ᵇℂ) (a : U) (A : M) (z : (Ω × (J→M)) × X) : ℂ :=
  let y := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements (Z z.1.1))
  let E := crossoverCenterPhysicalEdgeRatioPhaseRemoved
    (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout z.2))
    (crossoverCenterPhysicalAngularLog a (Z z.1.1))
  let S := crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) z.1.2 y *
    (Real.exp (-crossoverSourcePositiveFiniteCost W A z.2):ℂ)
  p z.1.1 * (clip S * f (crossoverCenterPhysicalBorderDeterminant z.2 y z.1.2 W (Matrix.diagonal d) A)) * fEdge E

set_option maxHeartbeats 4500000 in
theorem measurable_crossoverCenterBoundedMarkedIntegrand {Ω P₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace P₀]
    (W : ℕ) (d : F→ℂ) (Z : Ω→V) (p : Ω→ℂ) (hZ : Measurable Z) (hp : Measurable p)
    (clip f fEdge : ℂ→ᵇℂ) (a : P₀→U) (A : P₀→M) (ha : Measurable a) (hA : Measurable A) :
    Measurable (fun z : P₀ × ((Ω × (J→M)) × X) ↦
      crossoverCenterBoundedMarkedIntegrand W d Z p clip f fEdge (a z.1) (A z.1) z.2) := by
  let E := P₀ × ((Ω × (J→M)) × X)
  let u (z : E) : Ω := z.2.1.1
  let r (z : E) : J→M := z.2.1.2
  let x (z : E) : X := z.2.2
  let a₀ (z : E) := a z.1
  let A₀ (z : E) := A z.1
  have hu : Measurable u := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hr : Measurable r := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hx : Measurable x := measurable_snd.comp measurable_snd
  have ha₀ : Measurable a₀ := ha.comp measurable_fst
  have hA₀ : Measurable A₀ := hA.comp measurable_fst
  let q (z : E) : U×(J→U) := (a₀ z,crossoverCompactDecodedChartIncrements (Z (u z)))
  have hq : Measurable q := ha₀.prodMk (measurable_crossoverCompactDecodedChartIncrements.comp (hZ.comp hu))
  let y (z : E) := ginibreClosedHeightReadout (q z).1 (q z).2
  let height : U×(J→U) → J→U := fun z ↦ ginibreClosedHeightReadout z.1 z.2
  have hHeight : Measurable height := measurable_ginibreClosedHeightReadout l
  have hy : Measurable y := by
    change Measurable (height ∘ q)
    exact hHeight.comp hq
  let S₀ (z : E) := crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) (r z) (y z)
  let args (z : E) : (J→M) × (J→U) := (r z,y z)
  let AOrd : (J→M) × (J→U) → ℂ := fun z ↦ crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) z.1 z.2
  have hOrd : Measurable AOrd :=
    measurable_crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1))
  have hArgs : Measurable args := hr.prodMk hy
  have hS₀ : Measurable S₀ := by
    change Measurable (AOrd ∘ args)
    exact hOrd.comp hArgs
  let b (z : E) : X×M := (x z,(((Real.sqrt (W*(l+1:ℝ)))⁻¹:ℝ):ℂ) • A₀ z)
  let c : ℂ := ((Real.sqrt (W*(l+1:ℝ)))⁻¹:ℝ)
  have hScaled : Measurable (c • A₀) := hA₀.const_smul c
  have hb : Measurable b := by
    change Measurable (fun z ↦ (x z,(c • A₀) z))
    exact hx.prodMk hScaled
  let e (z : E) := crossoverSourcePositiveFiniteCost (W:ℝ) (A₀ z) (x z)
  have he : Measurable e := by
    change Measurable (fun z ↦ (W:ℝ) * ginibreRingPhysicalSchurCost (b z).1 (b z).2)
    exact (measurable_ginibreRingPhysicalSchurCost.comp hb).const_mul _
  let S (z : E) : ℂ := S₀ z*(Real.exp (-(e z)):ℂ)
  have hS : Measurable S := hS₀.mul (Complex.continuous_ofReal.measurable.comp he.neg.exp)
  let logArg (z : E) : U × V := (a₀ z,Z (u z))
  let log : U × V → J → M := fun z ↦ crossoverCenterPhysicalAngularLog z.1 z.2
  have hLogArg : Measurable logArg := ha₀.prodMk (hZ.comp hu)
  have hLog : Measurable log := @measurable_crossoverCenterPhysicalAngularLog k l
  have hLog' : Measurable (log ∘ logArg) := hLog.comp hLogArg
  let t (z : E) : (J→HermitianMatrixCoordinates (k+1)) × (J→M) :=
    (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout (x z)),(log ∘ logArg) z)
  have ht₁ : Measurable (fun z : E ↦ ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout (x z))) :=
    (measurable_ginibreFrameCloseCoordinates.comp measurable_ginibreFrameQuadraticReadout).comp hx
  have ht : Measurable t := ht₁.prodMk hLog'
  let g : (J→HermitianMatrixCoordinates (k+1)) × (J→M) → ℂ :=
    fun z ↦ crossoverCenterPhysicalEdgeRatioPhaseRemoved z.1 z.2
  have hg : Measurable g := @measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k l
  have hE : Measurable (g ∘ t) := hg.comp ht
  have hB : Measurable (fun z : E ↦ crossoverCenterPhysicalBorderDeterminant (x z) (y z) (r z)
      W (Matrix.diagonal d) (A₀ z)) :=
    measurable_crossoverCenterPhysicalBorderDeterminant_joint hx hy hr (W:ℝ)
      (D:=fun _ : E ↦ Matrix.diagonal d) measurable_const hA₀
  change Measurable (fun z : E ↦ p (u z) *
    (clip (S z) * f (crossoverCenterPhysicalBorderDeterminant (x z) (y z) (r z)
      W (Matrix.diagonal d) (A₀ z))) * fEdge ((g ∘ t) z))
  exact (((hp.comp hu).mul ((clip.continuous.measurable.comp hS).mul
    (f.continuous.measurable.comp hB))).mul (fEdge.continuous.measurable.comp hE))

theorem norm_crossoverCenterBoundedMarkedIntegrand_le {Ω : Type*}
    (W : ℕ) (d : F→ℂ) (Z : Ω→V) (p : Ω→ℂ)
    (clip f fEdge : ℂ→ᵇℂ) (a : U) (A : M) (z : (Ω × (J→M)) × X)
    (hp : ‖p z.1.1‖ ≤ 1) :
    ‖crossoverCenterBoundedMarkedIntegrand W d Z p clip f fEdge a A z‖≤‖clip‖*‖f‖*‖fEdge‖ := by
  unfold crossoverCenterBoundedMarkedIntegrand
  simp only [norm_mul]
  simpa only [one_mul] using mul_le_mul (mul_le_mul hp
    (mul_le_mul (clip.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    (by positivity) zero_le_one) (fEdge.norm_coe_le_norm _) (norm_nonneg _) (by positivity)

end NHBandPoisson
