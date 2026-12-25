module

public import NHBandPoisson.GinibreFrameClippingGramChart
public import NHBandPoisson.GinibreFrameClosedLikelihood

/-! The true closed likelihood outside the clipping box is bounded by
the integrated Gram-chart tail of the anchored cone measure. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n k : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

theorem lintegral_ginibrePositiveFrameCone_on_eq_tangent (W : ℕ) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    {A : Set X} (hA : MeasurableSet A) :
    let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
    let Z := ginibreFrameTangentFreePartition (k+1) n q W
    (∫⁻ y in A, ginibrePositiveFrameConeWeight W q (anchoredConeField y)
        ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure (k+1))) =
      Z*∫⁻ u in ginibreFrameClosedAnchoredReadout ⁻¹' A,
        ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates u) ∂μ := by
  intro μ Z
  let F (y : X) := ginibrePositiveFrameConeWeight W q (anchoredConeField y)
  let Y (u : U) := ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates u)
  let T := ginibreFrameClosedAnchoredReadout (n:=n) (k:=k)
  let f := A.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hTA : MeasurableSet (T ⁻¹' A) := measurable_ginibreFrameClosedAnchoredReadout hA
  have hF (y : X) : F y*f y=A.indicator F y := by
    by_cases hy : y∈A <;> simp [f,hy]
  have hY (u : U) : Y u*f (T u)=(T ⁻¹' A).indicator Y u := by
    by_cases hu : T u∈A <;> simp [f,hu]
  have h := lintegral_ginibrePositiveFrameCone_insert_eq_tangent W hq hδ hδ' hBulk hW
    (f:=f) (measurable_const.indicator hA)
  change (∫⁻ y, F y*f y ∂_) = Z*∫⁻ u, Y u*f (T u) ∂μ at h
  simpa only [hF,hY,lintegral_indicator hA,lintegral_indicator hTA] using h

theorem exists_lintegral_ginibreFrameTrueLikelihood_offBox_le
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ t > (0:ℝ), ∀ (n W w : ℕ), 0<W → k+1<w → 2*(k+1)≤w →
      ∀ {a q c : ℝ}, 0<a → a*(W:ℝ)≤w → 0≤q → q≤1-δ →
      0≤c → ((6*w:ℕ):ℝ)+c≤(1-q)*W →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let Z := ginibreFrameTangentFreePartition (k+1) n q W
      Z*(∫⁻ u in (ginibreFrameClippingBox (k:=k) (n:=n) ε)ᶜ,
        ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates u) ∂μ) ≤
          ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume (k+1) (n+1) W*
            Real.exp (-c*t+(n:ℝ)*ginibreFrameTailRate (k+1) a)) := by
  obtain ⟨r,hr,hR⟩ := exists_ginibreFrameClippingBox_compl_subset_outsideGramChart hε k
  let t := (schurScalarCoercivityConstant/2)*min (r^2) r
  have ht : 0<t := mul_pos (half_pos schurScalarCoercivityConstant_pos)
    (lt_min (pow_pos hr 2) hr)
  refine ⟨t,ht,?_⟩
  intro n W w hW hw hkw a q c ha haW hq hBulk hc hWidth μ Z
  let A := ginibreAnchoredFrameOutsideGramChart (k:=k) (n:=n) r
  let T := ginibreFrameClosedAnchoredReadout (k:=k) (n:=n)
  let B := (ginibreFrameClippingBox (k:=k) (n:=n) ε)ᶜ
  let Y (u : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates u)
  have hA : MeasurableSet A := measurableSet_ginibreAnchoredFrameOutsideGramChart r
  have hSub : B ⊆ T ⁻¹' A := fun u hu ↦ hR n u hu
  have hCmp : (∫⁻ u in B, Y u ∂μ) ≤ ∫⁻ u in T ⁻¹' A, Y u ∂μ :=
    lintegral_mono_set hSub
  have hMul : Z*(∫⁻ u in B, Y u ∂μ) ≤ Z*(∫⁻ u in T ⁻¹' A, Y u ∂μ) := by
    gcongr
  refine hMul.trans ?_
  rw [← lintegral_ginibrePositiveFrameCone_on_eq_tangent W hq hδ hδ' hBulk hW hA]
  exact lintegral_ginibrePositiveFrameConeWeight_outsideGramChart W w hW hw hkw
    ha haW hq hc hr.le hWidth

end NHBandPoisson
