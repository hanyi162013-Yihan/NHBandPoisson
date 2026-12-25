module

public import NHBandPoisson.GinibreFrameTrueTangentMeasure

/-! The closed positive chart transports the entire normalized cone law,
so complex Schur and angular observables can be inserted after transport. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibrePositiveFrameConeLaw (k n W : ℕ) (q : ℝ) :
    Measure (Fin n → HermitianMatrixCoordinates (k+1)) :=
  (Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure (k+1))).withDensity
    (ginibrePositiveFrameConeWeight W q ∘ anchoredConeField)

theorem ginibrePositiveFrameConeLaw_eq_tangent_map (W : ℕ) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    ginibrePositiveFrameConeLaw k n W q =
      ginibreFrameTangentFreePartition (k+1) n q W •
      (ginibreFrameTrueTangentMeasure k n W q).map ginibreFrameClosedAnchoredReadout := by
  let T : U → X := ginibreFrameClosedAnchoredReadout
  let G : X → ℝ≥0∞ := ginibrePositiveFrameConeWeight W q ∘ anchoredConeField
  let L : U → ℝ≥0∞ := ginibreFrameClosedLikelihood W q ∘ ginibreFrameTangentFreeCoordinates
  let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
  let ν := Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure (k+1))
  let Z := ginibreFrameTangentFreePartition (k+1) n q W
  have hL : Measurable L := (measurable_ginibreFrameClosedLikelihood _ _).comp
    measurable_ginibreFrameTangentFreeCoordinates
  have hT : Measurable T := measurable_ginibreFrameClosedAnchoredReadout
  ext s hs
  let f : X → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hInv := lintegral_ginibrePositiveFrameCone_insert_eq_tangent W hq hδ hδ' hBulk hW hf
  change (∫⁻ y, G y*f y ∂ν)=Z*∫⁻ u, L u*f (T u) ∂μ at hInv
  change (ν.withDensity G) s=(Z • (μ.withDensity L).map T) s
  rw [withDensity_apply _ hs,Measure.smul_apply,smul_eq_mul,Measure.map_apply hT hs,
    withDensity_apply _ (hT hs),← lintegral_indicator hs,← lintegral_indicator (hT hs)]
  calc
    _ = (∫⁻ y, G y*f y ∂ν) := by
      apply lintegral_congr
      intro y
      by_cases h : y∈s <;> simp [f,h]
    _ = Z*∫⁻ u, L u*f (T u) ∂μ := hInv
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro u
      by_cases hu : T u∈s <;> simp [f,hu]

theorem ginibrePositiveFrameConeLaw_normalized_eq_tangent_map (W : ℕ) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    let ρ := ginibrePositiveFrameConeLaw k n W q
    (ρ Set.univ)⁻¹ • ρ =
      (ginibreFrameNormalizedTrueTangentMeasure k n W q).map ginibreFrameClosedAnchoredReadout := by
  intro ρ
  let T : U → X := ginibreFrameClosedAnchoredReadout
  let μ := ginibreFrameTrueTangentMeasure k n W q
  let Z := ginibreFrameTangentFreePartition (k+1) n q W
  obtain ⟨hZ₀,hZ₁,_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=n) (W:=(W:ℝ))
    hq hδ hδ' hBulk (by exact_mod_cast hW)
  have hρ : ρ=Z • μ.map T := ginibrePositiveFrameConeLaw_eq_tangent_map W hq hδ hδ' hBulk hW
  have hT : Measurable T := measurable_ginibreFrameClosedAnchoredReadout
  have hMass : ρ Set.univ=Z*μ Set.univ := by rw [hρ,Measure.smul_apply,smul_eq_mul,Measure.map_apply hT MeasurableSet.univ,Set.preimage_univ]
  change (ρ Set.univ)⁻¹ • ρ=((μ Set.univ)⁻¹ • μ).map T
  have hInv : (Z*μ Set.univ)⁻¹=Z⁻¹*(μ Set.univ)⁻¹ := by
    apply ENNReal.mul_inv <;> first | exact Or.inl hZ₀ | exact Or.inl hZ₁ | exact Or.inr hZ₀ | exact Or.inr hZ₁
  rw [hMass,hρ,Measure.map_smul,smul_smul,hInv,mul_right_comm,
    ENNReal.inv_mul_cancel hZ₀ hZ₁,one_mul]
  exact hT.aemeasurable

end NHBandPoisson
