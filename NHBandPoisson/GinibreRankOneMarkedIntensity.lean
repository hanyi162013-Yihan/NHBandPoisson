module

public import NHBandPoisson.GinibreMarkedHaarComparison
public import NHBandPoisson.CrossoverRankOneMarkedPalm
public import NHBandPoisson.GinibreRankOneRetainedMassMark

/-! At rank one the marked Schur integral is exactly the original
nonnegative one-point coarea measure tested by a block-mass observable. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l n s : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1⊕Fin s
local notation "T" => FlagLowerEntry 1→ℂ

set_option maxHeartbeats 7200000 in
theorem ginibreRankOneHaarMarkedValue_eq_lintegral
    (d : R≃Site (1+n) (l+1))
    (pv : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (f : (J→Matrix (Fin 1) (Fin 1) ℂ)→ℝ) (hf : Measurable f) (hf₀ : ∀ A,0≤f A) :
    let N := (1+n)*(l+1)
    let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    let ρ := crossoverRankOneHaarProfileWeight d pv a
    ginibreSchurHaarMarkedValue d pv (fun _ ↦ a) (fun A ↦ (f A:ℂ))=
      (((ENNReal.ofReal (schurFlagReferenceVolumeFactor N 1))*
        (∫⁻ u,ρ u*ENNReal.ofReal (f (B u)) ∂complexUnitaryHaar R)).toReal:ℂ) := by
  intro N B ρ
  let _ := isEmpty_flagLowerEntry_one
  have hVol : (volume : Measure T)=Measure.dirac 0 := Measure.volume_pi_eq_dirac 0
  let μ := complexUnitaryHaar R
  let c := schurFlagReferenceVolumeFactor N 1
  let S := schurFlagReindexedRingSupport d
  let w := (6*((1+n:ℕ):ℝ≥0))⁻¹
  let z : Fin 1→ℂ := fun _ ↦ a
  let K (u : ComplexUnitary R) (v : T) := schurFlagRowConstraintDensity S pv w
    (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)
  let D (u : ComplexUnitary R) (v : T) := schurFlagHaarDetMoment S pv w u z v
  let Z (u : ComplexUnitary R) := ρ u*ENNReal.ofReal (f (B u))
  have hB : Measurable B := (measurable_schurFlagRingBlockMass_field d).comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hZ : Measurable Z := (measurable_crossoverRankOneHaarProfileWeight d pv a).mul (hf.comp hB).ennreal_ofReal
  have hFin : ∀ᵐ u ∂μ,Z u<⊤ :=
    (ae_crossoverRankOneHaarProfileWeight_lt_top d pv a).mono fun u hu ↦
      ENNReal.mul_lt_top hu ENNReal.ofReal_lt_top
  have hc : 0≤c := by unfold c schurFlagReferenceVolumeFactor; positivity
  change (c:ℂ)*(∫ u,(f (B u):ℂ)*(∫ v : T,((K u v).toReal:ℂ)*((D u v).toReal:ℂ)) ∂μ)=
    (((ENNReal.ofReal c)*(∫⁻ u,Z u ∂μ)).toReal:ℂ)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,Complex.ofReal_mul]
  apply congrArg ((c:ℂ)*·)
  have hInt : ((∫⁻ u,Z u ∂μ).toReal:ℂ) = ∫ u,((Z u).toReal:ℂ) ∂μ := by
    rw [← integral_toReal hZ.aemeasurable hFin,integral_complex_ofReal]
  rw [hInt]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  let F (v : T) := ((K u v).toReal:ℂ)*((D u v).toReal:ℂ)
  have hT : (∫ v,F v ∂(volume:Measure T))=F 0 := by
    rw [hVol]
    exact integral_dirac F 0
  change (f (B u):ℂ)*(∫ v,F v ∂(volume:Measure T))=(Z u).toReal
  rw [hT]
  change (f (B u):ℂ)*(((K u 0).toReal:ℂ)*((D u 0).toReal:ℂ))=
    ((((K u 0)*(D u 0))*ENNReal.ofReal (f (B u))).toReal:ℂ)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hf₀ _),Complex.ofReal_mul]
  ring

end NHBandPoisson
