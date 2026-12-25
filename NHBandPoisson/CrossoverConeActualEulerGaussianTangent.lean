module

public import NHBandPoisson.CrossoverConeActualEulerRescaling
public import NHBandPoisson.GaussianIsotropicProduct

/-! The time-zero law of the normalized actual Cholesky coordinates
is the standard Gaussian in the Euler coordinates. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "R[" k "]" => EuclideanSpace ℝ (Fin k × Fin 2)

private theorem map_gaussianReal_quarter_double :
    (gaussianReal 0 (1/4)).map (fun u : ℝ ↦ 2 * u) = gaussianReal 0 1 := by
  rw [gaussianReal_map_const_mul]
  norm_num
  congr 1
  apply NNReal.coe_injective
  norm_num

private theorem map_zeroMeanMultivariateGaussianLaw_half_shear (k : ℕ) :
    (zeroMeanMultivariateGaussianLaw ((1/2 : ℝ) • (1 : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ)) :
      Measure R[k]).map (fun z j ↦ Real.sqrt 2 * z j) =
      Measure.pi (fun _ : Fin k × Fin 2 ↦ gaussianReal 0 1) := by
  let I := Fin k × Fin 2
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  have hh : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
  change (multivariateGaussian (0 : R[k]) ((1/2 : ℝ) • (1 : Matrix I I ℝ))).map _ = _
  rw [← hh,multivariateGaussian_zero_isotropic_eq_pi]
  have hF : Measurable (fun z : R[k] ↦ fun j : I ↦ Real.sqrt 2 * z j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.mul (EuclideanSpace.proj j).continuous.measurable
  rw [Measure.map_map hF e.measurable]
  change (Measure.pi (fun _ : I ↦ gaussianReal 0 (1/2))).map
    (fun z j ↦ (fun s : ℝ ↦ Real.sqrt 2 * s) (z j)) = _
  have hs : (gaussianReal 0 (1/2)).map (fun s : ℝ ↦ Real.sqrt 2 * s) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul,NNReal.coe_mk]
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  let _ (j : I) : SigmaFinite ((gaussianReal 0 (1/2)).map (fun s : ℝ ↦ Real.sqrt 2 * s)) := by
    rw [hs]
    infer_instance
  rw [Measure.pi_map_pi (f := fun _ : I ↦ fun s : ℝ ↦ Real.sqrt 2 * s)
    (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
  simp only [hs]
  rfl

private theorem map_crossoverCholeskyDiagonalEndpointLaw_double :
    (crossoverCholeskyDiagonalEndpointLaw 1 0 : Measure ℝ).map (fun s ↦ 2*s) = gaussianReal 0 1 := by
  change (gaussianReal (1*0) (1/4 : ℝ).toNNReal).map _ = _
  rw [mul_zero]
  rw [show (1/4 : ℝ).toNNReal = (1/4:ℝ≥0) by
    apply NNReal.coe_injective
    simp]
  exact map_gaussianReal_quarter_double

private theorem map_constant_doubled_diagonal (J : Type*) [Unique J] :
    (crossoverCholeskyDiagonalEndpointLaw 1 0 : Measure ℝ).map (fun s (_ : J) ↦ 2*s) =
      Measure.pi (fun _ : J ↦ gaussianReal 0 1) := by
  let e := MeasurableEquiv.funUnique J ℝ
  let D (s : ℝ) := 2*s
  have hD : Measurable D := measurable_id.const_mul 2
  change (crossoverCholeskyDiagonalEndpointLaw 1 0 : Measure ℝ).map (e.symm ∘ D) = _
  rw [← Measure.map_map e.symm.measurable hD,
    map_crossoverCholeskyDiagonalEndpointLaw_double]
  exact ((measurePreserving_funUnique (gaussianReal 0 1) J).symm e).map_eq

set_option maxHeartbeats 1500000 in
theorem map_crossoverCholeskyFlatTerminalTangentLaw_components (k : ℕ) :
    (crossoverCholeskyFlatTerminalTangentLaw k : Measure Y[k]).map
      (fun p ↦ WithLp.ofLp (crossoverCholeskyEulerCoordinates k p)) =
      Measure.pi (fun _ : K[k+1] ↦ gaussianReal 0 1) := by
  induction k with
  | zero =>
    let _ : IsEmpty (FlagLowerEntry 1) := ⟨fun p ↦ by
      have hp := p.2.property
      rw [Subsingleton.elim p.2.val p.1] at hp
      exact lt_irrefl _ hp⟩
    let _ : Unique K[1] :=
      { default := Sum.inl 0
        uniq := by
          rintro (i | (p | p))
          · exact congrArg Sum.inl (Subsingleton.elim i 0)
          · exact (IsEmpty.false p).elim
          · exact (IsEmpty.false p).elim }
    have h : (fun p ↦ WithLp.ofLp (crossoverCholeskyEulerCoordinates 0 p)) =
        (fun s (_ : K[1]) ↦ 2*s) := funext fun p ↦ funext fun i ↦ crossoverCholeskyEulerCoordinates_rank_one p i
    rw [h]
    exact map_constant_doubled_diagonal _
  | succ k ih =>
    let A := K[k+1]
    let B := Fin 1
    let C := Fin (k+1) × Fin 2
    let X := (A → ℝ) × ((B → ℝ) × (C → ℝ))
    let e := crossoverFrameComponentSplit (k+1)
    let r := MeasurableEquiv.piCongrLeft (fun _ : A ⊕ (B ⊕ C) ↦ ℝ) e
    let s₁ := MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ (B ⊕ C) ↦ ℝ)
    let s₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : B ⊕ C ↦ ℝ)
    let S : (K[k+2] → ℝ) ≃ᵐ X :=
      (r.trans s₁).trans ((MeasurableEquiv.refl _).prodCongr s₂)
    let g := gaussianReal 0 1
    let V (p : Y[k+1]) := WithLp.ofLp (crossoverCholeskyEulerCoordinates (k+1) p)
    let F (p : Y[k]) := WithLp.ofLp (crossoverCholeskyEulerCoordinates k p)
    let G (t : ℝ) (_ : B) := 2 * t
    let H (z : R[k+1]) (i : C) := Real.sqrt 2 * z i
    have hF : Measurable F := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)).continuous.measurable.comp
      (measurable_crossoverCholeskyEulerCoordinates k)
    have hV : Measurable V := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+2] ↦ ℝ)).continuous.measurable.comp
      (measurable_crossoverCholeskyEulerCoordinates (k+1))
    have hG : Measurable G := measurable_pi_iff.mpr fun _ ↦ measurable_id.const_mul 2
    have hH : Measurable H := measurable_pi_iff.mpr fun i ↦
      measurable_const.mul (EuclideanSpace.proj i).continuous.measurable
    have hSV : S ∘ V = Prod.map F (Prod.map G H) := by
      funext p
      have hs (d : A ⊕ (B ⊕ C)) : r (V p) d = (crossoverCholeskyEulerCoordinates (k+1) p) (e.symm d) := by
        simpa only [e.apply_symm_apply] using
          (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : A ⊕ (B ⊕ C) ↦ ℝ) e (V p) (e.symm d))
      apply Prod.ext
      · funext d
        change r (V p) (.inl d) = _
        rw [hs]
        exact crossoverCholeskyEulerCoordinates_succ k p (.inl d)
      · apply Prod.ext
        · funext d
          change r (V p) (.inr (.inl d)) = _
          rw [hs]
          exact crossoverCholeskyEulerCoordinates_succ k p (.inr (.inl d))
        · funext d
          change r (V p) (.inr (.inr d)) = _
          rw [hs]
          exact crossoverCholeskyEulerCoordinates_succ k p (.inr (.inr d))
    have hS : (Measure.pi (fun _ : K[k+2] ↦ g)).map S =
        (Measure.pi (fun _ : A ↦ g)).prod
          ((Measure.pi (fun _ : B ↦ g)).prod (Measure.pi (fun _ : C ↦ g))) := by
      change Measure.map (((MeasurableEquiv.refl _).prodCongr s₂) ∘ s₁ ∘ r) _ = _
      rw [← Measure.map_map ((MeasurableEquiv.refl _).prodCongr s₂).measurable
        (s₁.measurable.comp r.measurable),← Measure.map_map s₁.measurable r.measurable]
      rw [(measurePreserving_piCongrLeft (fun _ : A ⊕ (B ⊕ C) ↦ g) e).map_eq,
        (measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ (B ⊕ C) ↦ g)).map_eq]
      change (((Measure.pi (fun _ : A ↦ g)).prod (Measure.pi (fun _ : B ⊕ C ↦ g))).map
        (Prod.map id s₂)) = _
      rw [← Measure.map_prod_map _ _ measurable_id s₂.measurable,Measure.map_id,
        (measurePreserving_sumPiEquivProdPi (fun _ : B ⊕ C ↦ g)).map_eq]
    apply S.measurableEmbedding.map_injective
    rw [hS,Measure.map_map S.measurable hV,hSV]
    simp only [crossoverCholeskyFlatTerminalTangentLaw,ProbabilityMeasure.toMeasure_prod]
    rw [← Measure.map_prod_map _ _ hF (hG.prodMap hH),← Measure.map_prod_map _ _ hG hH,ih,
      map_constant_doubled_diagonal B,map_zeroMeanMultivariateGaussianLaw_half_shear]
    rfl

theorem crossoverFreeWeylNormalizedEulerCoordinateLaw_zero (k : ℕ) :
    (crossoverFreeWeylNormalizedEulerCoordinateLaw 0 k : Measure E[k+1]) = stdGaussian E[k+1] := by
  let v (i : ℕ) := ((k : ℝ) - 2 * i) / 4
  let W (p : Y[k]) := WithLp.ofLp (crossoverCholeskyEulerCoordinates k p)
  let e := MeasurableEquiv.toLp 2 (K[k+1] → ℝ)
  have hW : Measurable W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).continuous.measurable.comp
      (measurable_crossoverCholeskyEulerCoordinates k)
  change (((crossoverFreeCholeskyTangentCoordinates v k 0).map Prod.snd).map
    (crossoverCholeskyEulerCoordinates k) : Measure E[k+1]) = _
  rw [crossoverFreeCholeskyTangentCoordinates_zero]
  simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.map_snd_prod,
    measure_univ,one_smul]
  change (crossoverCholeskyFlatTerminalTangentLaw k : Measure Y[k]).map (e ∘ W) = _
  rw [← Measure.map_map e.measurable hW,map_crossoverCholeskyFlatTerminalTangentLaw_components k]
  exact map_pi_eq_stdGaussian

theorem tendsto_crossoverFreeWeylNormalizedEulerCoordinateLaw_zero (k : ℕ) :
    Tendsto (fun T ↦ crossoverFreeWeylNormalizedEulerCoordinateLaw T k) (𝓝[>] (0 : ℝ))
      (𝓝 (⟨stdGaussian E[k+1], inferInstance⟩ : ProbabilityMeasure E[k+1])) := by
  have h := (continuous_crossoverFreeWeylNormalizedEulerCoordinateLaw k).continuousAt.tendsto
    (x := (0 : ℝ))
  have h₀ : crossoverFreeWeylNormalizedEulerCoordinateLaw 0 k =
      (⟨stdGaussian E[k+1], inferInstance⟩ : ProbabilityMeasure E[k+1]) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact crossoverFreeWeylNormalizedEulerCoordinateLaw_zero k
  rw [h₀] at h
  exact h.mono_left nhdsWithin_le_nhds

end NHBandPoisson
