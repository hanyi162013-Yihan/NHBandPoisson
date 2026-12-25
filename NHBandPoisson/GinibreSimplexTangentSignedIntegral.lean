module

public import NHBandPoisson.GinibreSimplexAnchoredField
public import NHBandPoisson.GinibreSimplexSchurRecentering
public import NHBandPoisson.GinibreFrameConeTransport

/-! The marked simplex law is the image of the exact positive tangent
measure under the anchored readout and Gram normalization. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "V" => (Fin l→X)

theorem measurable_ginibreSchurSimplexMarkedDensity (W : ℕ) (q : ℝ) :
    Measurable (ginibreSchurSimplexMarkedDensity (k:=k) (l:=l) W q) :=
  (measurable_ginibreConeTupleDensity (measurable_ginibrePositiveFrameConeWeight W q)).comp
    (measurable_ginibreConeSumSlice.comp (measurable_const.prodMk measurable_id))

theorem ginibreSchurSimplexMarkedDensity_ne_top (W : ℕ) (q : ℝ) (y : V) :
    ginibreSchurSimplexMarkedDensity W q y≠⊤ := by
  unfold ginibreSchurSimplexMarkedDensity ginibreConeTupleDensity ginibrePositiveFrameConeWeight
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  apply ENNReal.prod_ne_top
  intro i _
  unfold hermitianConeWeight
  dsimp only
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

private theorem ginibreSchurFrameWeights_normalized (W : ℕ) (q : ℝ) (B : J→M)
    (hB : ∀ i,(B i).PosDef) :
    schurFlagConeActionWeight W (ginibreNormalizeSchurMassField B)=schurFlagConeActionWeight W B ∧
      ginibrePositiveFrameConeWeight W q (ginibreNormalizeSchurMassField B)=ginibrePositiveFrameConeWeight W q B := by
  have hTotal : (∑ i,B i).PosDef := Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hB i)
  obtain ⟨S,hS,hSS⟩ := exists_posDef_squareRoot hTotal
  have hEq : ginibreNormalizeSchurMassField B=fun i ↦ S⁻¹*B i*(S⁻¹)ᴴ := by
    funext i
    unfold ginibreNormalizeSchurMassField
    rw [← hSS,CFC.sqrt_mul_self S hS.posSemidef.nonneg,hS.inv.isHermitian.eq]
  rw [hEq]
  exact ⟨schurFlagConeActionWeight_congruence hS.inv W B hB,
    ginibrePositiveFrameConeWeight_congruence W q hS.inv B hB⟩

set_option maxHeartbeats 3700000 in
theorem lintegral_ginibreSchurSimplexMarked_eq_anchored_normalized
    (W : ℕ) (q : ℝ) (g : (J→M)→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y : V,ginibreSchurSimplexMarkedDensity W q y*g (ginibreSchurSimplexField y)) =
      ∫⁻ y : V,ginibrePositiveFrameConeWeight W q (anchoredConeField y)*
        g (ginibreNormalizeSchurMassField (anchoredConeField y))
          ∂Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure k) := by
  let C := schurFlagConeActionWeight (k:=k) (L:=l+1) W
  let B₁ := ginibrePositiveFrameConeWeight (k:=k) (n:=l) W q
  let h (B : J→M) := (B₁ B/C B)*g B
  have hh : Measurable h := ((measurable_ginibrePositiveFrameConeWeight W q).div
    (measurable_schurFlagConeActionWeight W)).mul hg
  have hCancel (B : J→M) : C B*((B₁ B/C B)*g B)=B₁ B*g B := by
    have hC₀ : C B≠0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hCfin : C B≠⊤ := ENNReal.ofReal_ne_top
    calc
      _ = (C B*(C B)⁻¹)*(B₁ B*g B) := by rw [div_eq_mul_inv]; ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hC₀ hCfin,one_mul]
  calc
    _ = ∫⁻ y : V,ginibreSchurSimplexDensity W y*h (ginibreSchurSimplexField y) := by
      apply lintegral_congr
      intro y
      unfold ginibreSchurSimplexMarkedDensity ginibreSchurSimplexDensity ginibreConeTupleDensity
      let B := ginibreSchurSimplexField y
      change (_*B₁ B)*g B=(_*C B)*((B₁ B/C B)*g B)
      rw [mul_assoc,mul_assoc,hCancel]
    _ = ∫⁻ y : V,C (anchoredConeField y)*h (ginibreNormalizeSchurMassField (anchoredConeField y))
          ∂Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure k) :=
      lintegral_ginibreSchurSimplex_eq_anchored_normalized W h hh
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_hermitianConeMeasure_pi_posDef l k] with y hy
      let B := anchoredConeField y
      have hB (i : J) : (B i).PosDef := by
        refine Fin.cases ?_ (fun j ↦ hy j) i
        exact Matrix.PosDef.one
      obtain ⟨hC,hB₁⟩ := ginibreSchurFrameWeights_normalized W q B hB
      have hC' : C (ginibreNormalizeSchurMassField B)=C B := hC
      have hB₁' : B₁ (ginibreNormalizeSchurMassField B)=B₁ B := hB₁
      change C B*((B₁ (ginibreNormalizeSchurMassField B)/C (ginibreNormalizeSchurMassField B))*
        g (ginibreNormalizeSchurMassField B))=B₁ B*g (ginibreNormalizeSchurMassField B)
      rw [← hC',← hB₁']
      exact hCancel (ginibreNormalizeSchurMassField B)

theorem map_ginibreSchurSimplexMarked_eq_anchored_normalized (W : ℕ) (q : ℝ) :
    ((volume : Measure V).withDensity (ginibreSchurSimplexMarkedDensity W q)).map ginibreSchurSimplexField =
      ((Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure k)).withDensity
        (ginibrePositiveFrameConeWeight W q ∘ anchoredConeField)).map
        (ginibreNormalizeSchurMassField ∘ anchoredConeField) := by
  let D := ginibreSchurSimplexMarkedDensity (k:=k) (l:=l) W q
  let c := ginibrePositiveFrameConeWeight (k:=k) (n:=l) W q ∘ anchoredConeField
  let S := ginibreSchurSimplexField (k:=k) (l:=l)
  let A := ginibreNormalizeSchurMassField (k:=k) (l:=l) ∘ anchoredConeField
  have hS : Measurable S := measurable_ginibreSchurSimplexField
  have hA : Measurable A := measurable_ginibreNormalizeSchurMassField.comp measurable_anchoredSchurConeField
  have hD : Measurable D := measurable_ginibreSchurSimplexMarkedDensity W q
  have hc : Measurable c := (measurable_ginibrePositiveFrameConeWeight W q).comp measurable_anchoredSchurConeField
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hS,lintegral_map hg hA]
  calc
    _ = ∫⁻ y : V,D y*g (S y) :=
      lintegral_withDensity_eq_lintegral_mul _ hD (hg.comp hS)
    _ = ∫⁻ y : V,c y*g (A y) ∂Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure k) :=
      lintegral_ginibreSchurSimplexMarked_eq_anchored_normalized W q g hg
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hc (hg.comp hA)).symm

theorem integral_ginibreSchurSimplexMarked_eq_tangent
    (k l W : ℕ) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : q≤1-δ) (hW : 0<W)
    (g : (Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)→ℂ) (hg : Measurable g) :
    (∫ y : Fin l→HermitianMatrixCoordinates (k+1),(ginibreSchurSimplexMarkedDensity W q y).toReal •
      g (ginibreSchurSimplexField y)) =
      (ginibreFrameTangentFreePartition (k+1) l q W).toReal •
        ∫ x,g (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x)))
          ∂ginibreFrameTrueTangentMeasure k l W q := by
  let D := ginibreSchurSimplexMarkedDensity (k:=k+1) (l:=l) W q
  let ν := (volume : Measure (Fin l→HermitianMatrixCoordinates (k+1))).withDensity D
  let S := ginibreSchurSimplexField (k:=k+1) (l:=l)
  let A := ginibreNormalizeSchurMassField (k:=k+1) (l:=l) ∘ anchoredConeField
  let μ := ginibrePositiveFrameConeLaw k l W q
  let T := ginibreFrameClosedAnchoredReadout (k:=k) (n:=l)
  let η := ginibreFrameTrueTangentMeasure k l W q
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  have hD : Measurable D := measurable_ginibreSchurSimplexMarkedDensity W q
  have hS : Measurable S := measurable_ginibreSchurSimplexField
  have hA : Measurable A := measurable_ginibreNormalizeSchurMassField.comp measurable_anchoredSchurConeField
  have hT : Measurable T := measurable_ginibreFrameClosedAnchoredReadout
  have hν : ν.map S=μ.map A := map_ginibreSchurSimplexMarked_eq_anchored_normalized W q
  have hμ : μ=Z • η.map T := ginibrePositiveFrameConeLaw_eq_tangent_map W hq hδ hδ' hBulk hW
  have hFin : ∀ᵐ y ∂volume,D y<⊤ :=
    ae_of_all _ fun y ↦ (ginibreSchurSimplexMarkedDensity_ne_top W q y).lt_top
  calc
    _ = ∫ y,g (S y) ∂ν := (integral_withDensity_eq_integral_toReal_smul hD hFin _).symm
    _ = ∫ x,g x ∂ν.map S := (integral_map hS.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y,g (A y) ∂μ := by rw [hν,integral_map hA.aemeasurable hg.aestronglyMeasurable]
    _ = _ := by
      rw [hμ,integral_smul_measure]
      exact congrArg (Z.toReal • ·) (integral_map (μ:=η)
        hT.aemeasurable (hg.comp hA).aestronglyMeasurable)

theorem integral_ginibreSchurSimplex_recenter_eq_tangent
    (k l W : ℕ) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : q≤1-δ) (hW : 0<W) (z : Fin (k+1)→ℂ)
    (w : (Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)×(FlagLowerEntry (k+1)→ℂ)→ℂ)
    (hw : Measurable w) :
    (∫ y : Fin l→HermitianMatrixCoordinates (k+1),(ginibreSchurSimplexDensity W y).toReal •
      ginibreSchurMassTriangularIntegral W z w (ginibreSchurSimplexField y)) =
      (Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*
        (ginibreFrameTangentFreePartition (k+1) l q W).toReal) •
        ∫ x,ginibreSchurMassShiftedTriangularIntegral W q z w
          (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x)))
          ∂ginibreFrameTrueTangentMeasure k l W q := by
  rw [integral_ginibreSchurSimplex_recenter W q z w,
    integral_ginibreSchurSimplexMarked_eq_tangent k l W hq hδ hδ' hBulk hW _
      (measurable_ginibreSchurMassShiftedTriangularIntegral W q z w hw)]
  simp only [smul_smul,Nat.cast_add,Nat.cast_one]


set_option maxHeartbeats 4500000 in
theorem integral_schurFlagHaarRowDensity_eq_tangent_for_complex_gram_test
    {k l n m : ℕ} (d : (Fin (k+1)⊕Fin m)≃Site (k+1+n) (l+1))
    (pv : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (z : Fin (k+1)→ℂ)
    (w : (Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)×(FlagLowerEntry (k+1)→ℂ)→ℂ)
    (hw : Measurable w) :
    let W := k+1+n
    let N := W*(l+1)
    let C := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let B (u : ComplexUnitary (Fin (k+1)⊕Fin m)) :=
      schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    (∫ u,(∫ v : FlagLowerEntry (k+1)→ℂ,
        (schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) pv
          ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal •
          w (B u,v)) ∂complexUnitaryHaar (Fin (k+1)⊕Fin m)) =
      ((((W:ℝ)/Real.pi)^((k+1)*N)*C.toReal)*
        (Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*
          (ginibreFrameTangentFreePartition (k+1) l q W).toReal)) •
        ∫ x,ginibreSchurMassShiftedTriangularIntegral W q z w
          (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x)))
          ∂ginibreFrameTrueTangentMeasure k l W q := by
  intro W N C B
  have hW : 0<W := by unfold W; omega
  have hHaar := integral_schurFlagHaarRowDensity_eq_simplex_for_complex_gram_test d pv hW hL z w hw
  have hTangent := integral_ginibreSchurSimplex_recenter_eq_tangent k l W hq hδ hδ' hBulk hW z w hw
  dsimp only at hHaar
  rw [hHaar,hTangent,smul_smul]

end NHBandPoisson
