module

public import NHBandPoisson.GinibreSimplexAnchoredField
public import NHBandPoisson.GinibreFrameConeTransport
public import NHBandPoisson.GinibreTangentPhysicalSchurWeight
public import NHBandPoisson.CrossoverSourcePositiveFiniteCost

/-! Simultaneous unitary conjugation preserves the finite normalized Gram
law under the actual marked positive frame measure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => (J → M)
local notation "V" => (Fin l → HermitianMatrixCoordinates (k+1))
local notation "U" => ComplexUnitary F
local notation "H" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

private def rotateGram (u : U) (B : G) : G := fun i ↦ u.val*B i*u.valᴴ

private theorem measurable_rotateGram (u : U) : Measurable (rotateGram (l:=l) u) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ginibreMeasurable_matrix_mul (ginibreMeasurable_matrix_mul measurable_const (measurable_pi_apply i))
    measurable_const

private theorem average_rotateGram (u : U) (B : G) (i : J) :
    frameMassThreePointAverage (finRotate (l+1)) (rotateGram u B) i =
      u.val*frameMassThreePointAverage (finRotate (l+1)) B i*u.valᴴ := by
  simp only [rotateGram,frameMassThreePointAverage,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]

theorem ginibrePositiveFrameConeWeight_unitary (W : ℕ) (q : ℝ) (u : U) (A : G) :
    ginibrePositiveFrameConeWeight W q (fun i ↦ u.val*A i*u.valᴴ) = ginibrePositiveFrameConeWeight W q A := by
  have hU := complexUnitary_mul_conjTranspose u
  have hU' := complexUnitary_conjTranspose_mul u
  have hTrace (B D : M) :
      ((u.val*B*u.valᴴ)*(u.val*D*u.valᴴ)⁻¹).trace = (B*D⁻¹).trace := by
    simp only [Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hU,Matrix.inv_eq_left_inv hU']
    rw [show u.val*B*u.valᴴ*(u.val*(D⁻¹*u.valᴴ)) =
      u.val*(B*(u.valᴴ*u.val)*D⁻¹)*u.valᴴ by simp only [Matrix.mul_assoc]]
    rw [hU',Matrix.mul_one,Matrix.trace_mul_cycle, hU',Matrix.one_mul]
  change ginibrePositiveFrameConeWeight W q (rotateGram u A) = _
  simp only [ginibrePositiveFrameConeWeight,frameMassMarkedAction,frameMassAction,average_rotateGram,
    rotateGram,det_unitary_congruence,hTrace]

theorem lintegral_ginibrePositiveFrameConeLaw_unitary (W : ℕ) (q : ℝ) (u : U)
    (g : G → ℝ≥0∞) (hg : Measurable g) :
    let B (y : V) := ginibreNormalizeSchurMassField (anchoredConeField y)
    (∫⁻ y, g (fun i ↦ u.val*B y i*u.valᴴ) ∂ginibrePositiveFrameConeLaw k l W q) =
      ∫⁻ y, g (B y) ∂ginibrePositiveFrameConeLaw k l W q := by
  intro B
  let ν := Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure (k+1))
  let w := ginibrePositiveFrameConeWeight W q ∘ (anchoredConeField (n:=l) (k:=k+1))
  let R (y : V) (j : Fin l) := hermitianMatrixCongruence u.val (y j)
  have hR : MeasurePreserving R ν ν := measurePreserving_pi _ _ fun _ ↦
    ⟨(hermitianMatrixCongruence u.val).toContinuousLinearMap.continuous.measurable,
      map_hermitianConeMeasure_congruence_unitary u⟩
  have hA (y : V) : anchoredConeField (R y) = rotateGram u (anchoredConeField y) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (1:M) = u.val*1*u.valᴴ
      rw [Matrix.mul_one,complexUnitary_mul_conjTranspose]
    · exact hermitianMatrixOfCoordinates_congruence _ _
  have hw : Measurable w := (measurable_ginibrePositiveFrameConeWeight W q).comp measurable_anchoredSchurConeField
  have hB : Measurable B := measurable_ginibreNormalizeSchurMassField.comp measurable_anchoredSchurConeField
  change (∫⁻ y, g (rotateGram u (B y)) ∂ν.withDensity w) = ∫⁻ y, g (B y) ∂ν.withDensity w
  have h₁ : Measurable (fun y ↦ g (rotateGram u (B y))) := hg.comp ((measurable_rotateGram u).comp hB)
  have h₂ : Measurable (fun y ↦ g (B y)) := hg.comp hB
  rw [lintegral_withDensity_eq_lintegral_mul ν hw h₁, lintegral_withDensity_eq_lintegral_mul ν hw h₂]
  refine (lintegral_congr_ae ?_).trans (hR.lintegral_comp (hw.mul (hg.comp hB)))
  filter_upwards [ae_hermitianConeMeasure_pi_posDef l (k+1)] with y hy
  have hpos (i : J) : (anchoredConeField y i).PosDef := by
    refine Fin.cases ?_ (fun j ↦ hy j) i
    exact Matrix.PosDef.one
  have hsum := Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hpos i)
  change w y*g (rotateGram u (B y)) = w (R y)*g (B (R y))
  simp only [w,Function.comp_apply,B,hA]
  rw [show ginibrePositiveFrameConeWeight W q (rotateGram u (anchoredConeField y)) = _ from
    ginibrePositiveFrameConeWeight_unitary W q u (anchoredConeField y)]
  exact congrArg (fun t ↦ ginibrePositiveFrameConeWeight W q (anchoredConeField y)*g t)
    (ginibreNormalizeSchurMassField_unitary_congruence _ u hsum).symm

theorem lintegral_ginibreFrameNormalizedTrueGram_unitary (W : ℕ) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (u : U) (g : G → ℝ≥0∞) (hg : Measurable g) :
    let B (x : H) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W q
    (∫⁻ x, g (fun i ↦ u.val*B x i*u.valᴴ) ∂μ) = ∫⁻ x, g (B x) ∂μ := by
  intro B μ
  let D (y : V) := ginibreNormalizeSchurMassField (anchoredConeField y)
  let ρ := ginibrePositiveFrameConeLaw k l W q
  let R := ginibreFrameClosedAnchoredReadout (k:=k) (n:=l)
  have hD : Measurable D := measurable_ginibreNormalizeSchurMassField.comp measurable_anchoredSchurConeField
  have hρ : (ρ univ)⁻¹ • ρ = μ.map R := ginibrePositiveFrameConeLaw_normalized_eq_tangent_map W hq hδ hδ' hBulk hW
  change (∫⁻ x, (fun y ↦ g (rotateGram u (D y))) (R x) ∂μ) = ∫⁻ x, (fun y ↦ g (D y)) (R x) ∂μ
  have hR : Measurable R := measurable_ginibreFrameClosedAnchoredReadout
  have h₁ : Measurable (fun y ↦ g (rotateGram u (D y))) := hg.comp ((measurable_rotateGram u).comp hD)
  have h₂ : Measurable (fun y ↦ g (D y)) := hg.comp hD
  rw [← lintegral_map h₁ hR, ← lintegral_map h₂ hR,← hρ,
    lintegral_smul_measure,lintegral_smul_measure]
  exact congrArg ((ρ univ)⁻¹ • ·) (lintegral_ginibrePositiveFrameConeLaw_unitary W q u g hg)

theorem ginibreSchurMassCost_unitary (u : U) (B : G) (T : M) :
    ginibreSchurMassCost B (u.valᴴ*T*u.val) =
      ginibreSchurMassCost (fun i ↦ u.val*B i*u.valᴴ) T := by
  have hU := complexUnitary_mul_conjTranspose u
  have hU' := complexUnitary_conjTranspose_mul u
  change ginibreSchurMassCost B _ = ginibreSchurMassCost (rotateGram u B) _
  unfold ginibreSchurMassCost
  apply Finset.sum_congr rfl
  intro i _
  let D := frameMassThreePointAverage (finRotate (l+1)) B i
  rw [average_rotateGram]
  change ((u.valᴴ*T*u.val)ᴴ*B i*(u.valᴴ*T*u.val)*D⁻¹).trace.re =
    (Tᴴ*(u.val*B i*u.valᴴ)*T*(u.val*D*u.valᴴ)⁻¹).trace.re
  simp only [Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hU,Matrix.inv_eq_left_inv hU',
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [show (u.valᴴ*(Tᴴ*u.val)*B i*(u.valᴴ*T*u.val)*D⁻¹).trace =
    (u.valᴴ*(Tᴴ*u.val*B i*(u.valᴴ*T*u.val)*D⁻¹)).trace by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm u.valᴴ]
  simp only [Matrix.mul_assoc]

theorem lintegral_crossoverSourcePositiveFiniteCost_unitary (W : ℕ) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (hL : 3≤l+1)
    (u : U) (T : M) :
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W q
    (∫⁻ x, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W (u.valᴴ*T*u.val) x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W T x)) ∂μ := by
  intro μ
  let e : ℂ := (((Real.sqrt ((W:ℝ)*(l+1:ℝ)))⁻¹:ℝ):ℂ)
  let g (B : G) := ENNReal.ofReal (Real.exp (-((W:ℝ)*ginibreSchurMassCost B (e • T))))
  have hg : Measurable g := (((measurable_ginibreSchurMassCost.comp
    (measurable_id.prodMk measurable_const)).const_mul (W:ℝ)).neg.exp).ennreal_ofReal
  have h := lintegral_ginibreFrameNormalizedTrueGram_unitary W hq hδ hδ' hBulk hW u g hg
  let B (x : H) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  calc
    _ = ∫⁻ x, g (rotateGram u (B x)) ∂μ := by
      apply lintegral_congr
      intro x
      unfold crossoverSourcePositiveFiniteCost g
      rw [← ginibreSchurMassCost_eq_physicalSchurCost hL]
      change ENNReal.ofReal (Real.exp (-((W:ℝ)*ginibreSchurMassCost (B x) (e • (u.valᴴ*T*u.val))))) = _
      rw [show e • (u.valᴴ*T*u.val) = u.valᴴ*(e • T)*u.val by simp only [Matrix.smul_mul,Matrix.mul_smul],
        ginibreSchurMassCost_unitary]
      rfl
    _ = ∫⁻ x, g (B x) ∂μ := h
    _ = _ := by
      apply lintegral_congr
      intro x
      unfold g B crossoverSourcePositiveFiniteCost
      rw [ginibreSchurMassCost_eq_physicalSchurCost hL]

end NHBandPoisson
