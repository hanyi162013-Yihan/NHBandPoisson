module

public import NHBandPoisson.CrossoverUnrestrictedFrameGaussianLaw
public import NHBandPoisson.CrossoverFrameFilteredTaylorVariance
public import NHBandPoisson.CrossoverPinnedScalarReferenceLaw
public import NHBandPoisson.DependentRowProduct

/-! The standardized unrestricted frame in the coupling is the
full cyclic linear filter of independent real standard Gaussians. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" L "]" => EuclideanSpace ℝ (Fin L)
local notation "F[" k "," L "]" => Fin L → HermitianMatrixCoordinates k

theorem map_crossoverScalarFullFilter_eq_referenceGaussian
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {L : ℕ} (hL : 2 ≤ L) :
    (crossoverGaussianBlockLaw L).map (fun x ↦ WithLp.toLp 2
      (crossoverFilteredInnovation (finRotate L).symm (Finset.range L) (crossoverScalarARWeight q L) x)) =
      quadraticRingReferenceGaussian q 1 L := by
  let M := cyclicGaussianInnovationMatrix (crossoverScalarARScale q) (crossoverScalarARParameter q) 1 L
  let R := rectangularEuclideanLinear M
  let U : (Fin L → ℝ) → E[L] := WithLp.toLp 2
  have hMap : (fun x ↦ WithLp.toLp 2 (crossoverFilteredInnovation (finRotate L).symm
        (Finset.range L) (crossoverScalarARWeight q L) x)) = R ∘ U := by
    funext x
    ext i
    exact (congrFun (crossoverScalarAR_innovation_mulVec_eq_filtered hq hδ hδ' hBulk hL x) i).symm
  rw [hMap, ← Measure.map_map R.continuous.measurable (PiLp.continuous_toLp 2 _).measurable,
    show (crossoverGaussianBlockLaw L).map U = stdGaussian E[L] from map_pi_eq_stdGaussian,
    show (stdGaussian E[L]).map R = multivariateGaussian 0 (M * Mᴴ) from
      map_stdGaussian_rectangularEuclideanLinear M,
    crossoverScalarAR_innovation_covariance hq hδ hδ' hBulk (by norm_num : (0 : ℝ) < 1)]
  rfl

def crossoverFrameFromGaussianComponents {k L : ℕ} (z : K[k] → E[L]) : F[k,L] :=
  fun i ↦ ginibreHermitianTangentOfComponents (fun p ↦ z p i)

theorem measurable_crossoverFrameFromGaussianComponents (k L : ℕ) :
    Measurable (crossoverFrameFromGaussianComponents (k := k) (L := L)) := by
  apply Measurable.of_eval
  intro i
  have h (p : K[k]) : Measurable (fun z : K[k] → E[L] ↦ z p i) :=
    (PiLp.proj 2 (fun _ : Fin L ↦ ℝ) i : E[L] →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_pi_apply p)
  unfold crossoverFrameFromGaussianComponents ginibreHermitianTangentOfComponents
  apply Measurable.prodMk
  · exact Measurable.of_eval fun j ↦ h (.inl j)
  · apply Measurable.of_eval
    intro p
    exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
      (((h (.inr (.inl p))).div_const _).prodMk ((h (.inr (.inr p))).div_const _))

set_option maxHeartbeats 7800000 in
theorem map_standardized_crossoverUnrestrictedFrame_eq_fullFilter
    {k n : ℕ} {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : q ≤ 1 - δ) (hW : 0 < W) (hL : 2 ≤ n + 1) :
    ((crossoverHierarchicalFrameCoupling n q W (k + 1)).map Prod.snd).map
        (fun x : F[k+1,n+1] ↦ Real.sqrt W • x) =
      (Measure.pi (fun _ : Fin (n + 1) × K[k+1] ↦ gaussianReal 0 1)).map
        (crossoverFilteredFrameField (Finset.range (n + 1)) (crossoverScalarARWeight q (n + 1))) := by
  let L := n + 1
  let I := K[k+1]
  let c := Real.sqrt W
  let T := crossoverFrameFromGaussianComponents (k := k + 1) (L := L)
  let C := crossoverFrameGaussianComponents (k := k + 1) (L := L)
  let R (z : I → E[L]) (p : I) := c • z p
  let F (x : Fin L → ℝ) := WithLp.toLp 2
    (crossoverFilteredInnovation (finRotate L).symm (Finset.range L) (crossoverScalarARWeight q L) x)
  let S (x : I → Fin L → ℝ) (p : I) := F (x p)
  let G (x : Fin L × I → ℝ) (p : I) (i : Fin L) := x (i, p)
  let ν := crossoverGaussianBlockLaw L
  let μ := quadraticRingReferenceGaussian q W L
  let μ₁ := quadraticRingReferenceGaussian q 1 L
  have hT : Measurable T := measurable_crossoverFrameFromGaussianComponents _ _
  have hC : Measurable C := measurable_crossoverFrameGaussianComponents _ _
  have hScalar : Measurable (fun v : E[L] ↦ c • v) := (continuous_const_smul c).measurable
  have hR : Measurable R := Measurable.of_eval fun p ↦ hScalar.comp (measurable_pi_apply p)
  have hF : Measurable F := (PiLp.continuous_toLp 2 _).measurable.comp (by
    apply Measurable.of_eval
    intro i
    unfold crossoverFilteredInnovation
    fun_prop)
  have hS : Measurable S := Measurable.of_eval fun p ↦ hF.comp (measurable_pi_apply p)
  have hG := measurePreserving_curry_const (I := I) (J := Fin L) (gaussianReal 0 1)
  have hGmap : (Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)).map G = Measure.pi (fun _ : I ↦ ν) := by
    let e := Equiv.prodComm (Fin L) I
    have hE := measurePreserving_piCongrLeft (fun _ : I × Fin L ↦ gaussianReal 0 1) e
    exact (hG.comp hE).map_eq
  have hGM : Measurable G := Measurable.of_eval fun p ↦
    Measurable.of_eval fun i ↦ measurable_pi_apply (i, p)
  have hμ₁ : IsProbabilityMeasure μ₁ := by unfold μ₁ quadraticRingReferenceGaussian; infer_instance
  have hScale : μ.map (fun v : E[L] ↦ c • v) = μ₁ := by
    have h := map_smul_quadraticRingReferenceGaussian hq hδ hBulk (by norm_num : (0 : ℝ) < 1)
      (show c ≠ 0 from (Real.sqrt_pos.mpr hW).ne') L
    rw [mul_one, show c ^ 2 = W from Real.sq_sqrt hW.le] at h
    exact h
  have hFilter : ν.map F = μ₁ := map_crossoverScalarFullFilter_eq_referenceGaussian hq hδ hδ' hBulk hL
  have hId : (fun x : F[k+1,L] ↦ c • x) = T ∘ R ∘ C := by
    funext x i
    change c • x i = ginibreHermitianTangentOfComponents (fun p ↦ c * ginibreHermitianTangentComponent (x i) p)
    have h (p : I) : c * ginibreHermitianTangentComponent (x i) p =
        ginibreHermitianTangentComponent (c • x i) p :=
      ((ginibreHermitianTangentComponentLinear p).map_smul c (x i)).symm
    simp_rw [h, ginibreHermitianTangentOfComponents_component]
  have hFilt : crossoverFilteredFrameField (k := k) (L := L) (Finset.range L) (crossoverScalarARWeight q L) =
      T ∘ S ∘ G := rfl
  let _ : IsProbabilityMeasure (μ.map (fun v : E[L] ↦ c • v)) := hScale ▸ hμ₁
  let _ : IsProbabilityMeasure (ν.map F) := hFilter ▸ hμ₁
  rw [hId, hFilt, ← Measure.map_map hT (hR.comp hC), ← Measure.map_map hR hC,
    map_crossoverUnrestrictedFrameGaussianComponents_eq_pi hq hδ hBulk hW,
    ← Measure.map_map hT (hS.comp hGM), ← Measure.map_map hS hGM, hGmap]
  have hLeft : (Measure.pi (fun _ : I ↦ μ)).map R = Measure.pi (fun _ : I ↦ μ₁) := by
    rw [show (Measure.pi (fun _ : I ↦ μ)).map R =
        Measure.pi (fun _ : I ↦ μ.map (fun v : E[L] ↦ c • v)) from
      Measure.pi_map_pi (fun _ ↦ hScalar.aemeasurable)]
    simp only [hScale]
  have hRight : (Measure.pi (fun _ : I ↦ ν)).map S = Measure.pi (fun _ : I ↦ μ₁) := by
    rw [show (Measure.pi (fun _ : I ↦ ν)).map S = Measure.pi (fun _ : I ↦ ν.map F) from
      Measure.pi_map_pi (fun _ ↦ hF.aemeasurable)]
    simp only [hFilter]
  rw [hLeft, hRight]

end NHBandPoisson
