module

public import NHBandPoisson.GinibreFrameTangentEnergy
public import NHBandPoisson.DependentDensityProduct

/-! The tangent positive-frame density is a product of scalar pinned Gaussian bridge laws. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "K" => GinibreHermitianComponent k
local notation "X" => HermitianMatrixCoordinates k
local notation "T" => RingIncrements (n+1)

def ginibreHermitianTangentOfComponents (x : K → ℝ) : X :=
  (fun i ↦ x (.inl i), fun p ↦
    ⟨x (.inr (.inl p))/Real.sqrt 2, x (.inr (.inr p))/Real.sqrt 2⟩)

theorem ginibreHermitianTangentComponent_ofComponents (x : K → ℝ) (p : K) :
    ginibreHermitianTangentComponent (ginibreHermitianTangentOfComponents x) p = x p := by
  have h : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rcases p with i|p
  · rfl
  · rcases p with p|p
    · exact mul_div_cancel₀ _ h
    · exact mul_div_cancel₀ _ h

theorem ginibreHermitianTangentOfComponents_component (x : X) :
    ginibreHermitianTangentOfComponents (ginibreHermitianTangentComponent x) = x := by
  have h : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  apply Prod.ext
  · rfl
  · funext p
    apply Complex.ext
    · exact mul_div_cancel_left₀ _ h
    · exact mul_div_cancel_left₀ _ h

def ginibrePositiveFrameTangentField (x : K → T) (i : Fin (n+1)) : X :=
  ginibreHermitianTangentOfComponents (fun p ↦ (x p).val i)

theorem ginibreHermitianTangentComponent_tangentField (x : K → T) (p : K) (i : Fin (n+1)) :
    ginibreHermitianTangentComponent (ginibrePositiveFrameTangentField x i) p = (x p).val i :=
  ginibreHermitianTangentComponent_ofComponents _ _

theorem ginibrePositiveFrameQuadratic_tangentField (q : ℝ) (x : K → T) :
    ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x) =
      ∑ p, quadraticRingEnergy q (x p).val := by
  rw [ginibrePositiveFrameQuadratic_eq_scalar]
  simp only [ginibreHermitianTangentComponent_tangentField]

def ginibrePositiveFrameTangentGaussian (rank sitesMinusOne : ℕ) (q W : ℝ) :
    Measure (GinibreHermitianComponent rank → RingIncrements (sitesMinusOne+1)) :=
  Measure.pi (fun _ : GinibreHermitianComponent rank ↦
    (quadraticRingGaussianIncrementLaw q W sitesMinusOne : Measure (RingIncrements (sitesMinusOne+1))))

instance (rank sitesMinusOne : ℕ) (q W : ℝ) :
    IsProbabilityMeasure (ginibrePositiveFrameTangentGaussian rank sitesMinusOne q W) := by
  unfold ginibrePositiveFrameTangentGaussian
  infer_instance

theorem exists_ginibrePositiveFrameTangentGaussian_eq_density {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ginibrePositiveFrameTangentGaussian k n q W =
        c • (Measure.pi (fun _ : K ↦ pinnedIncrementMeasure n)).withDensity
          (fun x : K → T ↦ ENNReal.ofReal
            (Real.exp (-W*ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x)))) := by
  obtain ⟨b,hb₀,hb₁,hb⟩ := exists_quadraticRingGaussianIncrementLaw_eq_density hq hδ hδ' hBulk hW n
  let storage : MeasureSpace T := ⟨pinnedIncrementMeasure n⟩
  let := storage
  let f := quadraticRingIncrementWeight (ℓ:=n+1) q W
  let g : T → ℝ≥0∞ := fun y ↦ b*f y
  have hf : Measurable f := measurable_quadraticRingIncrementWeight q W (n+1)
  have hg : Measurable g := measurable_const.mul hf
  have hμ : volume.withDensity g = (quadraticRingGaussianIncrementLaw q W n : Measure T) := by
    rw [hb,← withDensity_smul _ hf]
    rfl
  have hFin : SigmaFinite (volume.withDensity g) := by
    rw [hμ]
    infer_instance
  refine ⟨b^Fintype.card K,pow_ne_zero _ hb₀,ENNReal.pow_ne_top hb₁,?_⟩
  have hSigma : SigmaFinite storage.volume :=
    inferInstanceAs (SigmaFinite (pinnedIncrementMeasure n))
  have hProd := @pi_eq_withDensity_dependent_prod K _ (fun _ ↦ T)
    (fun _ ↦ storage) (fun _ ↦ hSigma) (fun _ ↦ g) (fun _ ↦ hg) (fun _ ↦ hFin)
  unfold ginibrePositiveFrameTangentGaussian
  simp_rw [← hμ]
  rw [hProd]
  change (Measure.pi (fun _ : K ↦ pinnedIncrementMeasure n)).withDensity (fun x ↦ ∏ i, g (x i)) = _
  have hProduct (x : K → T) :
      (∏ i, g (x i)) = (b^Fintype.card K)*ENNReal.ofReal
        (Real.exp (-W*ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x))) := by
    simp only [g,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    congr 1
    simp only [f,quadraticRingIncrementWeight,← ENNReal.ofReal_prod_of_nonneg
      (fun _ _ ↦ (Real.exp_pos _).le),← Real.exp_sum,← Finset.mul_sum,
      ginibrePositiveFrameQuadratic_tangentField]
  have hWeight : Measurable (fun x : K → T ↦ ENNReal.ofReal
      (Real.exp (-W*ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x)))) := by
    have he (x : K → T) :
        ENNReal.ofReal (Real.exp (-W*ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x))) =
          ∏ i, f (x i) := by
      simp only [f,quadraticRingIncrementWeight,← ENNReal.ofReal_prod_of_nonneg
        (fun _ _ ↦ (Real.exp_pos _).le),← Real.exp_sum,← Finset.mul_sum,
        ginibrePositiveFrameQuadratic_tangentField]
    simp_rw [he]
    exact Finset.measurable_fun_prod _ fun i _ ↦ hf.comp (measurable_pi_apply i)
  rw [funext hProduct,← withDensity_smul _ hWeight]
  rfl

end NHBandPoisson
