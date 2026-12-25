module

public import NHBandPoisson.GinibreConditionalChartRemoval
public import NHBandPoisson.GinibreSimplexSchurIntegral

/-! The retained conditional Schur moment is a jointly measurable test
of the Gram field and Schur entries in the exact simplex formula. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Classical ComplexOrder MatrixOrder NNReal ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "I" => J×F
local notation "P" => Fin (k*l)
local notation "R" => F⊕Fin m
local notation "M" => Matrix F F ℂ
local notation "T" => (FlagLowerEntry k→ℂ)
local notation "X" => HermitianMatrixCoordinates k
local notation "Ω" => ((J→M)×(J→ComplexUnitary F))

def ginibreGramBlockAmplitude (B : J→M) : Matrix I F ℂ :=
  fun i a ↦ CFC.sqrt (B i.1) i.2 a

def ginibreGramBlockComplement (B : J→M) : Matrix I P ℂ :=
  ginibreFrameComplement (ginibreRingFramePivotLayout l k) (ginibreGramBlockAmplitude B)

theorem measurable_ginibreGramBlockAmplitude : Measurable (ginibreGramBlockAmplitude (k:=k) (l:=l)) := by
  apply Measurable.of_eval_matrix
  intro i a
  exact (CFC.measurable_sqrt.comp (measurable_pi_apply i.1)).eval_matrix (i:=i.2) (j:=a)

theorem measurable_ginibreGramBlockComplement : Measurable (ginibreGramBlockComplement (k:=k) (l:=l)) :=
  measurable_ginibreFrameComplement _ measurable_ginibreGramBlockAmplitude

private theorem measurable_rect_mul {S A B C : Type*} [MeasurableSpace S] [Fintype B]
    {f : S→Matrix A B ℂ} {g : S→Matrix B C ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x*g x) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun b _ ↦
    (hf.eval_matrix (i:=i) (j:=b)).mul (hg.eval_matrix (i:=b) (j:=j))

private theorem measurable_rect_adjoint {S A B : Type*} [MeasurableSpace S]
    {f : S→Matrix A B ℂ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x)ᴴ) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact Complex.continuous_conj.measurable.comp (hf.eval_matrix (i:=j) (j:=i))

private theorem measurable_rect_sum {S A B C : Type*} [MeasurableSpace S]
    (s : Finset C) {f : C→S→Matrix A B ℂ} (hf : ∀ i∈s,Measurable (f i)) :
    Measurable (fun x ↦ ∑ i∈s,f i x) := by
  apply Measurable.of_eval_matrix
  intro a b
  simp only [Matrix.sum_apply]
  exact Finset.measurable_fun_sum s fun i hi ↦ (hf i hi).eval_matrix (i:=a) (j:=b)

private theorem measurable_rect_sub {S A B : Type*} [MeasurableSpace S]
    {f g : S→Matrix A B ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x-g x) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact (hf.eval_matrix (i:=i) (j:=j)).sub (hg.eval_matrix (i:=i) (j:=j))

set_option maxHeartbeats 4000000 in
theorem measurable_ginibreRingRedistributedIntegrand_of_measurable
    {S : Type*} [MeasurableSpace S] (z : F→ℂ)
    {A : S→M} {Q : S→Matrix I F ℂ} {U : S→Matrix I P ℂ}
    {V : S→(J→M)} {Y : S→(J→ComplexUnitary F)}
    (hA : Measurable A) (hQ : Measurable Q) (hU : Measurable U)
    (hV : Measurable V) (hY : Measurable Y) (n : ℕ) :
    Measurable (fun s ↦ ginibreRingRedistributedIntegrand z (A s) (Q s) (U s) (V s) (Y s) n) := by
  let D (s : S) := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
    (Q s) (U s) (A s)
  let E (s : S) (i : J) := (U s)ᴴ*ginibreRingAmplitudeBlock i*U s
  let B (s : S) (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) (Q s) (U s)
  let H (s : S) (i : J) := V s i*(Y s i).val
  let G (s : S) (i : J) := (Y s i).valᴴ
  have hYval (i : J) : Measurable (fun s ↦ (Y s i).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp hY)
  have hH (i : J) : Measurable (fun s ↦ H s i) :=
    measurable_rect_mul ((measurable_pi_apply i).comp hV) (hYval i)
  have hG (i : J) : Measurable (fun s ↦ G s i) := measurable_rect_adjoint (hYval i)
  have hE (i : J) : Measurable (fun s ↦ E s i) :=
    measurable_rect_mul (measurable_rect_mul (measurable_rect_adjoint hU) measurable_const) hU
  have hInv (i : J) :
      Measurable (fun s ↦ (flagConstraintCovariance (ginibreRingAmplitudeActive i) (Q s))⁻¹) :=
    (ginibreMeasurable_matrix_inv_of_continuous (k:=k) continuous_id).comp
      (measurable_rect_mul (measurable_rect_mul (measurable_rect_adjoint hQ) measurable_const) hQ)
  have hD : Measurable D := by
    unfold D ginibreProjectedFlagMean
    refine measurable_rect_mul (measurable_rect_mul (measurable_rect_adjoint hU)
      (measurable_rect_sum _ fun i _ ↦ ?_)) hU
    exact measurable_rect_mul (measurable_rect_mul measurable_const (measurable_rect_mul hQ hA))
      (measurable_rect_mul (measurable_rect_mul (hInv i) (measurable_rect_adjoint hQ)) measurable_const)
  have hB (i : J) : Measurable (fun s ↦ B s i) := by
    unfold B flagComplementCovariance flagRowResidualCovariance
    refine measurable_rect_mul (measurable_rect_mul (measurable_rect_adjoint hU)
      (measurable_rect_sub measurable_const ?_)) hU
    exact measurable_rect_mul (measurable_rect_mul
      (measurable_rect_mul (measurable_rect_mul measurable_const hQ) (hInv i))
      (measurable_rect_adjoint hQ)) measurable_const
  have hSpecial : Measurable (fun s ↦ ginibreFormalSpecialMatrix (RingHom.id ℂ)
      (D s) z (E s) (B s) (H s) (G s)) := by
    apply Measurable.of_eval_matrix
    rintro (⟨a,α⟩|⟨a,α⟩) (⟨b,β⟩|⟨b,β⟩)
    · simp only [ginibreFormalSpecialMatrix,Matrix.fromBlocks_apply₁₁,Matrix.map_apply,RingHom.id_apply,
        Matrix.blockDiagonal_apply]
      split_ifs
      · exact measurable_const.sub (hD.eval_matrix (i:=a) (j:=b))
      · exact measurable_const
    · simp only [ginibreFormalSpecialMatrix,Matrix.fromBlocks_apply₁₂,Matrix.of_apply,RingHom.id_apply]
      exact (Finset.measurable_fun_sum _ fun i _ ↦ (hE i).eval_matrix.mul (hH i).eval_matrix).neg
    · simp only [ginibreFormalSpecialMatrix,Matrix.fromBlocks_apply₂₁,Matrix.of_apply,RingHom.id_apply]
      exact Finset.measurable_fun_sum _ fun i _ ↦ (hB i).eval_matrix.mul (hG i).eval_matrix
    · simp only [ginibreFormalSpecialMatrix,Matrix.fromBlocks_apply₂₂,Matrix.map_apply,RingHom.id_apply,
        Matrix.blockDiagonal_apply]
      split_ifs
      · exact Complex.continuous_conj.measurable.comp
          (measurable_const.sub (hD.eval_matrix (i:=b) (j:=a)))
      · exact measurable_const
  have hOrdinary (i : J) : Measurable (fun s ↦
      ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ ginibreRingOrdinaryWeight j i) i (H s) (G s)) := by
    apply Measurable.of_eval_matrix
    rintro (a|a) (b|b)
    · exact measurable_const
    · exact ((hH i).eval_matrix (i:=a) (j:=b)).neg
    · simp only [ginibreFormalOrdinaryMatrix,Matrix.fromBlocks_apply₂₁,Matrix.of_apply,RingHom.id_apply]
      exact Finset.measurable_fun_sum _ fun j _ ↦
        ((hG j).eval_matrix (i:=a) (j:=b)).const_mul (ginibreRingOrdinaryWeight j i)
    · exact measurable_const
  change Measurable (fun s ↦
    ginibreFormalFactoredDeterminant (RingHom.id ℂ) (D s) z (E s) (B s) ginibreRingOrdinaryWeight n (H s) (G s))
  unfold ginibreFormalFactoredDeterminant
  refine (continuous_id.matrix_det.measurable.comp hSpecial).mul ?_
  exact Finset.measurable_fun_prod _ fun i _ ↦ (continuous_id.matrix_det.measurable.comp (hOrdinary i)).pow_const n

def ginibreSchurGramRetainedMoment (z : F→ℂ) (q θ : ℝ) (D : Set M) (n : ℕ)
    (B : J→M) (v : T) : ℂ :=
  let W : ℝ≥0 := ((k+n:ℕ):ℝ≥0)
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  ∫ x : Ω in (ginibreRadialAngularRejected q θ D)ᶜ,
    ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
      (ginibreGramBlockAmplitude B) (ginibreGramBlockComplement B) x.1 x.2 n ∂μ.prod ν

theorem measurable_ginibreSchurGramRetainedMoment (z : F→ℂ) (q θ : ℝ)
    (D : Set M) (n : ℕ) :
    Measurable (fun p : (J→M)×T ↦ ginibreSchurGramRetainedMoment z q θ D n p.1 p.2) := by
  let W : ℝ≥0 := ((k+n:ℕ):ℝ≥0)
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let μ₀ := (μ.prod ν).restrict (ginibreRadialAngularRejected q θ D)ᶜ
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw W k k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul (W:ℝ)⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let _ : SFinite μ₀ := by unfold μ₀; infer_instance
  let S := ((J→M)×T)×Ω
  have hA : Measurable (fun s : S ↦ schurFlagUpperOfSpectral z s.1.2) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp
      (measurable_const.prodMk (measurable_snd.comp measurable_fst))
  have hB : Measurable (fun s : S ↦ s.1.1) := measurable_fst.comp measurable_fst
  have hG := measurable_ginibreRingRedistributedIntegrand_of_measurable z hA
    (measurable_ginibreGramBlockAmplitude.comp hB) (measurable_ginibreGramBlockComplement.comp hB)
    (measurable_fst.comp (measurable_snd : Measurable (Prod.snd : S→Ω)))
    (measurable_snd.comp (measurable_snd : Measurable (Prod.snd : S→Ω))) n
  exact (hG.stronglyMeasurable.integral_prod_right' (ν:=μ₀)).measurable

def ginibreSchurGramRetainedTest (z : F→ℂ) (q θ : ℝ) (D : Set M) (n : ℕ)
    (frameCut : Set (J→M)) (mark : (J→M)→ℝ) (p : (J→M)×T) : ℂ :=
  if p.1∈frameCut then mark p.1 • ginibreSchurGramRetainedMoment z q θ D n p.1 p.2
  else 0

theorem measurable_ginibreSchurGramRetainedTest (z : F→ℂ) (q θ : ℝ) (D : Set M) (n : ℕ)
    {frameCut : Set (J→M)} (hCut : MeasurableSet frameCut) (mark : (J→M)→ℝ)
    (hMark : Measurable mark) :
    Measurable (ginibreSchurGramRetainedTest z q θ D n frameCut mark) := by
  unfold ginibreSchurGramRetainedTest
  apply Measurable.ite
  · exact measurable_fst hCut
  · exact (hMark.comp measurable_fst).smul (measurable_ginibreSchurGramRetainedMoment z q θ D n)
  · exact measurable_const

set_option maxHeartbeats 3500000 in
theorem integral_ginibreCanonicalRetainedGram_eq_simplex
    (d : R≃Site (k+n) (l+1))
    (pv : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<k+n) (hL : 3≤l+1) (z : F→ℂ) (q θ : ℝ) (D : Set M)
    {frameCut : Set (J→M)} (hCut : MeasurableSet frameCut)
    (mark : (J→M)→ℝ) (hMark : Measurable mark) :
    let W := k+n
    let N := W*(l+1)
    let C := (complexWishartDensityConstant k n)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) k k)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    (∫ u,(∫ v : T,
        (schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) pv
          ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal •
        (if B u∈frameCut then
          mark (B u) • ∫ x : Ω in (ginibreRadialAngularRejected q θ D)ᶜ,
            ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
              (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u)
              x.1 x.2 n ∂μ.prod ν
        else 0)) ∂complexUnitaryHaar R) =
      (((W:ℝ)/Real.pi)^(k*N)*C.toReal) •
        ∫ y : Fin l→X,(ginibreSchurSimplexDensity W y).toReal •
          ginibreSchurMassTriangularIntegral W z (ginibreSchurGramRetainedTest z q θ D n frameCut mark)
            (ginibreSchurSimplexField y) := by
  intro W N C μ ν B
  have hMain := integral_schurFlagHaarRowDensity_eq_simplex_for_complex_gram_test
    d pv hW hL z _ (measurable_ginibreSchurGramRetainedTest z q θ D n hCut mark hMark)
  exact hMain

end NHBandPoisson
