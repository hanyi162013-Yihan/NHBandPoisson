module

public import NHBandPoisson.GinibreWeylGaussianLaw
public import NHBandPoisson.GinibreHermitianFrobeniusPairing
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The orbital mixture of Gaussian Vandermonde eigenvalues is the
standard Gaussian in Hermitian Frobenius coordinates. -/

@[expose] public noncomputable section

open Matrix Unitary MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "K" => GinibreHermitianComponent k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "E" => EuclideanSpace ℝ K
local notation "H" => complexUnitaryHaar F

def ginibreHermitianOrbitalMatrix (x : F → ℝ) (u : U) : M :=
  conjStarAlgAut ℂ M u (Matrix.diagonal (fun i ↦ (x i:ℂ)))

theorem isHermitian_ginibreHermitianOrbitalMatrix (x : F → ℝ) (u : U) :
    (ginibreHermitianOrbitalMatrix x u).IsHermitian := by
  have hD : (Matrix.diagonal (fun i ↦ (x i:ℂ))).IsHermitian := Matrix.isHermitian_diagonal_iff.mpr
    (fun i ↦ by change star (x i:ℂ)=(x i:ℂ); simp)
  exact (hD.isSelfAdjoint.map (conjStarAlgAut ℂ M u)).isHermitian

theorem continuous_ginibreHermitianOrbitalMatrix :
    Continuous (fun p : (F → ℝ) × U ↦ ginibreHermitianOrbitalMatrix p.1 p.2) := by
  have hD : Continuous (fun x : F → ℝ ↦ Matrix.diagonal (fun i ↦ (x i:ℂ))) := by
    apply continuous_matrix
    intro i j
    by_cases h : i=j
    · subst j
      simpa only [Matrix.diagonal_apply_eq,Function.comp_def] using
        Complex.continuous_ofReal.comp (continuous_apply i)
    · simpa only [Matrix.diagonal_apply_ne _ h] using (continuous_const : Continuous (fun _ : F → ℝ ↦ (0:ℂ)))
  have hu : Continuous (fun p : (F → ℝ) × U ↦ p.2.val) := continuous_subtype_val.comp continuous_snd
  change Continuous (fun p : (F → ℝ) × U ↦ p.2.val*
    Matrix.diagonal (fun i ↦ (p.1 i:ℂ))*p.2.valᴴ)
  exact (hu.mul (hD.comp continuous_fst)).mul hu.matrix_conjTranspose

def ginibreHermitianOrbitalReadout (p : (F → ℝ) × U) : E :=
  WithLp.toLp 2 (ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix p.1 p.2))

theorem continuous_ginibreHermitianOrbitalReadout :
    Continuous (ginibreHermitianOrbitalReadout (k:=k)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_ginibreHermitianFrobeniusReadout.comp continuous_ginibreHermitianOrbitalMatrix)

def ginibreGaussianWeylOrbitalLaw (k : ℕ) : Measure (EuclideanSpace ℝ (GinibreHermitianComponent k)) :=
  ((ginibreWeylGaussianLaw k).prod (complexUnitaryHaar (Fin k))).map ginibreHermitianOrbitalReadout

instance isProbabilityMeasure_ginibreGaussianWeylOrbitalLaw (k : ℕ) :
    IsProbabilityMeasure (ginibreGaussianWeylOrbitalLaw k) :=
  (Measure.isProbabilityMeasure_map_iff continuous_ginibreHermitianOrbitalReadout.measurable.aemeasurable).mpr
    inferInstance

private theorem ginibreHermitianOrbital_inner (B : M) (hB : B.IsHermitian)
    (x : F → ℝ) (u : U) :
    ((inner ℝ (ginibreHermitianOrbitalReadout (x,u))
      (WithLp.toLp 2 (ginibreHermitianFrobeniusReadout B) : E)):ℂ) =
      (ginibreHermitianOrbitalMatrix x u*B).trace := by
  rw [PiLp.inner_apply]
  have h : (∑ p : K, inner ℝ (ginibreHermitianOrbitalReadout (x,u) p)
      ((WithLp.toLp 2 (ginibreHermitianFrobeniusReadout B) : E) p)) =
      ∑ p : K, ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix x u) p *
        ginibreHermitianFrobeniusReadout B p := by
    apply Finset.sum_congr rfl
    intro p _
    change ginibreHermitianFrobeniusReadout B p *
      ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix x u) p = _
    exact mul_comm _ _
  rw [h,sum_ginibreHermitianFrobeniusReadout_mul
    (isHermitian_ginibreHermitianOrbitalMatrix x u) hB,
    ginibreHermitian_trace_mul_eq_ofReal_re (isHermitian_ginibreHermitianOrbitalMatrix x u) hB]

private theorem trace_ginibreHermitianOrbital_product (B : M) (Q : U) (a x : F → ℝ)
    (hB : B=ginibreHermitianOrbitalMatrix a Q) (u : U) :
    (ginibreHermitianOrbitalMatrix x (Q*u)*B).trace*Complex.I =
      ginibrePairedOrbitalExponent (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ)) u := by
  let D := Matrix.diagonal (fun i ↦ (x i:ℂ))
  let A := Matrix.diagonal (fun i ↦ (a i:ℂ))
  have hQA : Q.valᴴ*B*Q.val = A := by
    change B=Q.val*A*Q.valᴴ at hB
    rw [hB,Matrix.mul_assoc Q.val A Q.valᴴ,← Matrix.mul_assoc Q.valᴴ Q.val _,
      complexUnitary_conjTranspose_mul,Matrix.one_mul,Matrix.mul_assoc,
      complexUnitary_conjTranspose_mul,Matrix.mul_one]
  let v := (Q*u).val
  have hV : vᴴ*B*v = u.valᴴ*A*u.val := by
    change (Q.val*u.val)ᴴ*B*(Q.val*u.val)=_
    rw [Matrix.conjTranspose_mul]
    calc
      _ = u.valᴴ*(Q.valᴴ*B*Q.val)*u.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQA]
  have hTrace : (v*D*vᴴ*B).trace=(vᴴ*B*v*D).trace := by
    calc
      _ = ((v*D)*(vᴴ*B)).trace := by rw [Matrix.mul_assoc]
      _ = ((vᴴ*B)*(v*D)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hDiag : Matrix.diagonal (fun i ↦ Complex.I*(a i:ℂ))=Complex.I • A := by
    unfold A
    rw [← Matrix.diagonal_smul]
    congr 1
  change (v*D*vᴴ*B).trace*Complex.I = _
  rw [hTrace,hV,ginibrePairedOrbitalExponent,hDiag,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,mul_comm]

theorem norm_sq_ginibreHermitianOrbital_frequency (B : M) (hB : B.IsHermitian)
    (Q : U) (a : F → ℝ) (h : B=ginibreHermitianOrbitalMatrix a Q) :
    ‖(WithLp.toLp 2 (ginibreHermitianFrobeniusReadout B):E)‖^2 = ∑ i, (a i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ p : K, (ginibreHermitianFrobeniusReadout B p)^2)=_
  rw [sum_ginibreHermitianFrobeniusReadout_sq hB]
  let D := Matrix.diagonal (fun i ↦ (a i:ℂ))
  change B=Q.val*D*Q.valᴴ at h
  have hP : B*B=Q.val*(D*D)*Q.valᴴ := by
    rw [h]
    calc
      _ = Q.val*D*(Q.valᴴ*Q.val)*D*Q.valᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [complexUnitary_conjTranspose_mul,Matrix.mul_one,Matrix.mul_assoc Q.val D D]
  rw [hP,Matrix.trace_mul_comm,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]
  simp [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,← Complex.ofReal_mul,pow_two]

theorem charFun_ginibreGaussianWeylOrbitalLaw (b : E) :
    charFun (ginibreGaussianWeylOrbitalLaw k) b = Complex.exp (- ‖b‖^2/2) := by
  let B := hermitianMatrixOfCoordinates (ginibreHermitianTangentOfComponents b.ofLp)
  have hB : B.IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  have hRead : (WithLp.toLp 2 (ginibreHermitianFrobeniusReadout B):E)=b := by
    rw [show ginibreHermitianFrobeniusReadout B=b.ofLp from
      ginibreHermitianFrobeniusReadout_matrixOfComponents b.ofLp]
  let a := hB.eigenvalues
  let Q := hB.eigenvectorUnitary
  have hBQ : B=ginibreHermitianOrbitalMatrix a Q := hB.spectral_theorem
  let f (y : E) := Complex.exp (((inner ℝ y b:ℝ):ℂ)*Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  let μ := ginibreWeylGaussianLaw k
  let g (p : (F → ℝ) × U) := f (ginibreHermitianOrbitalReadout p)
  have hG : Integrable g (μ.prod H) := by
    refine (integrable_const (1:ℝ)).mono' (hf.comp continuous_ginibreHermitianOrbitalReadout).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p ↦ by
      simp [g,f,Complex.norm_exp,Complex.mul_re]
  have hEval (x : F → ℝ) : (∫ u, g (x,u) ∂H) =
      ginibreOrbitalComplexIntegral (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ)) := by
    rw [← integral_mul_left_eq_self (fun u ↦ g (x,u)) Q]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u ↦ ?_
    change Complex.exp (((inner ℝ (ginibreHermitianOrbitalReadout (x,Q*u)) b:ℝ):ℂ)*Complex.I) =
      Complex.exp (ginibrePairedOrbitalExponent (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ)) u)
    rw [← hRead,ginibreHermitianOrbital_inner B hB,trace_ginibreHermitianOrbital_product B Q a x hBQ]
  unfold charFun ginibreGaussianWeylOrbitalLaw
  change (∫ y, f y ∂(μ.prod H).map ginibreHermitianOrbitalReadout)=_
  rw [integral_map continuous_ginibreHermitianOrbitalReadout.measurable.aemeasurable
    hf.aestronglyMeasurable,integral_prod g hG]
  simp_rw [hEval]
  rw [integral_ginibreWeylGaussianLaw_orbital_fourier]
  have hn : ‖b‖^2=∑ i, (a i)^2 := hRead ▸ norm_sq_ginibreHermitianOrbital_frequency B hB Q a hBQ
  have hCast : (Real.exp (- ‖b‖^2/2):ℂ)=Complex.exp (- ‖b‖^2/2) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [← hCast,hn,← Complex.ofReal_prod,← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib]

theorem ginibreGaussianWeylOrbitalLaw_eq_stdGaussian (k : ℕ) :
    ginibreGaussianWeylOrbitalLaw k = stdGaussian (EuclideanSpace ℝ (GinibreHermitianComponent k)) := by
  apply Measure.ext_of_charFun
  funext b
  rw [charFun_ginibreGaussianWeylOrbitalLaw,charFun_stdGaussian]

end NHBandPoisson
