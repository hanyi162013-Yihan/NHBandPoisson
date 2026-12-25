module

public import NHBandPoisson.GinibreCayleyUnitaryReadout
public import NHBandPoisson.GinibreMatrixLogChart
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The transition from Hermitian exponential coordinates to Cayley coordinates. -/

@[expose] public noncomputable section

open Matrix NormedSpace Set Filter
open scoped Matrix.Norms.Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (F × F → ℝ)

def ginibreHermitianCoordinateExp (x : V) : U :=
  ginibreHermitianExponential (ginibreHermitianCoordinateMap k x) (by
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x)

def ginibreExponentialCayley (x : V) : V :=
  ginibreUnitaryCayleyReadout (ginibreHermitianCoordinateExp x)

def ginibreCoordinateImaginaryMatrix (k₀ : ℕ) :
    (Fin k₀ × Fin k₀ → ℝ) →L[ℝ] Matrix (Fin k₀) (Fin k₀) ℂ :=
  ((Complex.I • ContinuousLinearMap.id ℂ _).restrictScalars ℝ).comp
    (ginibreHermitianCoordinateMap k₀)

theorem ginibreCoordinateImaginaryMatrix_apply (x : V) :
    ginibreCoordinateImaginaryMatrix k x=Complex.I • ginibreHermitianCoordinateMap k x := rfl

theorem ginibreHermitianCoordinateExp_val (x : V) :
    (ginibreHermitianCoordinateExp x).val=ginibreMatrixExponential (ginibreCoordinateImaginaryMatrix k x) := rfl

@[simp] theorem ginibreHermitianCoordinateExp_zero : (ginibreHermitianCoordinateExp (0:V))=1 := by
  apply Subtype.ext
  rw [ginibreHermitianCoordinateExp_val,map_zero,ginibreMatrixExponential,exp_zero]
  rfl

@[simp] theorem ginibreExponentialCayley_zero : ginibreExponentialCayley (0:V)=0 := by
  rw [ginibreExponentialCayley,ginibreHermitianCoordinateExp_zero,ginibreUnitaryCayleyReadout_one]

theorem ginibreExponentialCayley_apply (x : V) :
    ginibreExponentialCayley x =
      let E := (ginibreHermitianCoordinateExp x).val
      ginibreHermitianCoordinateReadout k ((-Complex.I) • ((E-1)*(E+1)⁻¹)) := by
  rw [ginibreExponentialCayley,ginibreUnitaryCayleyReadout,ginibreCayleyTranslation,
    ginibreCayleyTranslationP_zero,ginibreCayleyTranslationQ_zero]

theorem contDiffAt_ginibreHermitianCoordinateExp_val (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun x : V ↦ (ginibreHermitianCoordinateExp x).val) 0 := by
  simp_rw [ginibreHermitianCoordinateExp_val]
  exact ((exp_analytic (𝕂:=ℝ) (ginibreCoordinateImaginaryMatrix k 0)).contDiffAt :
    ContDiffAt ℝ n (ginibreMatrixExponential (k:=k)) _).comp 0
      (ginibreCoordinateImaginaryMatrix k).contDiff.contDiffAt

private theorem isUnit_ginibreExp_plus_one_zero :
    IsUnit ((ginibreHermitianCoordinateExp (0:V)).val+1) := by
  rw [ginibreHermitianCoordinateExp_zero,add_comm,Matrix.isUnit_iff_isUnit_det]
  have h := isUnit_det_one_add_ginibreCayley (0:M) Matrix.isHermitian_zero
  rwa [ginibreCayley_zero] at h

private theorem contDiffAt_ginibreExp_plus_one_inv (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun x : V ↦ ((ginibreHermitianCoordinateExp x).val+1)⁻¹) 0 := by
  let Q (x : V) := (ginibreHermitianCoordinateExp x).val+1
  have hQ : ContDiffAt ℝ n Q 0 :=
    (contDiffAt_ginibreHermitianCoordinateExp_val n).add contDiffAt_const
  obtain ⟨q,hq⟩ := isUnit_ginibreExp_plus_one_zero (k:=k)
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  have h : ContDiffAt ℝ n (Ring.inverse : M → M) (Q 0) := by
    change ContDiffAt ℝ n (Ring.inverse : M → M) ((ginibreHermitianCoordinateExp (0:V)).val+1)
    rw [← hq]
    exact contDiffAt_ringInverse ℝ q
  exact h.comp 0 hQ

theorem contDiffAt_ginibreExponentialCayley (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (@ginibreExponentialCayley k) 0 := by
  let E (x : V) := (ginibreHermitianCoordinateExp x).val
  let Q (x : V) := E x + 1
  have hE : ContDiffAt ℝ n E 0 := contDiffAt_ginibreHermitianCoordinateExp_val n
  have hi : ContDiffAt ℝ n (fun x ↦ (Q x)⁻¹) 0 := contDiffAt_ginibreExp_plus_one_inv n
  have h' : ginibreExponentialCayley = fun x : V ↦
      ginibreHermitianCoordinateReadout k ((-Complex.I) • ((E x-1)*(Q x)⁻¹)) := by
    funext x
    exact ginibreExponentialCayley_apply x
  rw [h']
  exact (ginibreHermitianCoordinateReadout k).contDiff.contDiffAt.comp 0
    (((hE.sub contDiffAt_const).mul hi).const_smul (-Complex.I))

theorem eventually_ginibreCayleyCoordinateUnitary_exponential :
    ∀ᶠ x : V in 𝓝 0,
      ginibreCayleyCoordinateUnitary (ginibreExponentialCayley x)=ginibreHermitianCoordinateExp x := by
  let E := @ginibreHermitianCoordinateExp k
  have h : ContinuousAt (fun x : V ↦ (1:M)+(E x).val) 0 :=
    continuousAt_const.add (contDiffAt_ginibreHermitianCoordinateExp_val 1).continuousAt
  have hu : ∀ᶠ x in 𝓝 (0:V), IsUnit ((1:M)+(E x).val) :=
    h.eventually (Units.isOpen.mem_nhds (by
      change IsUnit ((1:M)+(E 0).val)
      rw [add_comm]
      exact isUnit_ginibreExp_plus_one_zero))
  filter_upwards [hu] with x hx
  have hx' : E x ∈ Set.range (@ginibreCayleyCoordinateUnitary k) := by
    rw [ginibreCayleyCoordinateUnitary_range]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hx
  obtain ⟨y,hy⟩ := hx'
  change ginibreCayleyCoordinateUnitary (ginibreUnitaryCayleyReadout (E x))=E x
  rw [← hy,ginibreUnitaryCayleyReadout_leftInverse]

theorem eventually_ginibreHermitianCoordinateExp_leftInverse :
    ∀ᶠ x : V in 𝓝 0,
      ginibreHermitianCoordinateReadout k ((-Complex.I) •
        ginibreMatrixLogNear (ginibreHermitianCoordinateExp x).val)=x := by
  have hc : ContinuousAt (ginibreCoordinateImaginaryMatrix k) 0 :=
    (ginibreCoordinateImaginaryMatrix k).continuous.continuousAt
  have he : ∀ᶠ x : V in 𝓝 0,
      ginibreMatrixLogNear (ginibreMatrixExponential (ginibreCoordinateImaginaryMatrix k x)) =
        ginibreCoordinateImaginaryMatrix k x := by
    have hT : Tendsto (ginibreCoordinateImaginaryMatrix k) (𝓝 (0:V)) (𝓝 (0:M)) := by
      change Tendsto (ginibreCoordinateImaginaryMatrix k) (𝓝 (0:V))
        (𝓝 (ginibreCoordinateImaginaryMatrix k 0)) at hc
      rwa [map_zero] at hc
    exact hT.eventually (eventually_ginibreMatrixLogNear_exp (k:=k))
  filter_upwards [he] with x hx
  rw [ginibreHermitianCoordinateExp_val,hx,ginibreCoordinateImaginaryMatrix_apply,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul,ginibreHermitianCoordinateReadout_leftInverse]

private theorem ginibreExp_plus_one_inv_zero :
    ((ginibreHermitianCoordinateExp (0:V)).val+1)⁻¹=(1/2:ℂ) • (1:M) := by
  rw [ginibreHermitianCoordinateExp_zero]
  apply Matrix.inv_eq_right_inv
  change ((1:M)+1)*((1/2:ℂ) • (1:M))=1
  rw [Matrix.mul_smul,Matrix.mul_one,smul_add,← add_smul]
  norm_num

theorem hasFDerivAt_ginibreExponentialCayley_zero :
    HasFDerivAt (@ginibreExponentialCayley k) ((1/2:ℝ) • (1:V →L[ℝ] V)) 0 := by
  let E (x : V) := (ginibreHermitianCoordinateExp x).val
  let Q (x : V) := (E x+1)⁻¹
  let L := ginibreCoordinateImaginaryMatrix k
  have hE : HasFDerivAt E L 0 := by
    have h0 := (ginibreMatrixExponential_strictDeriv (k:=k)).hasFDerivAt.restrictScalars ℝ
    have h : HasFDerivAt (ginibreMatrixExponential (k:=k))
        ((ContinuousLinearEquiv.refl ℂ M : M →L[ℂ] M).restrictScalars ℝ) (L 0) := by
      rw [map_zero]
      exact h0
    have h := h.comp (0:V) L.hasFDerivAt
    exact h
  have hQ : DifferentiableAt ℝ Q 0 :=
    (contDiffAt_ginibreExp_plus_one_inv 1).differentiableAt (by norm_num)
  have hProd := ((hE.sub_const (1:M)).mul' hQ.hasFDerivAt).const_smul (-Complex.I)
  have hRead := (ginibreHermitianCoordinateReadout k).hasFDerivAt.comp (0:V) hProd
  have hFn : (ginibreHermitianCoordinateReadout k ∘
      ((-Complex.I) • ((fun x ↦ E x-1)*Q))) = @ginibreExponentialCayley k := by
    funext x
    exact (ginibreExponentialCayley_apply x).symm
  rw [hFn] at hRead
  convert hRead using 1
  apply ContinuousLinearMap.ext
  intro x
  have hE₀ : E 0=1 := by simp [E]
  have hQ₀ : Q 0=(1/2:ℂ) • (1:M) := ginibreExp_plus_one_inv_zero
  change (1/2:ℝ) • x = ginibreHermitianCoordinateReadout k
    ((-Complex.I) • ((E 0-1)*fderiv ℝ Q 0 x+L x*Q 0))
  rw [hE₀,sub_self,Matrix.zero_mul,zero_add,hQ₀,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  rw [ginibreCoordinateImaginaryMatrix_apply,smul_smul]
  have hs : (-Complex.I)*(1/2:ℂ)*Complex.I=(1/2:ℝ) := by
    calc
      _ = (1/2:ℂ)*(-(Complex.I*Complex.I)) := by ring
      _ = _ := by simp [Complex.I_mul_I]
  rw [hs]
  change (1/2:ℝ) • x = ginibreHermitianCoordinateReadout k ((1/2:ℝ) • ginibreHermitianCoordinateMap k x)
  rw [map_smul,ginibreHermitianCoordinateReadout_leftInverse]

theorem eventually_ginibreExponentialCayley_odd :
    ∀ᶠ x : V in 𝓝 0, ginibreExponentialCayley (-x) = -ginibreExponentialCayley x := by
  let E (x : V) := (ginibreHermitianCoordinateExp x).val
  have h : ContinuousAt (fun x : V ↦ E x+1) 0 :=
    (contDiffAt_ginibreHermitianCoordinateExp_val 1).continuousAt.add continuousAt_const
  have hQ : ∀ᶠ x in 𝓝 (0:V), IsUnit ((E x+1).det) :=
    (h.eventually (Units.isOpen.mem_nhds isUnit_ginibreExp_plus_one_zero)).mono
      (fun x hx ↦ (Matrix.isUnit_iff_isUnit_det _).mp hx)
  filter_upwards [hQ] with x hx
  have he : E x*E (-x)=1 := by
    simp only [E,ginibreHermitianCoordinateExp_val,map_neg]
    rw [← ginibreMatrixExponential_add_of_commute (Commute.refl _).neg_right,
      add_neg_cancel,ginibreMatrixExponential,exp_zero]
  have he' : IsUnit (E (-x)).det :=
    isUnit_of_mul_isUnit_right (show IsUnit ((E x).det*(E (-x)).det) by
      rw [← Matrix.det_mul,he,Matrix.det_one]
      exact isUnit_one)
  have hh : (E x+1)*E (-x)=E (-x)+1 := by rw [Matrix.add_mul,he,Matrix.one_mul,add_comm]
  have hneg : IsUnit (E (-x)+1).det := by
    rw [← hh,Matrix.det_mul]
    exact hx.mul he'
  have hi : (E x+1)⁻¹*(E (-x)+1)=E (-x) := by
    rw [← hh,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hx,Matrix.one_mul]
  have hfrac : (E (-x)-1)*(E (-x)+1)⁻¹ = -((E x-1)*(E x+1)⁻¹) := by
    calc
      _ = ((-((E x-1)*(E x+1)⁻¹))*(E (-x)+1))*(E (-x)+1)⁻¹ := by
        congr 1
        rw [Matrix.neg_mul,Matrix.mul_assoc,hi,Matrix.sub_mul,he,Matrix.one_mul,neg_sub]
      _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hneg,Matrix.mul_one]
  rw [ginibreExponentialCayley_apply,ginibreExponentialCayley_apply]
  change ginibreHermitianCoordinateReadout k ((-Complex.I) • ((E (-x)-1)*(E (-x)+1)⁻¹)) =
    -ginibreHermitianCoordinateReadout k ((-Complex.I) • ((E x-1)*(E x+1)⁻¹))
  rw [hfrac,smul_neg,map_neg]

end NHBandPoisson
