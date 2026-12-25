module

public import NHBandPoisson.PoissonDirectionFrame
public import NHBandPoisson.ProductGaussianSlices
public import NHBandPoisson.RankOneDetAdjugate

/-! A projective chart for the null line of a shifted rectangular Gaussian
array. The signed cofactor formula works even when the deleted square minor
is singular. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped ComplexConjugate NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}


def directionPoint (p : J) (x : RowOffPin p → ℂ) := insertPinnedRow p (x,1)

omit [Fintype J] in
@[simp] theorem directionPoint_pin (p : J) (x : RowOffPin p → ℂ) :
    directionPoint p x p = 1 := by simp [directionPoint,insertPinnedRow]

omit [Fintype J] in
@[simp] theorem directionPoint_free (x : RowOffPin p → ℂ) (j : RowOffPin p) :
    directionPoint p x j.val = x j := by simp [directionPoint,insertPinnedRow,j.property]

omit [Fintype J] in
theorem continuous_directionPoint (p : J) : Continuous (directionPoint p) :=
  (continuous_insertPinnedRow p).comp (continuous_id.prodMk continuous_const)

theorem direction_split_sum (p : J) {R : Type*} [AddCommMonoid R] (f : J → R) :
    (∑ j,f j)=f p+∑ j : RowOffPin p,f j.val := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),add_comm]
  congr 1
  have hm : Finset.univ.erase p = Finset.univ.filter (fun j ↦ j ≠ p) := by ext j; simp
  rw [hm]
  simpa using (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun j ↦ j≠p) f).symm

theorem directionTotal_point (x : RowOffPin p → ℂ) :
    directionTotal (directionPoint p x) = 1 + directionTotal x := by
  unfold directionTotal
  rw [direction_split_sum p]
  simp

abbrev DirectionArray (p : J) := Matrix (RowOffPin p) J ℂ

def directionMinor (T : DirectionArray p) : Matrix (RowOffPin p) (RowOffPin p) ℂ :=
  T.submatrix id Subtype.val

theorem direction_mul_point (T : DirectionArray p) (x : RowOffPin p → ℂ) :
    T *ᵥ directionPoint p x = T.col p + directionMinor T *ᵥ x := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply]
  rw [direction_split_sum p]
  simp [directionMinor,Matrix.col]

def directionCofactor (T : DirectionArray p) : J → ℂ :=
  let K := directionMinor T
  insertPinnedRow p (fun j ↦ -conj ((K.adjugate *ᵥ T.col p) j),conj K.det)

theorem direction_cofactor_point (T : DirectionArray p) (x : RowOffPin p → ℂ) :
    conj (gaussianRowAction (directionCofactor T) (directionPoint p x)) =
      (directionMinor T).det - star x ⬝ᵥ ((directionMinor T).adjugate *ᵥ T.col p) := by
  let K := directionMinor T
  have he (j : RowOffPin p) : directionCofactor T j.val =
      -conj ((K.adjugate *ᵥ T.col p) j) := by
    simp [K,directionCofactor,insertPinnedRow,j.property]
  have hp : directionCofactor T p = conj K.det := by
    simp [K,directionCofactor,insertPinnedRow]
  rw [gaussianRowAction,direction_split_sum p]
  simp only [hp,he,directionPoint_pin,directionPoint_free,mul_one,map_add,map_sum,
    map_mul,map_neg,starRingEnd_self_apply,neg_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg,dotProduct,Pi.star_apply]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

def directionTangent (T : DirectionArray p) (x : RowOffPin p → ℂ) :=
  directionMinor T + Matrix.vecMulVec (-(T *ᵥ directionPoint p x))
    (((directionTotal (directionPoint p x) : ℂ)⁻¹) • star x)

theorem directionTangent_det (T : DirectionArray p) (x : RowOffPin p → ℂ) :
    (directionTangent T x).det =
      conj (gaussianRowAction (directionCofactor T) (directionPoint p x)) /
        directionTotal (directionPoint p x) := by
  have hd : star x ⬝ᵥ x = (directionTotal x : ℂ) := by
    rw [dotProduct_comm]
    exact sum_mul_conj_eq_norm_sq x
  rw [directionTangent,det_add_vecMulVec_eq_adjugate,direction_mul_point,Matrix.mulVec_neg,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    smul_dotProduct,dotProduct_neg,dotProduct_add,dotProduct_smul,hd,smul_eq_mul,smul_eq_mul,
    direction_cofactor_point,directionTotal_point,Complex.ofReal_add,Complex.ofReal_one]
  have hn : 1 + (directionTotal x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.ofReal_ne_zero]
    unfold directionTotal
    positivity
  field_simp
  ring

theorem directionTangent_mass (T : DirectionArray p) (x : RowOffPin p → ℂ) :
    ‖(directionTangent T x).det‖^2 =
      directionChartMass x * directionLinear (directionCofactor T) (directionPoint p x) := by
  rw [directionTangent_det,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    directionLinear,directionTotal_point,div_pow,sq_abs]
  unfold directionChartMass directionTotal
  simp only [div_eq_mul_inv,← inv_pow]
  ring

end NHBandPoisson

