module

public import NHBandPoisson.PoissonDirectionAverage
public import NHBandPoisson.MatrixSquareMassProducts

/-! The clipped projective moment from Section 6.2 for a general rectangular
test matrix and an arbitrary cofactor vector in the energy eigenbasis. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W m : ℕ}


variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

theorem direction_sum_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : I → ℝ) (F : I → Ω → ℝ) (hp : ∀ i, 0≤p i)
    (hF : ∀ i, Measurable (F i)) (hF' : ∀ i v,0≤F i v) (Z : ℝ≥0∞)
    (h : ∀ i, (∫⁻ v, ENNReal.ofReal (F i v) ∂μ) ≤ Z) :
    (∫⁻ v, ENNReal.ofReal (∑ i,p i*F i v) ∂μ) ≤ ENNReal.ofReal (∑ i,p i)*Z := by
  have he (v : Ω) : ENNReal.ofReal (∑ i,p i*F i v) =
      ∑ i, ENNReal.ofReal (p i)*ENNReal.ofReal (F i v) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hp i) (hF' i v))]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hp i)
  simp_rw [he]
  rw [lintegral_finsetSum (f:=fun i v ↦ ENNReal.ofReal (p i)*ENNReal.ofReal (F i v))
    _ (fun i _ ↦ measurable_const.mul (ENNReal.measurable_ofReal.comp (hF i))),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [lintegral_const_mul _ (show Measurable (fun x ↦ ENNReal.ofReal (F i x)) from ENNReal.measurable_ofReal.comp (hF i))]
  exact mul_le_mul_of_nonneg_left (h i) bot_le

theorem direction_linear_moment {c : ℝ} (hc : 0<c) (hc' : c≤1)
    (b : J → ℝ) (hb : ∀ j,0≤b j) (a d : J → ℂ) (hw : W≤Fintype.card J+1) :
    (∫⁻ v, ENNReal.ofReal (directionClip W c b v*(directionLinear a v*directionLinear d v))
      ∂directionGaussian J) ≤ ENNReal.ofReal (directionTotal a) *
      (ENNReal.ofReal (3*directionBound c) * ∫⁻ v,
        ENNReal.ofReal (directionTilt W b v*directionLinear d v) ∂directionGaussian J) := by
  let F (i : J) (v : J → ℂ) := directionClip W c b v*(directionShare v i*directionDiagonal d v)
  have hFm (i : J) : Measurable (F i) := by unfold F; fun_prop
  have hFp (i : J) (v : J → ℂ) : 0≤F i v :=
    mul_nonneg (directionClip_nonneg _ _ _ _)
      (mul_nonneg (by unfold directionShare directionTotal; positivity) (directionDiagonal_nonneg _ _))
  let Z := ∫⁻ v, ENNReal.ofReal (directionTilt W b v*directionLinear d v) ∂directionGaussian J
  have hF (i : J) : (∫⁻ v, ENNReal.ofReal (F i v) ∂directionGaussian J) ≤
      ENNReal.ofReal (directionBound c)*Z := by
    have h := directionGaussian_coordinate hc hc' b (fun j ↦ ‖d j‖^2) hb
      (fun _ ↦ sq_nonneg _) hw i
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (direction_diagonal_mass b d) bot_le))
    refine le_of_eq (lintegral_congr fun v ↦ ?_)
    dsimp only [F,directionClip,directionDiagonal]
    split
    · congr 1
      ring
    · simp
  have hSum (v : J → ℂ) :
      directionClip W c b v*(3*directionDiagonal a v*directionDiagonal d v) =
        3*∑ i,‖a i‖^2*F i v := by
    have h : directionDiagonal a v = ∑ i,‖a i‖^2*directionShare v i := by
      simp only [directionDiagonal,directionShare,directionAverage,← mul_div_assoc,← Finset.sum_div]
    rw [h]
    simp only [F,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hG := direction_sum_bound (directionGaussian J) (fun i ↦ ‖a i‖^2) F
    (fun _ ↦ sq_nonneg _) hFm hFp _ hF
  refine (direction_clipped_diagonal b a d c).trans ?_
  simp_rw [hSum,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  have hM : Measurable (fun v ↦ ENNReal.ofReal (∑ i,‖a i‖^2*F i v)) := by
    fun_prop
  rw [lintegral_const_mul _ hM,mul_assoc (ENNReal.ofReal 3),
    mul_left_comm (ENNReal.ofReal (directionTotal a))]
  exact mul_le_mul_of_nonneg_left hG bot_le

def directionMatrix (A : Matrix I J ℂ) (v : J → ℂ) :=
  directionTotal (A *ᵥ v) / directionTotal v

omit [DecidableEq J] in
theorem directionMatrix_eq (A : Matrix I J ℂ) (v : J → ℂ) :
    directionMatrix A v=∑ i,directionLinear (A i) v := by
  unfold directionMatrix directionLinear
  rw [← Finset.sum_div]
  rfl

theorem direction_matrix_moment {c : ℝ} (hc : 0<c) (hc' : c≤1)
    (b : J → ℝ) (hb : ∀ j,0≤b j) (A : Matrix I J ℂ) (d : J → ℂ)
    (hw : W≤Fintype.card J+1) :
    (∫⁻ v, ENNReal.ofReal (directionClip W c b v*(directionMatrix A v*directionLinear d v))
      ∂directionGaussian J) ≤ ENNReal.ofReal (matrixSquareMass A) *
      (ENNReal.ofReal (3*directionBound c) * ∫⁻ v,
        ENNReal.ofReal (directionTilt W b v*directionLinear d v) ∂directionGaussian J) := by
  let F (i : I) (v : J → ℂ) := directionClip W c b v*(directionLinear (A i) v*directionLinear d v)
  have h (v) : ENNReal.ofReal (directionClip W c b v*(directionMatrix A v*directionLinear d v)) =
      ∑ i, ENNReal.ofReal (F i v) := by
    rw [directionMatrix_eq,Finset.sum_mul,Finset.mul_sum]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (directionClip_nonneg _ _ _ _)
      (mul_nonneg (directionLinear_nonneg _ _) (directionLinear_nonneg _ _))
  have hFm (i : I) : Measurable (fun v ↦ ENNReal.ofReal (F i v)) := by unfold F; fun_prop
  have hA : matrixSquareMass A=∑ i,directionTotal (A i) := Finset.sum_comm
  simp_rw [h]
  rw [lintegral_finsetSum _ (fun i _ ↦ hFm i),hA,ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ by unfold directionTotal; positivity),Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ direction_linear_moment hc hc' b hb (A i) d hw

end NHBandPoisson

