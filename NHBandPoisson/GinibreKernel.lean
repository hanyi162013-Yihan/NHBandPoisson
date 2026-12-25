module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix

/-! The infinite Ginibre kernel in the usual scaling (intensity `1 / π`). -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology BigOperators ComplexOrder ComplexConjugate

namespace NHBandPoisson

def ginibreGaussianWeight (z : ℂ) : ℝ :=
  Real.exp (-‖z‖ ^ 2 / 2) / Real.sqrt Real.pi

def ginibreKernel (z w : ℂ) : ℂ :=
  (ginibreGaussianWeight z : ℂ) * (ginibreGaussianWeight w : ℂ) * Complex.exp (z * conj w)

theorem ginibreKernel_eq_exp (z w : ℂ) :
    ginibreKernel z w =
      Complex.exp (z * conj w - (((‖z‖^2 + ‖w‖^2)/2 : ℝ) : ℂ)) / (Real.pi : ℂ) := by
  have hπ : (Real.sqrt Real.pi : ℂ)^2 = (Real.pi : ℂ) := by
    norm_cast
    exact Real.sq_sqrt Real.pi_pos.le
  rw [ginibreKernel,ginibreGaussianWeight,ginibreGaussianWeight,Complex.ofReal_div,Complex.ofReal_div,
    div_mul_div_comm,div_mul_eq_mul_div,← pow_two,hπ,← Complex.ofReal_mul,← Real.exp_add,
    Complex.ofReal_exp,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem ginibreKernel_diagonal (z : ℂ) : ginibreKernel z z = (Real.pi : ℂ)⁻¹ := by
  rw [ginibreKernel_eq_exp,Complex.mul_conj',← Complex.ofReal_pow,
    show ((‖z‖^2+‖z‖^2)/2 : ℝ) = ‖z‖^2 by ring,sub_self,Complex.exp_zero,one_div]

theorem ginibreKernel_conj (z w : ℂ) : conj (ginibreKernel z w) = ginibreKernel w z := by
  simp only [ginibreKernel,map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_conj]
  rw [mul_comm (conj z) w,mul_comm (ginibreGaussianWeight z : ℂ) _]

theorem continuous_ginibreKernel : Continuous (fun p : ℂ × ℂ ↦ ginibreKernel p.1 p.2) := by
  have hWeight : Continuous ginibreGaussianWeight :=
    (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)).div_const _
  exact (((Complex.continuous_ofReal.comp hWeight).comp continuous_fst).mul
    ((Complex.continuous_ofReal.comp hWeight).comp continuous_snd)).mul
      (Complex.continuous_exp.comp (continuous_fst.mul (continuous_star.comp continuous_snd)))

def ginibreFeature (j : ℕ) (z : ℂ) : ℂ :=
  ((ginibreGaussianWeight z / Real.sqrt (j.factorial : ℝ) : ℝ) : ℂ) * z ^ j

theorem hasSum_ginibreFeature (z w : ℂ) :
    HasSum (fun j ↦ ginibreFeature j z * conj (ginibreFeature j w)) (ginibreKernel z w) := by
  rw [ginibreKernel,Complex.exp_eq_exp_ℂ]
  refine ((NormedSpace.expSeries_div_hasSum_exp (z * conj w)).mul_left
    ((ginibreGaussianWeight z : ℂ) * (ginibreGaussianWeight w : ℂ))).congr_fun ?_
  intro j
  have hFac : (Real.sqrt (j.factorial : ℝ) : ℂ)^2 = (j.factorial : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  simp only [ginibreFeature,map_mul,map_pow,Complex.conj_ofReal]
  push_cast [mul_pow]
  calc
    _ = (ginibreGaussianWeight z : ℂ) * (ginibreGaussianWeight w : ℂ) *
        (z^j * conj w^j / ((Real.sqrt (j.factorial : ℝ) : ℂ)^2)) := by
      simp only [pow_two,← div_mul_div_comm]
      ring
    _ = _ := by rw [hFac]

def ginibreKernelMatrix {ι : Type*} (u : ι → ℂ) : Matrix ι ι ℂ :=
  .of fun i j ↦ ginibreKernel (u i) (u j)

def ginibreFeatureMatrix {ι : Type*} (u : ι → ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  ∑ j ∈ Finset.range n, vecMulVec (ginibreFeature j ∘ u) (star (ginibreFeature j ∘ u))

theorem tendsto_ginibreFeatureMatrix {ι : Type*} (u : ι → ℂ) :
    Tendsto (ginibreFeatureMatrix u) atTop (𝓝 (ginibreKernelMatrix u)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [ginibreFeatureMatrix,ginibreKernelMatrix,Matrix.sum_apply,Matrix.of_apply,
    vecMulVec_apply,Function.comp_apply,Pi.star_apply,Complex.star_def] using
    (hasSum_ginibreFeature (u i) (u j)).tendsto_sum_nat

theorem ginibreKernelMatrix_isHermitian {ι : Type*} (u : ι → ℂ) :
    (ginibreKernelMatrix u).IsHermitian := by
  ext i j
  exact ginibreKernel_conj (u j) (u i)

theorem ginibreKernelMatrix_posSemidef {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (ginibreKernelMatrix u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ginibreKernelMatrix_isHermitian u)
  intro x
  have hPSD (n : ℕ) : (ginibreFeatureMatrix u n).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_vecMulVec_self_star (ginibreFeature j ∘ u)
  have hQ : Continuous (fun M : Matrix ι ι ℂ ↦ star x ⬝ᵥ (M *ᵥ x)) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hT := (hQ.tendsto _).comp (tendsto_ginibreFeatureMatrix u)
  apply Complex.nonneg_iff.mpr
  constructor
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hT)
      (Eventually.of_forall fun n ↦ (Complex.nonneg_iff.mp ((hPSD n).dotProduct_mulVec_nonneg x)).1)
  · exact (tendsto_nhds_unique (tendsto_const_nhds (x := (0:ℝ)))
      (((Complex.continuous_im.tendsto _).comp hT).congr fun n ↦
        (Complex.nonneg_iff.mp ((hPSD n).dotProduct_mulVec_nonneg x)).2.symm))

/-- The real factorial density predicted by the infinite Ginibre kernel. -/
def ginibreFactorialDensity {k : ℕ} (u : Fin k → ℂ) : ℝ :=
  (ginibreKernelMatrix u).det.re

theorem ginibreFactorialDensity_nonneg {k : ℕ} (u : Fin k → ℂ) :
    0 ≤ ginibreFactorialDensity u :=
  (Complex.nonneg_iff.mp (ginibreKernelMatrix_posSemidef u).det_nonneg).1

end NHBandPoisson
