module

public import NHBandPoisson.ComplexUnitaryHaar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Instances.Matrix

/-! The cubic exponential expansion, with a fourth-order norm remainder. -/

@[expose] public noncomputable section

open NormedSpace Matrix
open scoped BigOperators NNReal Matrix.Norms.Operator

namespace NHBandPoisson

theorem norm_ginibreExp_sub_cubic_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (X : 𝔸) (hX : ‖X‖ ≤ 1) :
    ‖exp X-(1+X+(1/2:ℝ) • X^2+(1/6:ℝ) • X^3)‖ ≤ Real.exp 1*‖X‖^4 := by
  let u (n : ℕ) := ((n.factorial:ℝ)⁻¹) • X^n
  let e (n : ℕ) := (n.factorial:ℝ)⁻¹
  have hu : Summable u := expSeries_summable' X
  have huN : Summable (fun n ↦ ‖u n‖) := norm_expSeries_summable' X
  have hTail : Summable (fun n ↦ ‖u (n+4)‖) := (summable_nat_add_iff 4).mpr huN
  have he : HasSum e (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [e,one_pow,smul_eq_mul,mul_one] using exp_series_hasSum_exp' (𝕂:=ℝ) (1:ℝ)
  have hCubic : (∑ n ∈ Finset.range 4, u n) = 1+X+(1/2:ℝ) • X^2+(1/6:ℝ) • X^3 := by
    simp [Finset.sum_range_succ,u,Nat.factorial,one_div]
  have hExp : exp X-(1+X+(1/2:ℝ) • X^2+(1/6:ℝ) • X^3) = ∑' n, u (n+4) := by
    rw [← hCubic,← (exp_series_hasSum_exp' (𝕂:=ℝ) X).tsum_eq]
    change (∑' n, u n)-(∑ n ∈ Finset.range 4, u n) = _
    rw [← hu.sum_add_tsum_nat_add 4,add_sub_cancel_left]
  rw [hExp]
  refine (norm_tsum_le_tsum_norm hTail).trans ?_
  have hm (n : ℕ) : ‖u (n+4)‖ ≤ ‖X‖^4*e n := by
    have hFac : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hFac' : (n.factorial:ℝ) ≤ ((n+4).factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ n+4)
    have hInv : ((n+4).factorial:ℝ)⁻¹ ≤ (n.factorial:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hFac hFac'
    have hP : ‖X‖^(n+4) ≤ ‖X‖^4 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hX)
    unfold u e
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ((n+4).factorial:ℝ)⁻¹*‖X‖^(n+4) := by gcongr; exact norm_pow_le _ _
      _ ≤ (n.factorial:ℝ)⁻¹*‖X‖^4 := mul_le_mul hInv hP (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have h := hTail.tsum_le_tsum hm (he.summable.mul_left (‖X‖^4))
  rw [tsum_mul_left,he.tsum_eq,mul_comm] at h
  exact h

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

def ginibreMatrixOperatorNorm (X : M) : ℝ := ‖X‖

theorem ginibreMatrixOperatorNorm_eq (X : M) :
    ginibreMatrixOperatorNorm X = (Finset.univ.sup fun i : F ↦
      ∑ j : F, ‖X i j‖₊ : ℝ≥0) := by
  rw [ginibreMatrixOperatorNorm,Matrix.linfty_opNorm_def]

theorem norm_entry_le_ginibreMatrixOperatorNorm (X : M) (i j : F) :
    ‖X i j‖ ≤ ginibreMatrixOperatorNorm X := by
  rw [ginibreMatrixOperatorNorm_eq]
  have h : ‖X i j‖₊ ≤ ∑ r : F, ‖X i r‖₊ :=
    Finset.single_le_sum (f := fun r : F ↦ ‖X i r‖₊) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  exact_mod_cast h.trans (Finset.le_sup (f := fun i : F ↦ ∑ j : F, ‖X i j‖₊) (Finset.mem_univ i))

theorem ginibreMatrixOperatorNorm_conjTranspose_le (X : M) :
    ginibreMatrixOperatorNorm Xᴴ ≤ (k:ℝ)*ginibreMatrixOperatorNorm X := by
  rw [ginibreMatrixOperatorNorm_eq]
  have h : (Finset.univ.sup fun i : F ↦ ∑ j : F, ‖Xᴴ i j‖₊) ≤ (k:ℝ≥0)*‖X‖₊ := by
    apply Finset.sup_le
    intro i _
    calc
      _ ≤ ∑ _j : F, ‖X‖₊ := Finset.sum_le_sum fun j _ ↦ by
        rw [Matrix.conjTranspose_apply,nnnorm_star]
        exact_mod_cast norm_entry_le_ginibreMatrixOperatorNorm X j i
      _ = _ := by simp [nsmul_eq_mul]
  exact_mod_cast h

def ginibreMatrixExponential (X : M) : M := exp X

theorem ginibreMatrixExponential_cubic_bound (hk : 0 < k) (X : M) (hX : ginibreMatrixOperatorNorm X≤1) :
    ginibreMatrixOperatorNorm (ginibreMatrixExponential X-
      (1+X+(1/2:ℝ) • X^2+(1/6:ℝ) • X^3)) ≤ Real.exp 1*ginibreMatrixOperatorNorm X^4 := by
  let _ : Nonempty F := ⟨⟨0,hk⟩⟩
  exact norm_ginibreExp_sub_cubic_le X hX

def ginibreHermitianExponential (X : M) (hX : X.IsHermitian) : ComplexUnitary F := by
  have hLip : LipschitzWith (k:ℝ≥0) (star : M → M) :=
    LipschitzWith.of_dist_le_mul fun A B ↦ by
      simp only [dist_eq_norm,← star_sub,NNReal.coe_natCast]
      exact ginibreMatrixOperatorNorm_conjTranspose_le (A-B)
  have hx : (Complex.I • X : M) ∈ skewAdjoint M := by
    rw [skewAdjoint.mem_iff]
    change (Complex.I • X)ᴴ = -(Complex.I • X)
    rw [Matrix.conjTranspose_smul,hX.eq,Complex.star_def,Complex.conj_I,neg_smul]
  exact ⟨ginibreMatrixExponential (Complex.I • X),
    @exp_mem_unitary_of_mem_skewAdjoint M _ _ _ _ ⟨hLip.continuous⟩ _ hx⟩

end NHBandPoisson
