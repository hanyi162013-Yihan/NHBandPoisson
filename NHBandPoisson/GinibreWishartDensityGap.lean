module

public import NHBandPoisson.GinibreCayleyMetricBounds
public import NHBandPoisson.SchurFlagTraceLogBound
public import NHBandPoisson.PeriodicPartitionLeafResidual

/-! The radial Wishart action has a strict gap away from the identity. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

def ginibreWishartScalarGap (t : ℝ) : ℝ :=
  min (-t - Real.log (1-t)) (t - Real.log (1+t))

theorem ginibreWishartScalarGap_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < ginibreWishartScalarGap t := by
  apply lt_min
  · have h := Real.log_lt_sub_one_of_pos (x := 1-t) (by linarith) (by linarith)
    linarith
  · have h := Real.log_lt_sub_one_of_pos (x := 1+t) (by positivity) (by linarith)
    linarith

theorem ginibreWishartScalarGap_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t < 1)
    (hxt : t ≤ |x-1|) : ginibreWishartScalarGap t ≤ x-1-Real.log x := by
  rcases le_abs.mp hxt with h | h
  · have hy : 0 < 1+t := by positivity
    have hxy : 0 ≤ x-(1+t) := by linarith
    have hq := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at hq
    have hRatio : x/(1+t)-1 ≤ x-(1+t) := by
      have hEq : x/(1+t)-1 = (x-(1+t))/(1+t) := by field_simp
      rw [hEq]
      exact div_le_self hxy (by linarith)
    exact (min_le_right _ _).trans (by linarith)
  · have hy : 0 < 1-t := by linarith
    have hxy : x-(1-t) ≤ 0 := by linarith
    have hq := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at hq
    have hRatio : x/(1-t)-1 ≤ x-(1-t) := by
      have hEq : x/(1-t)-1 = (x-(1-t))/(1-t) := by field_simp
      rw [hEq]
      apply (div_le_iff₀ hy).mpr
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hxy ht.le]
    exact (min_le_left _ _).trans (by linarith)

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

private theorem norm_sub_one_le_of_eigenvalue_deviation (A : M) (hA : A.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (hr : ∀ i, |hA.eigenvalues i-1| ≤ t) :
    ‖A-(1:M)‖ ≤ (k:ℝ)^2*t := by
  let U : ComplexUnitary F := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i ↦ ((hA.eigenvalues i-1:ℝ):ℂ))
  let V := Unitary.conjStarAlgAut ℂ M U
  have hEq : A-(1:M) = V D := by
    have hA' : A = V (Matrix.diagonal (fun i ↦ (hA.eigenvalues i:ℂ))) := hA.spectral_theorem
    rw [hA',← map_one V,← map_sub]
    congr 1
    ext i j
    by_cases hij : i=j
    · subst j
      simp [D]
    · simp [D,hij]
  have hD : ‖D‖ ≤ t := by
    rw [Matrix.norm_diagonal]
    exact (pi_norm_le_iff_of_nonneg ht).mpr (fun i ↦ by
      change ‖((hA.eigenvalues i-1:ℝ):ℂ)‖ ≤ t
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact hr i)
  have hU : ‖U.val‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one U)
  have hU' : ‖U.valᴴ‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
    rw [Matrix.conjTranspose_apply,norm_star]
    exact norm_complexUnitary_entry_le_one U j i
  rw [hEq]
  change ‖U.val*D*U.valᴴ‖ ≤ _
  calc
    _ ≤ (k:ℝ)*‖U.val*D‖*‖U.valᴴ‖ := norm_mul_matrix_entrywise_le _ _
    _ ≤ (k:ℝ)*((k:ℝ)*‖U.val‖*‖D‖)*‖U.valᴴ‖ := by
      gcongr
      exact norm_mul_matrix_entrywise_le _ _
    _ ≤ (k:ℝ)*((k:ℝ)*1*t)*1 := by gcongr
    _ = _ := by ring

theorem abs_eigenvalue_sub_one_le_entrywise (A : M) (hA : A.IsHermitian) (i : F) :
    |hA.eigenvalues i-1| ≤ (k:ℝ)*‖A-(1:M)‖ := by
  let v : F → ℂ := ⇑(hA.eigenvectorBasis i)
  let r := hA.eigenvalues i
  let B := A-(1:M)
  have hv : v ≠ 0 := by
    intro h
    apply hA.eigenvectorBasis.orthonormal.ne_zero i
    exact (WithLp.ofLp_eq_zero 2).mp h
  have hEq : B *ᵥ v = (((r-1:ℝ):ℂ) • v) := by
    rw [show B = A-(1:M) from rfl,Matrix.sub_mulVec,Matrix.one_mulVec,
      show A *ᵥ v = r • v from hA.mulVec_eigenvectorBasis i]
    ext j
    simp only [Pi.sub_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_sub,
      Complex.ofReal_one,sub_mul,one_mul]
  have hBound : ‖B *ᵥ v‖ ≤ (k:ℝ)*(‖B‖*‖v‖) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simpa only [Fintype.card_fin] using norm_mulVec_le_of_entry_bounds B v
      (fun p q ↦ Matrix.norm_entry_le_entrywise_sup_norm B) (norm_le_pi_norm v) j
  rw [hEq,norm_smul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc] at hBound
  exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hv)).mp hBound

theorem posDef_of_entrywise_near_one (A : M) (hA : A.IsHermitian)
    (hNear : (k:ℝ)*‖A-(1:M)‖ < 1) : A.PosDef := by
  apply hA.posDef_iff_eigenvalues_pos.mpr
  intro i
  have h := (abs_eigenvalue_sub_one_le_entrywise A hA i).trans_lt hNear
  linarith only [(abs_lt.mp h).1]

private theorem wishart_trace_sub_log_eq_sum (A : M) (hA : A.PosDef) :
    A.trace.re-Real.log A.det.re-(k:ℝ) =
      ∑ i, (hA.isHermitian.eigenvalues i-1-Real.log (hA.isHermitian.eigenvalues i)) := by
  let r := hA.isHermitian.eigenvalues
  have hDet : A.det.re = ∏ i, r i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    change (∏ i, (r i : ℂ)).re = _
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  have hTrace : A.trace.re = ∑ i, r i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    change (∑ i, (r i : ℂ)).re = _
    rw [← Complex.ofReal_sum,Complex.ofReal_re]
  change _ = ∑ i, (r i-1-Real.log (r i))
  rw [hDet,hTrace,Real.log_prod (fun i _ ↦ (hA.eigenvalues_pos i).ne')]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring

/-- Entrywise separation from the identity forces an explicit gap in the radial action. -/
theorem ginibreWishartScalarGap_le_trace_sub_log (A : M) (hA : A.PosDef)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (hFar : (k:ℝ)^2*t < ‖A-(1:M)‖) :
    ginibreWishartScalarGap t ≤ A.trace.re-Real.log A.det.re-(k:ℝ) := by
  let r := hA.isHermitian.eigenvalues
  have hFar' : ∃ i, t < |r i-1| := by
    by_contra! he
    exact (not_le_of_gt hFar) (norm_sub_one_le_of_eigenvalue_deviation A hA.isHermitian ht.le he)
  obtain ⟨i,hi⟩ := hFar'
  rw [wishart_trace_sub_log_eq_sum A hA]
  exact (ginibreWishartScalarGap_le (hA.eigenvalues_pos i) ht ht' hi.le).trans
    (Finset.single_le_sum
      (fun j _ ↦ sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hA.eigenvalues_pos j)))
      (Finset.mem_univ i))

end NHBandPoisson
