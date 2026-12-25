module

public import NHBandPoisson.CrossoverPositiveDefectSiteCost
public import NHBandPoisson.CrossoverShearRegressionCoefficient
public import NHBandPoisson.GinibreFrameSpectralChart

/-! The positive site action controls the forward and inverse transfer
norms with exponential cost. Fixed powers can therefore be absorbed in
a linear-in-width coercive reserve. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem norm_and_norm_inv_le_of_log_spectrum {k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (hA : A.PosDef) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, |Real.log (hA.isHermitian.eigenvalues i)| ≤ r) :
    ‖A‖ ≤ Real.exp r ∧ ‖A⁻¹‖ ≤ Real.exp r := by
  let N := Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  constructor
  · calc
      ‖A‖ = ‖(A-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖A-1‖+1 := by simpa only [norm_one] using norm_add_le (A-1) (1:N)
      _ ≤ Real.exp r := by linarith only [norm_posDef_sub_one_le_of_log_eigenvalues A hA hr h]
  · let U := hA.isHermitian.eigenvectorUnitary
    let x := hA.isHermitian.eigenvalues
    let D := Matrix.diagonal (fun i => (x i:ℂ))
    let a := Real.exp (-r)
    have hx (i : Fin (k+1)) : a ≤ x i := by
      change Real.exp (-r) ≤ hA.isHermitian.eigenvalues i
      have hm := (abs_le.mp (h i)).1
      rw [← Real.exp_log (hA.eigenvalues_pos i)]
      exact Real.exp_le_exp.mpr hm
    have hD : (D-(a:ℂ) • 1).PosSemidef := by
      have he : D-(a:ℂ) • 1=Matrix.diagonal (fun i => ((x i-a:ℝ):ℂ)) := by
        ext i j
        by_cases hij : i=j
        · subst j
          simp [D,Matrix.sub_apply,Complex.ofReal_sub]
        · simp [D,Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
      rw [he]
      exact Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hx i),rfl⟩)
    have hA₀ : (a:ℂ) • (1:N) ≤ A := Matrix.le_iff.mpr (by
      have hEq : A-(a:ℂ) • 1=(U:N)*(D-(a:ℂ) • 1)*(U:N)ᴴ := by
        rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
          complexUnitary_mul_conjTranspose U]
        have hSpec : A = (U:N)*D*(U:N)ᴴ := hA.isHermitian.spectral_theorem
        rw [← hSpec]
      rw [hEq]
      exact hD.mul_mul_conjTranspose_same (U:N))
    have hm := norm_crossoverTerminalCovariance_inv_le A hA (show 0<a from Real.exp_pos _) hA₀
    simpa only [a,Real.exp_neg,inv_inv] using hm

theorem abs_log_eigenvalue_le_one_add_frameMassPairJensenGap_div (A : M) (hA : A.PosDef) (i : I) :
    |Real.log (hA.isHermitian.eigenvalues i)| ≤
      1+frameMassPairJensenGap A/schurScalarCoercivityConstant := by
  let x (j : I) := Real.log (hA.isHermitian.eigenvalues j)
  let c := schurScalarCoercivityConstant
  have hc := schurScalarCoercivityConstant_pos
  have hsum : min ((x i)^2) |x i| ≤ frameMassLogSpectralCost A hA :=
    Finset.single_le_sum (f := fun j => min ((x j)^2) |x j|)
      (fun j _ => le_min (sq_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  have hcost : frameMassLogSpectralCost A hA ≤ frameMassPairJensenGap A/c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact frameMassPairJensenGap_lower A hA
  have habs : |x i| ≤ 1+min ((x i)^2) |x i| := by
    by_cases hi : |x i| ≤ 1
    · exact hi.trans (le_add_of_nonneg_right (le_min (sq_nonneg _) (abs_nonneg _)))
    · have hsq : |x i| ≤ (x i)^2 := by
        rw [← sq_abs, pow_two]
        exact le_mul_of_one_le_right (abs_nonneg _) (le_of_not_ge hi)
      rw [min_eq_right hsq]
      linarith
  exact habs.trans (add_le_add_right (hsum.trans hcost) _)

theorem ginibreFrameTriangular_norms_le_exp_positiveDefectSiteCost {k : ℕ}
    (x : HermitianMatrixCoordinates (k+1)) :
    let K := Real.exp ((1+crossoverPositiveDefectSiteCost x/schurScalarCoercivityConstant)/2)
    ‖ginibreFrameTriangular x‖ ≤ K ∧ ‖(ginibreFrameTriangular x)⁻¹‖ ≤ K := by
  intro K
  let g := ginibreFrameTriangular x
  let A := crossoverFrameLeftGram x
  let r := 1+crossoverPositiveDefectSiteCost x/schurScalarCoercivityConstant
  have hA := posDef_crossoverFrameLeftGram x
  have hr : 0 ≤ r := by
    exact add_nonneg zero_le_one (div_nonneg (crossoverPositiveDefectSiteCost_nonneg x)
      schurScalarCoercivityConstant_pos.le)
  obtain ⟨hG,hI⟩ := norm_and_norm_inv_le_of_log_spectrum A hA hr
    (fun i => abs_log_eigenvalue_le_one_add_frameMassPairJensenGap_div A hA i)
  have he : (Real.exp (r/2))^2=Real.exp r := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hgn : ‖g‖^2 = ‖A‖ := by
    change ‖g‖^2 = ‖g*gᴴ‖
    rw [pow_two]
    exact CStarRing.norm_self_mul_star.symm
  have hgi : ‖g⁻¹‖^2 = ‖A⁻¹‖ := by
    change ‖g⁻¹‖^2 = ‖(g*gᴴ)⁻¹‖
    rw [Matrix.mul_inv_rev,← Matrix.conjTranspose_nonsing_inv,pow_two]
    exact CStarRing.norm_star_mul_self.symm
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp (hgn.trans_le (hG.trans_eq he.symm)),
    (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp (hgi.trans_le (hI.trans_eq he.symm))⟩

end NHBandPoisson
