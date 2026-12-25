module

public import NHBandPoisson.CrossoverSourcePositiveDefectActionReadout

/-! The determinant-scalar correction sees only regular log-diagonal
coordinates and hence has an explicit bound linear in the ring length. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

theorem log_det_re_crossoverFrameLeftGram_eq_diagonal_sum {k : ℕ} (x : X[k+1]) :
    Real.log (crossoverFrameLeftGram x).det.re = ∑ i, x.1 i := by
  have h : (ginibreFrameTriangular x).det = ((Real.exp ((∑ i, x.1 i)/2)):ℂ) := by
    rw [Matrix.det_of_isLowerTriangular _ (ginibreFrameTriangular_lower _)]
    simp only [ginibreFrameTriangular_diag,← Complex.ofReal_prod,← Real.exp_sum,← Finset.sum_div]
  unfold crossoverFrameLeftGram
  rw [Matrix.det_mul,Matrix.det_conjTranspose,h,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.ofReal_re,← Real.exp_add,Real.log_exp]
  ring

theorem abs_crossoverSourcePositive_tapered_volume_readout_le {k l : ℕ} (u : U[k+1,l])
    (D : Finset (Fin (l+1))) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0≤ε)
    (hGood : ∀ i ∉ D, ∀ p, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField u i) p|≤ε) :
    let e := finRotate (l+1)
    let H := crossoverSourcePositivePhysicalUnits u
    let w := crossoverSourcePositiveDefectTaper e D m
    let v := crossoverSourcePositiveLocalVolume e H
    |(∑ i, w i*((k+1:ℝ)-v i))-((l+1:ℝ)*(k+1:ℝ))| ≤ (l+1:ℝ)*(k+1:ℝ)*(2+2*ε/3) := by
  intro e H w v
  let f := ginibreFrameClosedTangentField u
  let d := (k+1:ℝ)
  have hD : 0≤d := by unfold d; positivity
  have hVol (i : Fin (l+1)) (hi : 0<w i) : |v i|≤ 2*d*ε/3 := by
    have hI : i ∉ D := notMem_of_crossoverSourcePositiveDefectTaper_positive e D m i (.inl hi)
    have hP : e.symm i ∉ D := notMem_of_crossoverSourcePositiveDefectTaper_positive e D m (e.symm i)
      (.inr (by simpa only [e.apply_symm_apply] using hi))
    have hG (j : Fin (l+1)) (hj : j ∉ D) : |Real.log (crossoverFrameLeftGram (f j)).det.re|≤d*ε := by
      rw [log_det_re_crossoverFrameLeftGram_eq_diagonal_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by
        refine (Finset.sum_le_sum (g := fun _ ↦ ε) fun β _ ↦ hGood j hj (.inl β)).trans_eq ?_
        simp [d,nsmul_eq_mul])
    have hv : v i=(Real.log (crossoverFrameLeftGram (f i)).det.re-
        Real.log (crossoverFrameLeftGram (f (e.symm i))).det.re)/3 :=
      crossoverSourcePositiveLocalVolume_eq_pairLogDet u i
    rw [hv,abs_div,abs_of_nonneg (by norm_num : 0≤(3:ℝ))]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      ((add_le_add (hG i hI) (hG _ hP)).trans_eq (by ring))) (by norm_num)
  have hBound (i : Fin (l+1)) : |w i*(d-v i)| ≤ d+2*d*ε/3 := by
    have hw : w i ∈ Set.Icc 0 1 := crossoverSourcePositiveDefectTaper_mem_Icc e D hm i
    by_cases hi : w i=0
    · rw [hi,zero_mul,abs_zero]
      positivity
    · rw [abs_mul,abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans
        ((abs_sub _ _).trans (by rw [abs_of_nonneg hD]; exact add_le_add le_rfl (hVol i (lt_of_le_of_ne hw.1 (Ne.symm hi)))))
  calc
    _ ≤ |∑ i, w i*(d-v i)|+|((l+1:ℝ)*d)| := abs_sub _ _
    _ ≤ (∑ _i : Fin (l+1), (d+2*d*ε/3))+|((l+1:ℝ)*d)| :=
      add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hBound i)) le_rfl
    _ = _ := by
      rw [abs_of_nonneg (by positivity)]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_one,d]
      ring

end NHBandPoisson
