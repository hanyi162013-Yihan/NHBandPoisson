module

public import NHBandPoisson.OpenKernelNormalizedLocal
public import NHBandPoisson.DeterminantForcedCoordinates

/-! Separate normalized row noise from the deterministic coordinate
means and the distinguished rank-one amplitude mean. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def kernelNormalizedRowCoefficients (a d : Fin W) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) : Matrix (Site W (n+1)) (OpenKernelActive r) ℂ :=
  Matrix.of fun c j ↦ openPathSelectColumn a μ r c (fun b ↦
    kernelCofactorRowCoeff (alignedVector a μ) (Fin.last n,d) r b j)

noncomputable def kernelNormalizedCenteredMoment (a d : Fin W) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) : BandMatrix W (n+1) :=
  let C := kernelNormalizedRowCoefficients a d μ r
  entryVariance W • (C * Cᴴ)

noncomputable def kernelNormalizedRowMean (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) : BandVector W (n+1) :=
  fun c ↦ openPathSelectColumn a μ r c (kernelCofactorRowMean z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r)

theorem kernelNormalizedCenteredMoment_posSemidef (a d : Fin W) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) : (kernelNormalizedCenteredMoment a d μ r).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose _).smul (entryVariance_nonneg W)

theorem kernelNormalizedRowSecondMoment_eq_centered_add_mean (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r : Site W (n+1)) :
    kernelNormalizedRowSecondMoment a d z μ r = kernelNormalizedCenteredMoment a d μ r +
      Matrix.vecMulVec (kernelNormalizedRowMean a d z μ r) (star (kernelNormalizedRowMean a d z μ r)) := by
  ext c e
  simp only [kernelNormalizedRowSecondMoment,kernelNormalizedCenteredMoment,kernelNormalizedRowCoefficients,
    kernelNormalizedRowMean,openPathSelectColumn,Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Complex.real_smul, Matrix.of_apply,Pi.star_apply,
    Complex.star_def]
  cases hc : openPathColumnSource a μ r c with
  | none => simp
  | some p =>
    rcases p with ⟨j,s⟩
    cases he : openPathColumnSource a μ r e with
    | none => simp
    | some q =>
      rcases q with ⟨l,t⟩
      let C (b : Site W (n+1)) (h : OpenKernelActive r) :=
        kernelCofactorRowCoeff (alignedVector a μ) (Fin.last n,d) r b h
      let m := kernelCofactorRowMean z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r
      have hS : (∑ h, ((s : ℂ)*C j h)*conj ((t : ℂ)*C l h)) =
          ((s : ℂ)*(t : ℂ)) * ∑ h, C j h * conj (C l h) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [map_mul,Complex.conj_ofReal]
        ring
      change (s : ℂ)*(t : ℂ)*kernelCofactorRowSecondMoment z (alignedVector a μ) (Fin.last n,a)
        (Fin.last n,d) r j l = (entryVariance W : ℂ)*(∑ h, ((s : ℂ)*C j h)*conj ((t : ℂ)*C l h)) +
          ((s : ℂ)*m j)*conj ((t : ℂ)*m l)
      rw [hS,map_mul,Complex.conj_ofReal]
      unfold kernelCofactorRowSecondMoment entryVariance
      push_cast
      simp only [Matrix.of_apply]
      change (s : ℂ)*(t : ℂ)*(_ * _ + m j*conj (m l)) = _
      ring

theorem kernelNormalizedRowSecondMoment_posSemidef (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r : Site W (n+1)) : (kernelNormalizedRowSecondMoment a d z μ r).PosSemidef := by
  rw [kernelNormalizedRowSecondMoment_eq_centered_add_mean]
  exact (kernelNormalizedCenteredMoment_posSemidef a d μ r).add (Matrix.posSemidef_vecMulVec_self_star _)

theorem kernelNormalizedRowMean_transverse_column (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c : Site W (n+1)) (hr : r ≠ (Fin.last n,d)) (hc : c.2≠a) :
    kernelNormalizedRowMean a d z μ r c = -(if r=c then (Real.sqrt (3*W) : ℂ)*z else 0) := by
  unfold kernelNormalizedRowMean openPathSelectColumn
  rw [openPathColumnSource_transverse a μ r c hc]
  change (Real.sqrt (3*W) : ℂ)*kernelCofactorRowMean z (alignedVector a μ) (Fin.last n,a)
      (Fin.last n,d) r c = _
  rw [kernelCofactorRowMean_aligned_transverse_column _ _ _ _ _ _ _ hr hc]
  split_ifs <;> simp

theorem kernelNormalizedRowMean_transverse_row_free (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c : Site W (n+1)) (hr : r ≠ (Fin.last n,d)) (ha : r.2≠a)
    (hc : c ≠ (Fin.last n,a)) :
    kernelNormalizedRowMean a d z μ r c = -(if r=c then (Real.sqrt (3*W) : ℂ)*z else 0) := by
  by_cases hca : c.2=a
  · have hc' : c.1 ≠ Fin.last n := fun h ↦ hc (Prod.ext h hca)
    have hrc : r ≠ c := fun h ↦ ha ((congrArg Prod.snd h).trans hca)
    obtain ⟨b,j⟩ := c
    change j=a at hca
    subst j
    let e : Fin n := ⟨b.val, by
      have := b.isLt
      by_contra! hn
      exact hc' (Fin.ext (by simp; omega))⟩
    have he : e.castSucc=b := Fin.ext rfl
    have hzero (l : Fin (n+1)) :
        kernelCofactorRowMean z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r (l,a) = 0 := by
      rw [kernelCofactorRowMean_aligned_transverse_row _ _ _ _ _ _ _ hr ha]
      simp [show r ≠ (l,a) from fun h ↦ ha (congrArg Prod.snd h)]
    rw [ite_eq_right hrc,neg_zero,← he]
    simp only [kernelNormalizedRowMean,openPathSelectColumn,openPathColumnSource_edge]
    split_ifs <;> simp [hzero]
  · exact kernelNormalizedRowMean_transverse_column a d z μ r c hr hca

end NHBandPoisson
