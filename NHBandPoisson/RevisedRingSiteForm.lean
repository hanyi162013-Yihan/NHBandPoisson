module

public import NHBandPoisson.RevisedRingParameters

/-! Returning to pinned sites. The mixed bond coefficient telescopes to
the amplitude mean of the original Gaussian row. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedOpen
open scoped ComplexConjugate Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {n W : ℕ} {μ : Fin (n+1) → ℝ} (hn : 3 ≤ n+1) (a : Fin W)
  (hm : ∀ i, 0 < μ i) (s : Finset (Site W (n+1))) (z : ℂ)

include hn hm

theorem aligned_share_sum (k j : Fin (n+1)) :
    (alignedProfile μ s z).S k * alignedRowShare a μ (k,a) j =
      μ (k-1) * delta j (k-1) + μ k * delta j k + μ (k+1) * delta j (k+1) := by
  rw [aligned_S hn a hm]
  have h := sum_if_adjacent_eq_neighbors hn k (fun i ↦ μ i * delta j i)
  rw [Fin.sum_univ_three] at h
  have hl : (∑ i, if Adjacent k i then μ i * delta j i else 0) =
      if Adjacent k j then μ j else 0 := by
    rw [sum_eq_single j]
    · simp [delta]
    · intro i _ hi
      simp [delta,hi]
    · simp
  rw [hl] at h
  have he : alignedRowMass a μ (k,a) * alignedRowShare a μ (k,a) j =
      if Adjacent k j then μ j else 0 := by
    simp only [alignedRowShare]
    split <;> simp [mul_div_cancel₀ _ (alignedRowMass_pos a μ hm (k,a)).ne']
  rw [he]
  simpa [cycleNeighbor,finRotate_symm_apply,add_assoc] using h

theorem aligned_mixed (k : Fin (n+1)) (w : ℂ) (j : Fin n) :
    let f := alignedProfile μ s z
    ((cycleIncidenceMatrix ℂ n)ᵀ *ᵥ (fun i ↦ -w * f.localMixed k i)) j =
      -(f.S k : ℂ) * f.b k * w *
        ((alignedRowShare a μ (k,a) j.succ : ℂ) - if j.succ=k then 1 else 0) := by
  intro f
  have h (e : Fin (n+1)) : cycleIncidenceMatrix ℂ n e j =
      Complex.ofReal (delta j.succ (e+1) - delta j.succ e) := by
    simp [cycleIncidenceMatrix,delta,apply_ite Complex.ofReal]
  have he : (∑ i, cycleIncidenceMatrix ℂ n i j * (-w * f.localMixed k i)) =
      cycleIncidenceMatrix ℂ n k j * (-w * (μ (k+1) * f.b k : ℝ)) -
      cycleIncidenceMatrix ℂ n (k-1) j * (-w * (μ (k-1) * f.b k : ℝ)) := by
    simp only [Profile.localMixed,delta,mul_ite,mul_one,mul_zero,Complex.ofReal_sub,
      apply_ite Complex.ofReal,Complex.ofReal_zero,mul_sub,sum_sub_distrib,sum_ite_eq',
      mem_univ,ite_true]
    rfl
  rw [Matrix.mulVec,dotProduct]
  simp only [Matrix.transpose_apply]
  rw [he,h,h,sub_add_cancel]
  have h₀ : (if j.succ=k then (1:ℂ) else 0) = Complex.ofReal (delta j.succ k) := by
    simp [delta,eq_comm,apply_ite Complex.ofReal]
  rw [h₀]
  have hs := congrArg Complex.ofReal (aligned_share_sum hn a hm s z k j.succ)
  have ht : f.S k = μ (k-1) + μ k + μ (k+1) := rfl
  change Complex.ofReal (f.S k * _) = _ at hs
  have ht' := congrArg Complex.ofReal ht
  push_cast at hs ht' ⊢
  linear_combination w * (f.b k : ℂ) * hs +
    (-w * (f.b k : ℂ) * (delta j.succ k : ℂ)) * ht'

/-- The actual aligned Jacobian form, including any additional
spectral-coordinate variance y. -/
theorem pullSites_complex (k : Fin (n+1)) (y : ℝ) :
    let f := alignedProfile μ s z
    pullSites (f.complexForms z y k) =
      (f.S k : ℂ) • normalizedAlignedAmplitudeMoment 0 a z μ s k +
        coordinateMoment 0 ((f.S k : ℂ) * y) := by
  intro f
  have hc : ((cycleIncidenceMatrix ℂ n)ᵀ)ᴴ = cycleIncidenceMatrix ℂ n := by
    ext i j
    simp [cycleIncidenceMatrix,apply_ite (starRingEnd ℂ)]
  have hb := normalizedAlignedAmplitudeMoment_submatrix_eq_bonds hn a z μ hm s k
  rw [hc] at hb
  have hK : (cycleIncidenceMatrix ℂ n)ᵀ * f.complexEdge k * cycleIncidenceMatrix ℂ n =
      (f.S k : ℂ) • (normalizedAlignedAmplitudeMoment 0 a z μ s k).submatrix Fin.succ Fin.succ := by
    rw [aligned_bond hn a hm s z,hb,Matrix.mul_smul,Matrix.smul_mul]
  have hw : alignedAmplitudeMultiplier s k * alignedRowShare a μ (k,a) k = f.b k :=
    (aligned_beta hn a hm s z k).symm
  rw [Profile.complexForms,pullSites_border,hK]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,coordinateMoment,Fin.succ_ne_zero,Matrix.submatrix_apply]
  all_goals
    simp only [f,aligned_mixed hn a hm s z,normalizedAlignedAmplitudeMoment,amplitudeSiteMoment,
      hw, Matrix.add_apply,Matrix.sub_apply,Matrix.diagonal_apply,Matrix.vecMulVec_apply,
      Matrix.smul_apply,Complex.real_smul,Pi.star_apply,Complex.star_def,pinnedAmplitudeShare,
      amplitudeSiteMean,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),ite_false,ite_true,
      map_neg,map_mul,map_sub,Complex.conj_ofReal,map_one,Complex.ofReal_zero]
    simp [apply_ite (starRingEnd ℂ)]
  all_goals ring

end NHBandPoisson.RevisedRing
