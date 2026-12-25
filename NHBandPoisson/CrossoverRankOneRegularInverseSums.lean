module

public import NHBandPoisson.CrossoverRankOneRegularSiteEdge
public import NHBandPoisson.GinibreRingAugmentedRadialChart

/-! Entrywise summability of the regular scalar inverse, with a radial
input allowed to differ from the pin energy. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 1400000 in
theorem exists_crossoverRankOneRegularSiteEdge_inverse_sums {δ : ℝ} (hδ : 0<δ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ l : ℕ, ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (l+1)→ℝ) (R : Fin (l+1)→ℂ) (m : ℤ),
        (∑ i,y i)=2*Real.pi*(m:ℝ) →
        (∀ i, |b i|≤ε ∧ |y i|≤ε ∧ ‖R i-((1-‖a‖^2:ℝ):ℂ)‖≤ε) →
        let D := crossoverRankOneRegularSiteEdge b y R a
        IsUnit D.det ∧ ‖D⁻¹‖≤C ∧
          (∀ i, (∑ j,‖D⁻¹ i j‖)≤C) ∧ (∀ j, (∑ i,‖D⁻¹ i j‖)≤C) := by
  obtain ⟨d,C,ρ,hd,hC,hρ,hρ₁,H⟩ :=
    exists_ginibreRingGaugedAugmented_inverse_sums_on_local_chart 1 (by decide) hδ
  let ε := min (1/2) (d/3)
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε≤1/2 := min_le_left _ _
  have hεd : 3*ε≤d := by linarith only [min_le_right (1/2:ℝ) (d/3)]
  refine ⟨ε,C,hε,hC,?_⟩
  intro l a ha b y R m hy hLocal D
  let g (i : Fin (l+1)) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
  let h (i : Fin (l+1)) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let U := crossoverRankOneAngularFrame y
  let R₀ (i : Fin (l+1)) := crossoverRankOneScalarMatrix (R i)
  let T := ginibreRingGaugedAugmented g h R₀ U a
  let e := crossoverRankOneSiteEdgeEquiv l
  have hT : D=T.submatrix e e := by
    unfold D crossoverRankOneRegularSiteEdge
    rw [crossoverRankOneLocalGauged_eq_ring b y m hy]
  have hOne : (1:Matrix (Fin 1) (Fin 1) ℂ)=crossoverRankOneScalarMatrix 1 := (one_smul ℂ _).symm
  have hε' : ε≤1 := hε₁.trans (by norm_num)
  have hReal (s : ℝ) (hs : |s|≤ε) :
      ‖crossoverRankOneScalarMatrix (Real.exp (s/2):ℂ)-1‖≤d := by
    rw [hOne,crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix,Complex.ofReal_exp]
    apply (norm_crossoverRankOneRegular_exp_sub_one_le hε' ?_).trans hεd
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    linarith only [hs,hε]
  have hg (i : Fin (l+1)) : ‖g i-1‖≤d :=
    hReal _ (by simpa only [abs_neg] using (hLocal ((finRotate (l+1)).symm i)).1)
  have hh (i : Fin (l+1)) : ‖h i-1‖≤d := hReal _ (hLocal i).1
  have hR (i : Fin (l+1)) : ‖R₀ i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤d := by
    change ‖crossoverRankOneScalarMatrix (R i)-
      crossoverRankOneScalarMatrix ((1-‖a‖^2:ℝ):ℂ)‖≤_
    rw [crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix]
    exact (hLocal i).2.2.trans (by linarith only [hε,hεd])
  have hFwd (i : Fin (l+1)) : ‖ginibreRingRelativeUnitary U i (finRotate (l+1) i)-1‖≤d := by
    rw [show ginibreRingRelativeUnitary U i (finRotate (l+1) i)=_ from
      ginibreRingRelativeUnitary_crossoverRankOneAngularFrame y m hy i,
      hOne,crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix]
    refine (norm_crossoverRankOneRegular_exp_sub_one_le hε' ?_).trans hεd
    simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      using (hLocal i).2.1
  have hRel (i j : Fin (l+1)) (hij : cyclicBlockDistance i j≤1) : ‖ginibreRingRelativeUnitary U i j-1‖≤d := by
    rcases ginibre_cyclicBlockDistance_le_one_cases i j hij with he | he | he
    · rw [he,ginibreRingRelativeUnitary_self,sub_self,norm_zero]
      exact hd.le
    · rw [he]
      exact hFwd i
    · have hji : finRotate (l+1) j=i := by rw [he,Equiv.apply_symm_apply]
      have hAdj : ginibreRingRelativeUnitary U i j=(ginibreRingRelativeUnitary U j i)ᴴ := by
        simp only [ginibreRingRelativeUnitary,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
      rw [hAdj,← Matrix.conjTranspose_one,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose,← hji]
      exact hFwd j
  obtain ⟨hUnit,_,hNorm,_,hCols,hRows⟩ := H l a ha g h R₀ U hg hh hR hRel
  rw [hT,Matrix.det_submatrix_equiv_self,Matrix.inv_submatrix_equiv,
    ginibreL2OperatorNorm_submatrix_equiv]
  refine ⟨hUnit,hNorm,?_,?_⟩
  · intro i
    exact (e.sum_comp fun j ↦ ‖T⁻¹ (e i) j‖).trans_le (hRows (e i))
  · intro j
    exact (e.sum_comp fun i ↦ ‖T⁻¹ i (e j)‖).trans_le (hCols (e j))

end NHBandPoisson
