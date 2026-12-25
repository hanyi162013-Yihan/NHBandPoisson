module

public import NHBandPoisson.JointPhaseConditionalOverlap

/-! Normalize the physical left and right masses in the overlap
used by the aligned phase law. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseProfileScale (u t : Fin (n+1) → ℝ) : ℝ :=
  ∑ j, u j*pathProfileWindow t j

noncomputable def pathPhaseProfileAmplitude (u t : Fin (n+1) → ℝ) : Fin (n+1) → ℂ :=
  fun j ↦ (Real.sqrt (u j*t j/pathPhaseProfileScale u t):ℂ)

theorem pathPhaseProfileScale_pos (u t : Fin (n+1) → ℝ)
    (hu : ∀ j, 0<u j) (ht : ∀ j, 0<t j) : 0<pathPhaseProfileScale u t := by
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hu j) (pathProfileWindow_pos ht j)) Finset.univ_nonempty

theorem sum_norm_sq_pathPhaseProfileAmplitude_pos_le_one (u t : Fin (n+1) → ℝ)
    (hu : ∀ j, 0<u j) (ht : ∀ j, 0<t j) :
    0<(∑ j, ‖pathPhaseProfileAmplitude u t j‖^2) ∧
      (∑ j, ‖pathPhaseProfileAmplitude u t j‖^2)≤1 := by
  have hB' := pathPhaseProfileScale_pos u t hu ht
  have hSq (j : Fin (n+1)) : ‖pathPhaseProfileAmplitude u t j‖^2=
      u j*t j/pathPhaseProfileScale u t := by
    unfold pathPhaseProfileAmplitude
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
    exact div_nonneg (mul_nonneg (hu j).le (ht j).le) hB'.le
  simp_rw [hSq]
  rw [← Finset.sum_div]
  refine ⟨div_pos (Finset.sum_pos (fun j _ ↦ mul_pos (hu j) (ht j)) Finset.univ_nonempty) hB',?_⟩
  apply (div_le_one hB').mpr
  unfold pathPhaseProfileScale
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hu j).le
  unfold pathProfileWindow
  exact Finset.single_le_sum (fun k _ ↦ (ht k).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)

theorem pathPhaseOverlap_smul (width : ℝ) (c : ℂ) (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) :
    pathPhaseOverlap width (c • a) g=‖c‖^2*pathPhaseOverlap width a g := by
  unfold pathPhaseOverlap pathPhaseOverlapAmplitude
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,norm_mul,mul_pow]
  ring

theorem exists_lintegral_alignedGibbs_physicalOverlap_le {δ C : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hC : 0≤C) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧
    ∀ (n W : ℕ), 4/δ≤(W+2:ℝ) →
    ∀ (u t : Fin (n+1) → ℝ), (∀ j, 0<u j) → (∀ j, 0<t j) →
    ∀ z : ℂ, ‖z‖≤1 →
    (∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C) →
    (∀ j, 3*‖z‖^2*t j/pathProfileWindow t j≤1-δ) →
    ∀ σ : ℝ≥0,
      let F := pathPhaseAlignedGibbsWeight W σ u t z (1-2/(W+2:ℝ)) (W+2:ℝ)
      (∫⁻ g, F g*ENNReal.ofReal ((pathPhaseOverlap (W+2:ℝ) (pathPhaseProfileAmplitude u t) g)^2))≤
        K*(∫⁻ g, F g) := by
  obtain ⟨K,hK,hBound⟩ := exists_lintegral_alignedGibbs_overlap_le hδ hδ' hC
  refine ⟨K,hK,?_⟩
  intro n W hW u t hu ht z hz hRatio hMargins σ
  let a := pathPhaseProfileAmplitude u t
  let B := ∑ j, ‖a j‖^2
  let c : ℂ := ((Real.sqrt B:ℝ):ℂ)
  let b := c⁻¹ • a
  obtain ⟨hB,hB'⟩ := sum_norm_sq_pathPhaseProfileAmplitude_pos_le_one u t hu ht
  have hcn : ‖c‖^2=B := by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hB.le]
  have hc : c≠0 := by
    intro hz
    rw [hz,norm_zero,zero_pow (by decide)] at hcn
    exact hB.ne' hcn.symm
  have hab : c • b=a := by unfold b; rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  have hb : (∑ j, ‖b j‖^2)=1 := by
    unfold b
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,mul_pow,inv_pow,← Finset.mul_sum,
      hcn,show (∑ j, ‖a j‖^2)=B from rfl]
    exact inv_mul_cancel₀ (show 0<B from hB).ne'
  refine le_trans (lintegral_mono (fun g ↦ ?_)) (hBound n W hW u t hu ht z hz hRatio hMargins σ b hb)
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply ENNReal.ofReal_le_ofReal
  rw [show pathPhaseProfileAmplitude u t=a from rfl,← hab,pathPhaseOverlap_smul,hcn]
  have hO : 0≤pathPhaseOverlap (W+2:ℝ) b g := by unfold pathPhaseOverlap; positivity
  exact pow_le_pow_left₀ (mul_nonneg hB.le hO) (mul_le_of_le_one_left hO hB') 2

end NHBandPoisson
