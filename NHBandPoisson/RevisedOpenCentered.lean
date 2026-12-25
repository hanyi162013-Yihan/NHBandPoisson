module

public import NHBandPoisson.RevisedOpenMoment
public import NHBandPoisson.SpectralVariancePerturbation

/-! The centered insertion sums all possible deleted rows of one
block. The anchor is removed after extracting the linear variance term. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

theorem baseMoment_eq (hn : 0<n) (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (d r : Site W (n+1)) (hr : r≠d) :
    baseMoment a z μ r=openArbitraryNormalizedMoment a d z μ r := by
  simp only [baseMoment,openArbitraryNormalizedMoment,ite_eq_right (ne_unused hn r),ite_eq_right hr,
    kernelCofactorRowSecondMoment,kernelCofactorRowMean,kernelCofactorRowCoeff]

theorem zero_column (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) :
    determinantMoment (insertedMoment a z μ 0)=0 := by
  unfold determinantMoment
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm (Fin.last n,a)))
  simp [insertedMoment]

theorem deleted_moment (hn : 0<n) (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (d : Site W (n+1)) :
    determinantMoment (spectralDeletionMoments (insertedMoment a z μ 0) d (Fin.last n,a))=
      determinantMoment (openArbitraryRetainedMoments a d z μ) := by
  let i := (Fin.last n,a)
  let M := Function.update (insertedMoment a z μ 0) d (coordinateMoment i 1)
  have hDel : determinantMoment M =
      determinantMoment (spectralDeletionMoments (insertedMoment a z μ 0) d i) := by
    rw [show M = _ from rfl,determinantMoment_update_spectral_general,one_mul]
  rw [← hDel,determinantMoment_delete_anchor _ i d (Function.update_self ..)]
  apply congrArg determinantMoment
  funext r
  let t := Equiv.swap i d r.val
  have ht : t≠d := openCofactorRetainedOutput_ne a d r
  ext j k
  change M t j.val k.val=openArbitraryNormalizedMoment a d z μ t j.val k.val
  rw [show M t=insertedMoment a z μ 0 t from Function.update_of_ne ht _ _]
  simp only [insertedMoment,Matrix.of_apply,ite_eq_right (show j.val≠(Fin.last n,a) from j.property),
    ite_eq_right (show k.val≠(Fin.last n,a) from k.property),
    baseMoment_eq hn a z μ d t ht]

def markedMoment (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (b : Fin (n+1))
    (r : Site W (n+1)) : BandMatrix W (n+1) :=
  insertedMoment a z μ 0 r +
    coordinateMoment (Fin.last n,a) (if r.1=b then (openPathMassNeighborhood μ b:ℂ) else 0)

theorem marked_moment_sum (hn : 0<n) (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (b : Fin (n+1)) :
    determinantMoment (markedMoment a z μ b)=
      (openPathMassNeighborhood μ b:ℂ)*∑ j : Fin W,
        determinantMoment (openArbitraryRetainedMoments a (b,j) z μ) := by
  unfold markedMoment
  rw [determinantMoment_spectralPerturbation_eq,zero_column,zero_add,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true,Finset.mul_sum,deleted_moment hn]
  · intro c _ hc
    simp [hc]
  · simp

theorem retained_nonneg (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b) (d : Site W (n+1)) :
    0≤(determinantMoment (openArbitraryRetainedMoments a d z μ)).re := by
  apply determinantMoment_nonneg
  intro r
  rw [openArbitraryRetainedMoments_eq_split (Fin.pos a) a d z μ hμ r]
  exact (openCofactorAmplitudeMoment_posSemidef (Fin.pos a) a d z μ hμ r).add
    (openCofactorTransverseMoment_posSemidef a d z r)

theorem normalized_marked_moment (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (b : Fin (n+1)) :
    ENNReal.ofReal (normalization W μ)*residualMean (blockNumerator b) z (alignedVector a μ)=
      ENNReal.ofReal (determinantMoment (markedMoment a z μ b)).re := by
  let R (A : BandMatrix W (n+1)) := normalized a μ (physicalResidual a μ z A)
  let g (j : Fin W) (A : BandMatrix W (n+1)) := ENNReal.ofReal (‖(R A).adjugate (Fin.last n,a) (b,j)‖^2)
  have hg (j : Fin W) : Measurable (g j) := ENNReal.measurable_ofReal.comp
    (((continuous_adjugate_apply _ _).comp (continuous_normalizedResidual a z μ)).norm.pow 2).measurable
  have hs : 0≤openPathMassNeighborhood μ b := by
    rw [← aligned_neighborhood a hμ]
    exact (openKernelNeighborMass_aligned_pos a μ hμ b).le
  have hInt (j : Fin W) :
      ENNReal.ofReal (determinantMoment (openArbitraryRetainedMoments a (b,j) z μ)).re=
        ∫⁻ A,g j A ∂openMatrixLaw W (n+1) :=
    (lintegral_openArbitraryNormalizedCofactor_eq_determinantMoment a (b,j) z μ hμ).symm
  rw [marked_moment_sum hn,Complex.re_ofReal_mul,Complex.re_sum,
    ENNReal.ofReal_mul hs,ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ retained_nonneg a z hμ (b,j))]
  simp_rw [hInt]
  rw [← lintegral_finsetSum _ (fun j _ ↦ hg j),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    residualMean,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [physicalResidual_ae a z hμ] with A hA
  unfold g R
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul hs,normalized_block a hμ b _ hA,
    ENNReal.ofReal_mul (normalization_pos (Fin.pos a) hμ).le]
  rfl

end NHBandPoisson.RevisedOpen
