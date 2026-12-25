module

public import NHBandPoisson.PoissonTailThreshold

/-! On a regular spectral sample, both the original and transposed
marks admit the same scalar prefactor. The two profiles here are unit
eigenvectors on the original and transposed matrices. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeTail_regular_transpose {A : BandMatrix W n} {z : ℂ}
    (h : (z,A) ∈ boxSpectralRegularSet W n) :
    (z,Aᵀ) ∈ boxSpectralRegularSet W n := by
  refine ⟨by simpa only [Matrix.charpoly_transpose] using h.1,
    by simpa only [Matrix.charpoly_transpose] using h.2.1,fun i ↦ ?_⟩
  change (principalMinor A i)ᵀ.charpoly.eval z ≠ 0
  rw [Matrix.charpoly_transpose]
  exact h.2.2 i

theorem probeTail_pin {A : BandMatrix W n} {z : ℂ} {v : BandVector W n}
    (h : (z,A) ∈ boxSpectralRegularSet W n) (hv : totalMass v = 1)
    (he : RightEigenpair A z v) (i : Site W n) :
    v i ≠ 0 ∧ v = v i • pinnedRowCandidate A z i := by
  have h0 : shiftedBandMatrix A z *ᵥ v = 0 := by
    rw [shiftedBandMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      show A *ᵥ v = z • v from he,sub_self]
  have hs := eq_smul_pinnedRowCandidate_of_retainedEquations A z i
    ((eval_principalMinor_charpoly_ne_zero_iff A i z).mp (h.2.2 i)) v (fun _ _ ↦ by rw [h0]; rfl)
  refine ⟨fun hi ↦ ?_,hs⟩
  rw [hi,zero_smul] at hs
  simp [hs,totalMass,blockMass] at hv

theorem probeTail_pos (hW : 0<W) {A : BandMatrix W n} {z : ℂ} {v : BandVector W n}
    (h : (z,A) ∈ boxSpectralRegularSet W n) (hv : totalMass v = 1)
    (he : RightEigenpair A z v) (k : Fin n) : 0 < blockMass v k := by
  let i : Fin W := ⟨0,hW⟩
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (probeTail_pin h hv he (k,i)).1)⟩

theorem probeTailCost_pin {A : BandMatrix W n} {z : ℂ} {v : BandVector W n}
    (h : (z,A) ∈ boxSpectralRegularSet W n) (hv : totalMass v = 1)
    (he : RightEigenpair A z v) (i : Site W n) :
    probeTailCost i.1 (pinnedRowCandidate A z i) = probeTailCost i.1 v := by
  obtain ⟨hi,hs⟩ := probeTail_pin h hv he i
  exact ((congrArg (probeTailCost i.1) hs).trans (probeTailCost_smul _ _ hi)).symm

theorem probeTail_neighbor_eq (v : BandVector W n) (i : Site W n) :
    (∑ j : AdjacentRowColumns OpenAdjacent i, ‖v j.val‖^2) = openKernelNeighborMass v i.1 := by
  let e := openKernelActiveBlockEquiv i
  let f (p : OpenNeighborBlock i.1 × Fin W) := ‖v (p.1.val,p.2)‖ ^ 2
  exact (e.sum_comp f).trans (by rw [Fintype.sum_prod_type]; rfl)

def probePairFactor (v u : BandVector W n) := (3 * (W:ℝ) * ‖∑ j, v j * u j‖^2)⁻¹

theorem probePairFactor_comm (v u : BandVector W n) :
    probePairFactor v u = probePairFactor u v := by
  unfold probePairFactor
  simp_rw [mul_comm (v _) (u _)]

theorem probePairFactor_nonneg (v u : BandVector W n) : 0 ≤ probePairFactor v u := by
  unfold probePairFactor
  positivity

private theorem probeTail_scale (v u : BandVector W n) (i : Site W n)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(b • u) i‖^2 * openKernelNeighborMass (a • v) i.1 * probePairFactor (a • v) (b • u) =
    ‖u i‖^2 * openKernelNeighborMass v i.1 * probePairFactor v u := by
  have he : (∑ j,(a • v) j * (b • u) j) = a*b * ∑ j, v j*u j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hh : openKernelNeighborMass (a • v) i.1 = ‖a‖^2 * openKernelNeighborMass v i.1 := by
    simp only [openKernelNeighborMass,blockMass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  rw [probePairFactor,probePairFactor,he,hh,Pi.smul_apply,smul_eq_mul]
  simp only [norm_mul,mul_pow,mul_inv_rev]
  have h1 := norm_ne_zero_iff.mpr ha
  have h2 := norm_ne_zero_iff.mpr hb
  field_simp

theorem poissonOpenMark_eq_pair (hW : 0<W) {A : BandMatrix W n} {z : ℂ}
    (h : (z,A) ∈ boxSpectralRegularSet W n) {v u : BandVector W n}
    (hv : totalMass v = 1) (he : RightEigenpair A z v)
    (hu : totalMass u = 1) (hf : RightEigenpair Aᵀ z u) (i : Site W n) :
    poissonOpenMark A z i = ‖u i‖^2 * openKernelNeighborMass v i.1 * probePairFactor v u := by
  have hm := (eval_principalMinor_charpoly_ne_zero_iff A i z).mp (h.2.2 i)
  obtain ⟨ha,hs⟩ := probeTail_pin h hv he i
  obtain ⟨hb,ht⟩ := probeTail_pin (probeTail_regular_transpose h) hu hf i
  rw [poissonOpenMark,gaussianRowSpectralMark_eq_pinnedMass OpenAdjacent hW A h.1 h.2.1 i i hm hm]
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity),probeTail_neighbor_eq,div_eq_mul_inv]
  exact (probeTail_scale (pinnedRowCandidate A z i) (pinnedRowCandidate Aᵀ z i) i ha hb).symm.trans
    (by rw [← hs,← ht])

theorem poissonOpenMark_block_sum (hW : 0<W) {A : BandMatrix W n} {z : ℂ}
    (h : (z,A) ∈ boxSpectralRegularSet W n) {v u : BandVector W n}
    (hv : totalMass v = 1) (he : RightEigenpair A z v)
    (hu : totalMass u = 1) (hf : RightEigenpair Aᵀ z u) (k : Fin n) :
    (∑ i, poissonOpenMark A z (k,i)) = probeBlockMark v u (probePairFactor v u) k := by
  simp only [poissonOpenMark_eq_pair hW h hv he hu hf,← Finset.sum_mul,probeBlockMark,blockMass]
  ring

end NHBandPoisson

