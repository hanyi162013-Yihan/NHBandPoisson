module

public import NHBandPoisson.CriticalRingGridJointMoments
public import NHBandPoisson.CriticalRingEquidistributionCounts
public import NHBandPoisson.EventuallyBoundedSelections

/-! Mixed moments of the physical critical projector readouts are
bounded uniformly throughout a shrinking near-origin disk. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

def markedRingScaledBlockMassReadout {W : ℕ} (k : ℕ) (P : BandMatrix W (k+1)) :
    C(unitInterval, ℝ) :=
  ringScaledBlockMassReadout (k+1) W (pinnedIncrementEquiv k (markedLogMassProfile P))

theorem measurable_markedRingScaledBlockMassReadout (W k : ℕ) :
    Measurable (markedRingScaledBlockMassReadout (W := W) k) :=
  (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable.comp
    ((pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile)

def markedRingBlockMassJointMomentReadout {W : ℕ} (k a b c : ℕ) (P : BandMatrix W (k+1)) : ℝ :=
  ringBlockMassJointMomentReadout (k+1) a b c (markedRingScaledBlockMassReadout k P)

theorem measurable_markedRingBlockMassJointMomentReadout (W k a b c : ℕ) :
    Measurable (markedRingBlockMassJointMomentReadout (W := W) k a b c) :=
  (continuous_ringBlockMassJointMomentReadout _ _ _ _).measurable.comp
    (measurable_markedRingScaledBlockMassReadout W k)

theorem ae_markedRingScaledBlockMassReadout_physical_statistics
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∀ᵐ P ∂rightPointwiseEigenlineKernel (m+1) k z,
      let f := markedRingScaledBlockMassReadout k P
      let M : ℝ := (k+1:ℕ)
      let p := markedBlockMass P
      ‖f‖ = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (k+1) ↦ M*p j) ∧
        ringBlockMassStatistics (k+1) f = (M*∑ j,p j^2,∑ j,p j*Real.log (M*p j)) := by
  have hW : 0 < ((m+2:ℕ):ℝ) := by positivity
  filter_upwards [ae_normalizedProfileBlockMass_markedLogMassProfile_eq (m+1) k hk z hz] with P hP
  let y := pinnedIncrementEquiv k (markedLogMassProfile P)
  have hMax := norm_ringScaledBlockMassReadout_eq_siteMaximum k hW y
  have hStats := ringBlockMassStatistics_ringScaledBlockMassReadout k hW y
  exact ⟨by simpa only [markedRingScaledBlockMassReadout,y,ContinuousLinearEquiv.symm_apply_apply,hP] using hMax,
    by simpa only [markedRingScaledBlockMassReadout,y,ContinuousLinearEquiv.symm_apply_apply,hP] using hStats⟩

theorem nonneg_integrable_and_integral_markedRingBlockMassJointMomentReadout_rightKernel
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (a b c : ℕ) :
    let κ := rightPointwiseEigenlineKernel (m+1) k z
    let G := markedRingBlockMassJointMomentReadout k a b c
    let S := ringScaledBlockMassReadout (k+1) ((m+2:ℕ):ℝ)
    (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧
      (∫ P, G P ∂κ) ≤ ∫ f, ‖f‖^(a+b+c)
        ∂((rightEigenlineIncrementLaw m k hk z).map S : Measure C(unitInterval, ℝ)) := by
  intro κ G S
  let F (P : BandMatrix (m+2) (k+1)) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let Q := (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1)))
  let H (y : RingIncrements (k+1)) := ringBlockMassJointMomentReadout (k+1) a b c (S y)
  let B (f : C(unitInterval, ℝ)) := ‖f‖^(a+b+c)
  have hW : 0 < ((m+2:ℕ):ℝ) := by positivity
  have hF : Measurable F := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hS : Measurable S := (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable
  have hH : Measurable H := (continuous_ringBlockMassJointMomentReadout _ _ _ _).measurable.comp hS
  have hB : Measurable B := (continuous_norm.pow (a+b+c)).measurable
  have hH₀ (y : RingIncrements (k+1)) : 0 ≤ H y :=
    (ringBlockMassJointMomentReadout_scaledReadout_bounds k a b c _ y).1
  have hDom (y : RingIncrements (k+1)) : H y ≤ B (S y) :=
    (ringBlockMassJointMomentReadout_scaledReadout_bounds k a b c _ y).2
  have hB' : Integrable (fun y ↦ B (S y)) Q := by
    apply (integrable_map_measure hB.aestronglyMeasurable hS.aemeasurable).mp
    exact integrable_norm_pow_map_ringScaledBlockMassReadout k hW (rightEigenlineIncrementLaw m k hk z) (a+b+c)
  have hHI : Integrable H Q := hB'.mono' hH.aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (hH₀ y)]
    exact hDom y)
  have hQ : Q = κ.map F := rfl
  have hGI : Integrable G κ :=
    (integrable_map_measure hH.aestronglyMeasurable hF.aemeasurable).mp (hQ ▸ hHI)
  refine ⟨ae_of_all _ fun P ↦ hH₀ (F P),hGI,?_⟩
  have hGQ : (∫ P, G P ∂κ) = ∫ y, H y ∂Q := by
    rw [hQ,integral_map hF.aemeasurable hH.aestronglyMeasurable]
    rfl
  rw [hGQ]
  change _ ≤ ∫ f, B f ∂Q.map S
  rw [integral_map hS.aemeasurable hB.aestronglyMeasurable]
  exact integral_mono hHI hB' hDom

theorem exists_eventually_uniform_rightPointwiseEigenlineKernel_critical_jointMoment_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B) (a b c : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
      let G := markedRingBlockMassJointMomentReadout (k n) a b c
      (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧ (∫ P, G P ∂κ) ≤ C := by
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let F (n : ℕ) (z : ℂ) := ∫ P, markedRingBlockMassJointMomentReadout (k n) a b c P
    ∂rightPointwiseEigenlineKernel (m n+1) (k n) z
  have hS (n : ℕ) : (S n).Nonempty := ⟨0,by simpa only [S,mem_ofPred_eq,norm_zero] using hr n⟩
  have hSel (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) :
      ∃ C : ℝ, ∀ᶠ n in atTop, F n (z n) ≤ C := by
    have hn (n : ℕ) : ‖z n‖ ≤ r n := hz n
    have hOne (n : ℕ) : ‖z n‖ ≤ 1 := (hn n).trans (hr' n)
    have hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B := by
      filter_upwards [hRadius] with n h
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn n) 2) (Nat.cast_nonneg _)).trans h
    obtain ⟨C,_,hC⟩ := exists_eventually_integral_norm_pow_rightEigenlineScaledBlockMass_le
      m k z hk hK hOne hWidth hA hB hRatio hEnergy (a+b+c)
    exact ⟨C,hC.mono fun n hn ↦
      (nonneg_integrable_and_integral_markedRingBlockMassJointMomentReadout_rightKernel
        (m n) (k n) (hk n) (z n) a b c).2.2.trans hn⟩
  obtain ⟨C,hC⟩ := exists_eventually_forall_mem_le_of_along_selections S hS F hSel
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hC] with n hn z hz
  obtain ⟨h₀,hInt,_⟩ := nonneg_integrable_and_integral_markedRingBlockMassJointMomentReadout_rightKernel
    (m n) (k n) (hk n) z a b c
  exact ⟨h₀,hInt,(hn z hz).trans (le_max_left _ _)⟩

end NHBandPoisson
