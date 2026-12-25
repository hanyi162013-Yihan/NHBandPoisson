module

public import NHBandPoisson.RevisedOpenAlignment
public import NHBandPoisson.OpenRightIncrementLaw

/-! Kac–Rice in free log mass and increment coordinates, with a
block-invariant cofactor insertion and an arbitrary profile test. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {k n : ℕ} {N : BandMatrix (k+1) (n+1) → ℝ}

def profileWeight (N : BandMatrix (k+1) (n+1) → ℝ) (z : ℂ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  let μ := pinnedProfileMass x
  ENNReal.ofReal (openFullActionConstant (k+1) (n+1) z*
      Real.exp (-((k+1:ℕ):ℝ)*openPathPotential (fun _ ↦ ‖z‖^2) (pathLogMassIncrements μ)))*
    residualMean N z (alignedVector (0:Fin (k+1)) μ)

theorem measurable_profileWeight (hN : Continuous N) :
    Measurable (fun p : ℂ × (Fin n → ℝ) ↦ profileWeight N p.1 p.2) := by
  apply Measurable.mul _ ((measurable_residualMean hN).comp
    (measurable_fst.prodMk (((continuous_alignedVector (0:Fin (k+1))).measurable.comp
      continuous_pinnedProfileMass.measurable).comp measurable_snd)))
  apply ENNReal.measurable_ofReal.comp
  have hM : Measurable (fun x : Fin n → ℝ ↦ pathLogMassIncrements (pinnedProfileMass x)) :=
    measurable_pi_iff.mpr fun j ↦ (Real.measurable_log.comp
      ((continuous_apply j.succ).comp continuous_pinnedProfileMass).measurable).sub
      (Real.measurable_log.comp ((continuous_apply j.castSucc).comp continuous_pinnedProfileMass).measurable)
  apply Measurable.mul
  · unfold openFullActionConstant
    fun_prop
  · have hQ : Measurable (fun p : ℂ × (Fin n → ℝ) ↦
        openPathPotential (fun _ ↦ ‖p.1‖^2) (pathLogMassIncrements (pinnedProfileMass p.2))) := by
      unfold openPathPotential ratioEnergy openPathVertexRatio openPathVertexLeft openPathVertexRight
      apply Finset.measurable_sum
      intro j _
      have hTerm (e : Fin n) := ((measurable_pi_apply e).comp hM).comp
        (measurable_snd : Measurable (Prod.snd : ℂ × (Fin n → ℝ) → Fin n → ℝ))
      have hL : Measurable (fun p : ℂ × (Fin n → ℝ) ↦
          ∑ e : Fin n, if e.succ=j then Real.exp (-pathLogMassIncrements (pinnedProfileMass p.2) e) else 0) := by
        refine Finset.measurable_sum _ fun e _ ↦ ?_
        split
        · exact (hTerm e).neg.exp
        · exact measurable_const
      have hR : Measurable (fun p : ℂ × (Fin n → ℝ) ↦
          ∑ e : Fin n, if e.castSucc=j then Real.exp (pathLogMassIncrements (pinnedProfileMass p.2) e) else 0) := by
        refine Finset.measurable_sum _ fun e _ ↦ ?_
        split
        · exact (hTerm e).exp
        · exact measurable_const
      have hV := ((measurable_const (a := (1:ℝ))).add hL).add hR
      exact (Real.measurable_log.comp (hV.div_const 3)).add
        ((measurable_fst.norm.pow_const 2).mul ((measurable_const.div hV).sub measurable_const))
    exact (hQ.const_mul _).exp

set_option maxHeartbeats 1000000 in
theorem weighted_conditionedValue (hN : Continuous N) (hI : BlockInvariant N)
    (i : Site (k+1) (n+1)) (x : BandVector (k+1) (n+1)) (hx : x∈pinnedDomain i) :
    openProjectiveActionWeight (pinnedVector i x) (x i) * conditionedValue N (pinnedVector i x) (x i)=
      (∏ a, (ENNReal.ofReal (blockMass (pinnedVector i x) a^(k+1)))⁻¹)*
        profileWeight N (x i) (logMassProfile (pinnedVector i x)) := by
  let v := pinnedVector i x
  let z := x i
  have hW : 0<k+1 := by omega
  have hμ := blockMass_pos_of_coords_ne_zero hW v hx
  change openProjectiveActionWeight v z*conditionedValue N v z=
    (∏ a, (ENNReal.ofReal (blockMass v a^(k+1)))⁻¹)*profileWeight N z (logMassProfile v)
  rw [openProjectiveActionWeight_eq_fullRaw hW z v hx,
    conditionedValue_eq_residualMean hN z v hx,
    residualMean_eq_logProfile hN hI z 0 v hμ,
    openFullRawActionDensity_eq_gibbs hW z v hμ,pathLogMassIncrements_eq_chart]
  have hC : 0≤openFullActionConstant (k+1) (n+1) z := (openFullActionConstant_pos hW _ _).le
  have hProd : (∏ a, (blockMass v a)⁻¹^(k+1)) =
      ∏ a, (blockMass v a^(k+1))⁻¹ :=
    Finset.prod_congr rfl fun a _ ↦ inv_pow _ _
  rw [hProd,ENNReal.ofReal_mul (mul_nonneg hC (Finset.prod_nonneg fun a _ ↦
      inv_nonneg.mpr (pow_nonneg (hμ a).le _))),
    ENNReal.ofReal_mul hC,ENNReal.ofReal_prod_of_nonneg (fun a _ ↦ inv_nonneg.mpr (pow_nonneg (hμ a).le _))]
  simp_rw [ENNReal.ofReal_inv_of_pos (pow_pos (hμ _) _)]
  dsimp only [profileWeight]
  rw [ENNReal.ofReal_mul hC]
  ac_rfl

theorem weighted_profile_integral (hN : Continuous N) (hI : BlockInvariant N)
    {F : ℂ × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+1) (n+1) := (0,0)
    (∫⁻ x in pinnedDomain i,openProjectiveActionWeight (pinnedVector i x) (x i)*
      conditionedValue N (pinnedVector i x) (x i)*F (x i,logMassProfile (pinnedVector i x)))=
    pinnedChartMassConstantWidth k n * ∫⁻ z, ∫⁻ x, profileWeight N z x*F (z,x) := by
  intro i
  let H (p : ℂ × (Fin n → ℝ)) := profileWeight N p.1 p.2*F p
  have hH : Measurable H := (measurable_profileWeight hN).mul hF
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_pinnedDomain_volume i)]
  refine Eq.trans ?_ (lintegral_pinnedProfile_weighted_volume_width k n hH)
  apply lintegral_congr_ae
  filter_upwards [ae_mem_pinnedDomain_volume i] with x hx
  rw [weighted_conditionedValue hN hI i x hx,mul_assoc]

def incrementWeight (N : BandMatrix (k+1) (n+1) → ℝ) (z : ℂ) (y : Fin n → ℝ) :=
  profileWeight N z (openPathCumulativeLog y)

theorem measurable_incrementWeight (hN : Continuous N) :
    Measurable (fun p : ℂ × (Fin n → ℝ) ↦ incrementWeight N p.1 p.2) :=
  (measurable_profileWeight hN).comp
    (measurable_fst.prodMk ((measurePreserving_openPathCumulativeLog n).measurable.comp measurable_snd))

set_option maxHeartbeats 800000 in
theorem disk_increment_integral (hN : Continuous N) (hI : BlockInvariant N)
    (z : ℂ) (r : ℝ) :
    cofactorDisk (Nat.succ_pos k) (Nat.succ_pos n) z r N=
      pinnedChartMassConstantWidth k n*∫⁻ w in ball z r,∫⁻ y,incrementWeight N w y := by
  let F (p : ℂ × (Fin n → ℝ)) := (ball z r).indicator (fun _ ↦ (1:ℝ≥0∞)) p.1
  have hF : Measurable F := (measurable_const.indicator measurableSet_ball).comp measurable_fst
  refine Eq.trans (weighted_profile_integral hN hI hF) ?_
  congr 1
  rw [← lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro w
  by_cases hw : w∈ball z r
  · simp only [F,Set.indicator_of_mem hw,mul_one]
    have hm : Measurable (profileWeight N w) := by
      change Measurable ((fun p : ℂ × (Fin n → ℝ) ↦ profileWeight N p.1 p.2) ∘ (fun x ↦ (w,x)))
      exact (measurable_profileWeight hN).comp (measurable_const.prodMk measurable_id)
    exact ((measurePreserving_openPathCumulativeLog n).lintegral_comp hm).symm
  · simp [F,Set.indicator_of_notMem hw]

end NHBandPoisson.RevisedOpen
