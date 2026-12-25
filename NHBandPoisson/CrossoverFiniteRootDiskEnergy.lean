module

public import NHBandPoisson.CrossoverDiskVarianceSmoothedKernel
public import NHBandPoisson.CrossoverArcLogarithmicPairs

/-! Finite root measures turn the smoothed-kernel bound into a diagonal
term and a logarithmically weighted ordered-pair sum. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

def crossoverFiniteScaledRootMeasure (S : Finset ℂ) (m h : ℝ) : Measure ℂ :=
  ∑ z∈S,ENNReal.ofReal h • Measure.dirac (z/(m:ℂ))

instance (S : Finset ℂ) (m h : ℝ) : IsFiniteMeasure (crossoverFiniteScaledRootMeasure S m h) := by
  constructor
  rw [crossoverFiniteScaledRootMeasure,Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
    exact ENNReal.ofReal_lt_top

theorem integral_crossoverFiniteScaledRootMeasure (S : Finset ℂ) (m : ℝ) {h : ℝ} (hh : 0≤h)
    (f : ℂ→ℝ) : (∫ z,f z ∂crossoverFiniteScaledRootMeasure S m h)=h*∑ z∈S,f (z/(m:ℂ)) := by
  rw [crossoverFiniteScaledRootMeasure,integral_finsetSum_measure (fun z _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal hh,smul_eq_mul,integral_dirac,Finset.mul_sum]

theorem ae_crossoverFiniteScaledRootMeasure_mem (S : Finset ℂ) (m h : ℝ)
    {D : Set ℂ} (hD : MeasurableSet D) (hS : ∀ z∈S,z/(m:ℂ)∈D) :
    ∀ᵐ z ∂crossoverFiniteScaledRootMeasure S m h,z∈D := by
  rw [ae_iff]
  change crossoverFiniteScaledRootMeasure S m h Dᶜ=0
  rw [crossoverFiniteScaledRootMeasure,Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro z hz
  rw [Measure.smul_apply,Measure.dirac_apply' _ hD.compl]
  simp [hS z hz]

theorem crossoverFiniteScaledRootMeasure_real_univ (S : Finset ℂ) (m : ℝ) {h : ℝ} (hh : 0≤h) :
    (crossoverFiniteScaledRootMeasure S m h).real univ=h*S.card := by
  have hOne : (∫ _z : ℂ,(1:ℝ) ∂crossoverFiniteScaledRootMeasure S m h)=
      (crossoverFiniteScaledRootMeasure S m h).real univ := by simp
  rw [← hOne,integral_crossoverFiniteScaledRootMeasure S m hh]
  simp

theorem crossoverDiskKernelEnergy_crossoverFiniteScaledRootMeasure_left (K : ℂ→ℝ)
    (S : Finset ℂ) (m : ℝ) {h : ℝ} (hh : 0≤h) (ν : Measure ℂ) :
    crossoverDiskKernelEnergy K (crossoverFiniteScaledRootMeasure S m h) ν=
      h*∑ z∈S,∫ y,K (z/(m:ℂ)-y) ∂ν := by
  unfold crossoverDiskKernelEnergy
  exact integral_crossoverFiniteScaledRootMeasure S m hh _

theorem crossoverDiskKernelEnergy_crossoverFiniteScaledRootMeasure_self (K : ℂ→ℝ)
    (S : Finset ℂ) (m : ℝ) {h : ℝ} (hh : 0≤h) :
    crossoverDiskKernelEnergy K (crossoverFiniteScaledRootMeasure S m h) (crossoverFiniteScaledRootMeasure S m h)=
      h^2*∑ u∈S,∑ v∈S,K ((u-v)/(m:ℂ)) := by
  rw [crossoverDiskKernelEnergy_crossoverFiniteScaledRootMeasure_left K S m hh]
  simp_rw [integral_crossoverFiniteScaledRootMeasure S m hh,← Finset.mul_sum,← sub_div]
  ring

theorem crossoverLogarithmicDiskDensity_eq_scaled_pairWeight (s : ℝ) (z : ℂ) :
    crossoverLogarithmicDiskDensity s z=
      ENNReal.ofReal ((Real.pi*s^2)⁻¹)*crossoverArcLogarithmicPairWeight s z := by
  simp only [crossoverLogarithmicDiskDensity,crossoverArcLogarithmicPairWeight,div_eq_mul_inv]
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  ac_rfl

theorem crossoverLogarithmicDiskDensity_rescaled_pairWeight {m : ℝ} (hm : 0<m) (s : ℝ) (z : ℂ) :
    crossoverLogarithmicDiskDensity s (z/(m:ℂ))=
      ENNReal.ofReal ((Real.pi*s^2)⁻¹)*crossoverArcLogarithmicPairWeight (s*m) z := by
  rw [crossoverLogarithmicDiskDensity_eq_scaled_pairWeight,crossoverArcLogarithmicPairWeight_rescale hm]

/-- Off-diagonal energy is bounded by the enlarged logarithmic kernel.
The diagonal gives one contribution per point of the selected window. -/
theorem crossoverDiskKernelEnergy_finiteScaledRootMeasure_le
    (S T : Finset ℂ) (hST : T⊆S) {m h r δ : ℝ} (hm : 0<m) (hh : 0≤h)
    (hδ : 0<δ) (hsmall : 8*δ≤r) :
    let K (z : ℂ) := (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal
    let s := r+4*δ
    let ζ := crossoverFiniteScaledRootMeasure T m h
    crossoverDiskKernelEnergy K ζ ζ≤
      h*ζ.real univ*(Real.pi*δ^2)⁻¹ + (s/r)^2*(h^2*∑ u∈T,∑ v∈S,
        (crossoverLogarithmicDiskDensity s ((u-v)/(m:ℂ))).toReal) := by
  classical
  intro K s ζ
  let A := (s/r)^2
  let C := (Real.pi*δ^2)⁻¹
  let F (u v : ℂ) := (crossoverLogarithmicDiskDensity s ((u-v)/(m:ℂ))).toReal
  have hr : 0<r := by linarith
  have hC : 0≤C := by unfold C; positivity
  have hTerm (u v : ℂ) : K ((u-v)/(m:ℂ))≤(if u=v then C else 0)+A*F u v := by
    by_cases h : u=v
    · subst v
      simp only [sub_self,zero_div,ite_true]
      have hK := crossoverSmoothedLogarithmicDiskDensity_le hr hδ 0
      have hk : K 0≤C := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK
        rwa [ENNReal.toReal_ofReal hC] at h
      exact hk.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg))
    · simp only [h,ite_false,zero_add]
      have h₀ : (u-v)/(m:ℂ)≠0 := div_ne_zero (sub_ne_zero.mpr h) (Complex.ofReal_ne_zero.mpr hm.ne')
      have he := crossoverSmoothedLogarithmicDiskDensity_le_enlarged hδ hsmall h₀
      have hFin : ENNReal.ofReal A*crossoverLogarithmicDiskDensity s ((u-v)/(m:ℂ))≠⊤ := by
        unfold crossoverLogarithmicDiskDensity
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      have hLe := ENNReal.toReal_mono hFin he
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at hLe
      exact hLe
  have hSum : (∑ u∈T,∑ v∈T,K ((u-v)/(m:ℂ)))≤(T.card:ℝ)*C+A*∑ u∈T,∑ v∈S,F u v := by
    refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hTerm u v).trans ?_
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    have hDiag : (∑ u∈T,∑ v∈T,if u=v then C else 0)=(T.card:ℝ)*C := by
      rw [show (∑ u∈T,∑ v∈T,if u=v then C else 0)=∑ _u∈T,C from by
        apply Finset.sum_congr rfl
        intro u hu
        simp [hu],Finset.sum_const,nsmul_eq_mul]
    rw [hDiag]
    have hPairs : (∑ u∈T,∑ v∈T,F u v)≤∑ u∈T,∑ v∈S,F u v :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hST (fun v _ _ ↦ ENNReal.toReal_nonneg)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hPairs (sq_nonneg _))
  rw [crossoverDiskKernelEnergy_crossoverFiniteScaledRootMeasure_self K T m hh,
    crossoverFiniteScaledRootMeasure_real_univ T m hh]
  exact (mul_le_mul_of_nonneg_left hSum (sq_nonneg h)).trans_eq (by dsimp only [A,C,F]; ring)

/-- The area law of a unit disk, with total mass one. -/
def crossoverUnitDiskAreaLaw (x : ℂ) : Measure ℂ :=
  ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ).restrict (closedBall x 1)

private theorem crossover_volume_real_closedBall (x : ℂ) {R : ℝ} (hR : 0≤R) :
    (volume : Measure ℂ).real (closedBall x R)=Real.pi*R^2 := by
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR]
  change R^2*(NNReal.pi:ℝ)=Real.pi*R^2
  rw [NNReal.coe_real_pi,mul_comm]

theorem crossoverUnitDiskAreaLaw_real_univ (x : ℂ) : (crossoverUnitDiskAreaLaw x).real univ=1 := by
  rw [measureReal_def,crossoverUnitDiskAreaLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le)]
  change Real.pi⁻¹*(volume : Measure ℂ).real (closedBall x 1)=1
  rw [crossover_volume_real_closedBall x zero_le_one,one_pow,mul_one,inv_mul_cancel₀ Real.pi_pos.ne']

instance (x : ℂ) : IsFiniteMeasure (crossoverUnitDiskAreaLaw x) :=
  ⟨by rw [crossoverUnitDiskAreaLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul];
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top⟩

theorem ae_crossoverUnitDiskAreaLaw_mem (x : ℂ) : ∀ᵐ z ∂crossoverUnitDiskAreaLaw x,z∈closedBall x 1 :=
  (ae_restrict_mem measurableSet_closedBall).filter_mono (Measure.ae_mono' Measure.smul_absolutelyContinuous)

/-- The mixed energy of a point with the reference area measure, with
the first coordinate restricted to the same observation disk. -/
def crossoverSmoothedLogarithmicDiskTest (r δ : ℝ) (x : ℂ) (z : ℂ) : ℝ :=
  (closedBall x 1).indicator (fun z ↦ ∫ y,(crossoverSmoothedLogarithmicDiskDensity r δ (z-y)).toReal
    ∂crossoverUnitDiskAreaLaw x) z

theorem measurable_crossoverSmoothedLogarithmicDiskTest (r δ : ℝ) (hδ : 0<δ) (x : ℂ) :
    Measurable (crossoverSmoothedLogarithmicDiskTest r δ x) := by
  have hK := (measurable_crossoverSmoothedLogarithmicDiskDensity r δ hδ).ennreal_toReal
  exact ((hK.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=crossoverUnitDiskAreaLaw x)).measurable.indicator measurableSet_closedBall

theorem crossoverSmoothedLogarithmicDiskTest_nonneg (r δ : ℝ) (x z : ℂ) :
    0≤crossoverSmoothedLogarithmicDiskTest r δ x z := by
  by_cases hz : z∈closedBall x 1
  · rw [crossoverSmoothedLogarithmicDiskTest,indicator_of_mem hz]
    exact integral_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
  · rw [crossoverSmoothedLogarithmicDiskTest,indicator_of_notMem hz]

theorem crossoverSmoothedLogarithmicDiskTest_le {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (x z : ℂ) :
    crossoverSmoothedLogarithmicDiskTest r δ x z≤Real.pi⁻¹ := by
  by_cases hz : z∈closedBall x 1
  · rw [crossoverSmoothedLogarithmicDiskTest,indicator_of_mem hz,crossoverUnitDiskAreaLaw,
      integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),smul_eq_mul]
    let K (u : ℂ) := (crossoverSmoothedLogarithmicDiskDensity r δ u).toReal
    have hK := integral_toReal_crossoverSmoothedLogarithmicDiskDensity hr hδ
    have hShift := (volume : Measure ℂ).measurePreserving_sub_left z
    have hI := hShift.integrable_comp_of_integrable hK.1
    have hW : (∫ y in closedBall x 1,K (z-y))≤1 := by
      refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ ↦ ENNReal.toReal_nonneg)) hI).trans_eq ?_
      exact (hShift.integral_comp (MeasurableEquiv.subLeft z).measurableEmbedding K).trans hK.2
    exact (mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr Real.pi_pos.le)).trans_eq (mul_one _)
  · rw [crossoverSmoothedLogarithmicDiskTest,indicator_of_notMem hz]
    positivity

theorem integral_crossoverSmoothedLogarithmicDiskTest (r δ : ℝ) (x : ℂ) :
    Real.pi⁻¹*(∫ z,crossoverSmoothedLogarithmicDiskTest r δ x z)=
      crossoverDiskKernelEnergy (fun z ↦ (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal)
        (crossoverUnitDiskAreaLaw x) (crossoverUnitDiskAreaLaw x) := by
  unfold crossoverSmoothedLogarithmicDiskTest crossoverDiskKernelEnergy
  conv_rhs => rw [crossoverUnitDiskAreaLaw,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le)]
  rw [integral_indicator measurableSet_closedBall,smul_eq_mul]
  rfl

theorem crossoverSmoothedLogarithmicDiskEnergy_area_ge {r δ : ℝ}
    (hr : 0<r) (hδ : 0<δ) (hR : r+2*δ≤1) (x : ℂ) :
    (1-(r+2*δ))^2/Real.pi≤
      crossoverDiskKernelEnergy (fun z ↦ (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal)
        (crossoverUnitDiskAreaLaw x) (crossoverUnitDiskAreaLaw x) := by
  let K (z : ℂ) := (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal
  let R := r+2*δ
  let μ := (volume : Measure ℂ).restrict (closedBall x 1)
  have hK := integral_toReal_crossoverSmoothedLogarithmicDiskDensity hr hδ
  have hKm : Measurable K := (measurable_crossoverSmoothedLogarithmicDiskDensity r δ hδ).ennreal_toReal
  have hSupp (z : ℂ) (hz : R<‖z‖) : K z=0 := by
    change (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal=0
    rw [crossoverSmoothedLogarithmicDiskDensity_eq_zero_of_lt_norm r δ z hz,ENNReal.toReal_zero]
  have hR₀ : 0≤R := by unfold R; positivity
  have h := volume_innerDisk_le_crossoverDiskKernelEnergy hK.1 hKm (fun _ ↦ ENNReal.toReal_nonneg)
    hK.2 hSupp hR₀ (c:=1) x
  change (volume : Measure ℂ).real (closedBall x (1-R))≤crossoverDiskKernelEnergy K μ μ at h
  rw [crossover_volume_real_closedBall x (sub_nonneg.mpr hR)] at h
  change (1-R)^2/Real.pi≤crossoverDiskKernelEnergy K _ _
  have hEq : crossoverDiskKernelEnergy K (crossoverUnitDiskAreaLaw x) (crossoverUnitDiskAreaLaw x)=
      Real.pi⁻¹^2*crossoverDiskKernelEnergy K μ μ := by
    unfold crossoverDiskKernelEnergy crossoverUnitDiskAreaLaw
    simp_rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),smul_eq_mul,
      integral_const_mul,pow_two,mul_assoc]
    rfl
  rw [hEq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  field_simp [Real.pi_pos.ne']
  rfl

end NHBandPoisson
