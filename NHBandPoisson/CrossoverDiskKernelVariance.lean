module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A positive kernel energy bounds a window's mass discrepancy by
comparing against Lebesgue measure on the enlarged window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set

namespace NHBandPoisson

def crossoverDiskKernelEnergy (K : ℂ→ℝ) (μ ν : Measure ℂ) : ℝ :=
  ∫ x,∫ y,K (x-y) ∂ν ∂μ

private theorem crossoverDiskKernelEnergy_nonneg (K : ℂ→ℝ) (hK₀ : ∀ z,0≤K z)
    (μ ν : Measure ℂ) : 0≤crossoverDiskKernelEnergy K μ ν := by
  exact integral_nonneg (fun x ↦ integral_nonneg fun y ↦ hK₀ (x-y))

private theorem integrable_crossoverDiskKernel_translate {K : ℂ→ℝ} (hK : Integrable K) (x : ℂ) :
    Integrable (fun y ↦ K (x-y)) (volume : Measure ℂ) :=
  (volume : Measure ℂ).measurePreserving_sub_left x |>.integrable_comp_of_integrable hK

private theorem integral_crossoverDiskKernel_translate (K : ℂ→ℝ) (x : ℂ) :
    (∫ y,K (x-y))=∫ y,K y := by
  exact ((volume : Measure ℂ).measurePreserving_sub_left x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding K

theorem crossoverDiskKernelEnergy_enlarged_eq_mass
    {K : ℂ→ℝ} {c R : ℝ} (hMass : (∫ z,K z)=1) (hSupp : ∀ z,R<‖z‖→K z=0)
    (x₀ : ℂ) (μ : Measure ℂ) (hμ : ∀ᵐ x ∂μ,x∈closedBall x₀ c) :
    crossoverDiskKernelEnergy K μ (volume.restrict (closedBall x₀ (c+R)))=μ.real univ := by
  unfold crossoverDiskKernelEnergy
  calc
    _ = ∫ _x : ℂ,(1:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ] with x hx
      have hx' := mem_closedBall.mp hx
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        integral_crossoverDiskKernel_translate K x,hMass]
      intro y hy
      apply hSupp
      have h₂ := lt_of_not_ge (fun h ↦ hy (mem_closedBall.mpr h))
      have h₃ := dist_triangle y x x₀
      rw [dist_comm y x,dist_eq_norm x y] at h₃
      linarith
    _ = μ.real univ := by simp [measureReal_def]

theorem crossoverDiskKernelEnergy_volume_le
    {K : ℂ→ℝ} (hK : Integrable K) (hK₀ : ∀ z,0≤K z) (hMass : (∫ z,K z)=1)
    (S : Set ℂ) (hS : volume S≠⊤) :
    crossoverDiskKernelEnergy K (volume.restrict S) (volume.restrict S)≤volume.real S := by
  unfold crossoverDiskKernelEnergy
  calc
    _ ≤ ∫ _x in S,(1:ℝ) := by
      have h₁ (x : ℂ) : (∫ y in S,K (x-y))≤1 := by
        rw [← hMass,← integral_crossoverDiskKernel_translate K x]
        exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun y ↦ hK₀ (x-y)))
          (integrable_crossoverDiskKernel_translate hK x)
      have : IsFiniteMeasure ((volume : Measure ℂ).restrict S) :=
        ⟨by rwa [Measure.restrict_apply_univ,lt_top_iff_ne_top]⟩
      by_cases hI : Integrable (fun x ↦ ∫ y in S,K (x-y)) (volume.restrict S)
      · exact integral_mono hI (integrable_const _) h₁
      · rw [integral_undef hI]
        exact integral_nonneg fun _ ↦ zero_le_one
    _ = _ := by simp [measureReal_def]

/-- Cauchy–Schwarz for the kernel measures controls the mass difference
on the smaller disk by the energy against the enlarged disk. -/
theorem sq_mass_sub_le_crossoverDiskKernelEnergy
    {K : ℂ→ℝ} {c R : ℝ} (hK : Integrable K) (hK₀ : ∀ z,0≤K z)
    (hMass : (∫ z,K z)=1) (hSupp : ∀ z,R<‖z‖→K z=0)
    (x₀ : ℂ) (μ ν : Measure ℂ) (hμ : ∀ᵐ x ∂μ,x∈closedBall x₀ c)
    (hν : ∀ᵐ x ∂ν,x∈closedBall x₀ c)
    (hPos : let ω := volume.restrict (closedBall x₀ (c+R))
      let E := crossoverDiskKernelEnergy K
      ∀ t : ℝ,0≤E ω ω*t^2-2*(E μ ω-E ν ω)*t+(E μ μ-2*E μ ν+E ν ν)) :
    (μ.real univ-ν.real univ)^2≤volume.real (closedBall x₀ (c+R))*
      (crossoverDiskKernelEnergy K μ μ-2*crossoverDiskKernelEnergy K μ ν+crossoverDiskKernelEnergy K ν ν) := by
  let S := closedBall x₀ (c+R)
  let ω := volume.restrict S
  let E := crossoverDiskKernelEnergy K
  let A := E μ μ-2*E μ ν+E ν ν
  let B := μ.real univ-ν.real univ
  have h₁ : E μ ω=μ.real univ := crossoverDiskKernelEnergy_enlarged_eq_mass hMass hSupp x₀ μ hμ
  have h₂ : E ν ω=ν.real univ := crossoverDiskKernelEnergy_enlarged_eq_mass hMass hSupp x₀ ν hν
  change ∀ t : ℝ,0≤E ω ω*t^2-2*(E μ ω-E ν ω)*t+A at hPos
  rw [h₁,h₂] at hPos
  have hA : 0≤A := by simpa using hPos 0
  have hd : discrim (E ω ω) (-2*B) A≤0 := discrim_le_zero (fun t ↦ by
    simpa only [B,pow_two,sub_eq_add_neg,neg_mul] using hPos t)
  have hB : B^2≤E ω ω*A := by
    unfold discrim at hd
    nlinarith only [hd]
  have hω : E ω ω≤volume.real S := crossoverDiskKernelEnergy_volume_le hK hK₀ hMass S
    (isCompact_closedBall _ _).measure_lt_top.ne
  exact hB.trans (mul_le_mul_of_nonneg_right hω hA)

theorem volume_innerDisk_le_crossoverDiskKernelEnergy
    {K : ℂ→ℝ} {c R : ℝ} (hK : Integrable K) (hKm : Measurable K) (hK₀ : ∀ z,0≤K z)
    (hMass : (∫ z,K z)=1) (hSupp : ∀ z,R<‖z‖→K z=0) (hR : 0≤R) (x₀ : ℂ) :
    volume.real (closedBall x₀ (c-R))≤
      crossoverDiskKernelEnergy K (volume.restrict (closedBall x₀ c)) (volume.restrict (closedBall x₀ c)) := by
  let S := closedBall x₀ c
  let T := closedBall x₀ (c-R)
  let μ := (volume : Measure ℂ).restrict S
  let ν := (volume : Measure ℂ).restrict T
  let F (x : ℂ) := ∫ y,K (x-y) ∂μ
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hF : Measurable F := ((hKm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=μ)).measurable
  have hF₀ (x : ℂ) : 0≤F x := integral_nonneg (fun y ↦ hK₀ (x-y))
  have hF₁ (x : ℂ) : F x≤1 := by
    change (∫ y in S,K (x-y))≤1
    rw [← hMass,← integral_crossoverDiskKernel_translate K x]
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun y ↦ hK₀ (x-y)))
      (integrable_crossoverDiskKernel_translate hK x)
  have hFI : Integrable F μ := (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (hF₀ x)).trans_le (hF₁ x))
  have hμν : ν≤μ := Measure.restrict_mono (closedBall_subset_closedBall (sub_le_self _ hR)) le_rfl
  have hInner : (∫ x,F x ∂ν)=ν.real univ := by
    change crossoverDiskKernelEnergy K ν μ=ν.real univ
    rw [show μ=(volume : Measure ℂ).restrict (closedBall x₀ ((c-R)+R)) by
      simp only [μ,S,sub_add_cancel]]
    exact crossoverDiskKernelEnergy_enlarged_eq_mass hMass hSupp x₀ ν (ae_restrict_mem measurableSet_closedBall)
  rw [← show ν.real univ=volume.real T by simp [measureReal_def,ν],← hInner]
  exact integral_mono_measure hμν (ae_of_all _ hF₀) hFI

end NHBandPoisson
