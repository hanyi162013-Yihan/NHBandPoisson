module

public import NHBandPoisson.RevisedCoreLower
public import NHBandPoisson.GaussianInverseMoment
public import NHBandPoisson.GaussianRowArrayTranspose
public import NHBandPoisson.GaussianRowFrameHaarLaw

/-! Gaussian completion in the common eigenbasis of the two boundary
Gram matrices. The columns are independent with variances bounded by
the original entry variance. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix ENNReal NNReal

namespace NHBandPoisson

variable {J E : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace E]

/-- Replace a single coordinate of a product sample by an independent copy. -/
theorem revisedCore_resample (ν : J → Measure E) [∀ j, IsProbabilityMeasure (ν j)] (j : J) :
    MeasurePreserving (fun p : (J → E) × E ↦ Function.update p.1 j p.2)
      ((Measure.pi ν).prod (ν j)) (Measure.pi ν) := by
  let F (p : (J → E) × E) := Function.update p.1 j p.2
  have hF : Measurable F := by
    apply measurable_pi_iff.mpr
    intro k
    by_cases h : k = j
    · subst k
      simpa [F] using (measurable_snd : Measurable (Prod.snd : (J → E) × E → E))
    · simpa [F,Function.update_of_ne h,Function.comp_def] using (measurable_pi_apply k).comp
        (measurable_fst : Measurable (Prod.fst : (J → E) × E → (J → E)))
  refine ⟨hF, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  let t (i : J) := if i = j then (univ : Set E) else s i
  have he : F ⁻¹' univ.pi s = (univ.pi t) ×ˢ s j := by
    ext p
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, by simpa [F] using h j⟩
      by_cases hij : i = j
      · simp [t,hij]
      · simpa [F,t,hij] using h i
    · rintro ⟨h,hj⟩ i
      by_cases hij : i = j
      · simpa [F,hij] using hj
      · simpa [F,t,hij] using h i
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs), he,Measure.prod_prod,Measure.pi_pi,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ (fun i ↦ ν i (s i)) (Finset.mem_univ j)]
  simp only [t,ite_true,measure_univ,mul_one]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_erase.mp hi).1]

variable {W : ℕ}
local notation "R" => Site W 2

def revisedCoreScale (d : Fin 2 → R → ℂ) (j : R) (z : R → ℂ) (i : R) :=
  d i.1 j * z i

theorem measurable_revisedCoreScale (d : Fin 2 → R → ℂ) (j : R) :
    Measurable (revisedCoreScale d j) :=
  measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)

def revisedCoreGaussianColumn (d : Fin 2 → R → ℂ) (j : R) : Measure (R → ℂ) :=
  (Measure.pi (fun _ : R ↦ entryLaw W)).map (revisedCoreScale d j)

instance (d : Fin 2 → R → ℂ) (j : R) : IsProbabilityMeasure (revisedCoreGaussianColumn d j) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_revisedCoreScale d j).aemeasurable).mpr inferInstance

def revisedCoreGaussianLaw (d : Fin 2 → R → ℂ) : Measure (BandMatrix W 2) :=
  (Measure.pi (revisedCoreGaussianColumn d)).map
    (fun Z : BandMatrix W 2 ↦ Zᵀ)

instance (d : Fin 2 → R → ℂ) : IsProbabilityMeasure (revisedCoreGaussianLaw d) :=
by
  have hm : Measurable (fun Z : BandMatrix W 2 ↦ Zᵀ) := continuous_id.matrix_transpose.measurable
  refine ⟨?_⟩
  let μ : Measure (BandMatrix W 2) := Measure.pi (revisedCoreGaussianColumn d)
  change (μ.map (fun Z : BandMatrix W 2 ↦ Zᵀ)) univ = 1
  rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ]
  exact measure_univ (μ := Measure.pi (revisedCoreGaussianColumn d))

theorem revisedCore_resample_column (d : Fin 2 → R → ℂ) (j : R) :
    MeasurePreserving (fun p : BandMatrix W 2 × (R → ℂ) ↦ p.1.updateCol j p.2)
      ((revisedCoreGaussianLaw d).prod (revisedCoreGaussianColumn d j))
      (revisedCoreGaussianLaw d) := by
  let μ : Measure (BandMatrix W 2) := Measure.pi (revisedCoreGaussianColumn d)
  have h₁ : MeasurePreserving (fun Z : BandMatrix W 2 ↦ Zᵀ) μ (revisedCoreGaussianLaw d) :=
    ⟨continuous_id.matrix_transpose.measurable,rfl⟩
  have h₂ : MeasurePreserving (fun Z : BandMatrix W 2 ↦ Zᵀ) (revisedCoreGaussianLaw d) μ := by
    refine ⟨h₁.measurable,?_⟩
    rw [← h₁.map_eq,Measure.map_map h₁.measurable h₁.measurable]
    simp [Function.comp_def]
  have hp := h₁.comp ((revisedCore_resample (revisedCoreGaussianColumn d) j).comp
    (h₂.prod (MeasurePreserving.id _)))
  convert hp using 1
  funext p
  ext i k
  change p.1.updateCol j p.2 i k = (Function.update (fun k i ↦ p.1 i k) j p.2) k i
  by_cases h : k = j
  · simp [h]
  · simp [h]

theorem revisedCore_column_variance (d : Fin 2 → R → ℂ) (hd : ∀ b j, ‖d b j‖ ≤ 1)
    (j : R) (c : R → ℂ) :
    (∫⁻ z, ENNReal.ofReal (‖∑ i, z i * c i‖^2) ∂revisedCoreGaussianColumn d j) ≤
      ENNReal.ofReal ((∑ i, ‖c i‖^2) / (3 * (W:ℝ))) := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let a (i : R) := d i.1 j * c i
  let F (z : ℂ) := ENNReal.ofReal (‖z‖^2)
  have hF : Measurable F := (measurable_id.norm.pow_const 2).ennreal_ofReal
  have he (x : R → ℂ) : (∑ i, revisedCoreScale d j x i * c i) = gaussianRowAction a x := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [a,revisedCoreScale]
    ring
  unfold revisedCoreGaussianColumn
  have hG : Measurable (fun z : R → ℂ ↦ ENNReal.ofReal (‖∑ i, z i * c i‖^2)) :=
    hF.comp <| Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const
  rw [entryLaw_eq_circularGaussian,lintegral_map hG (measurable_revisedCoreScale d j)]
  simp_rw [he]
  change (∫⁻ z, F (gaussianRowAction a z) ∂Measure.pi (fun _ : R ↦ circularGaussian σ)) ≤ _
  rw [← lintegral_map hF (continuous_gaussianRowAction a).measurable,
    map_gaussianRowAction_circularGaussian]
  have hI : Integrable (fun z : ℂ ↦ ‖z‖^2) (circularGaussian (gaussianRowActionVariance σ a)) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
      (memLp_two_id_circularGaussian _)
  unfold F
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun z ↦ sq_nonneg ‖z‖),
    integral_norm_sq_circularGaussian]
  apply ENNReal.ofReal_le_ofReal
  simp only [σ,gaussianRowActionVariance,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_inv,
    NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast,coe_nnnorm,← Finset.mul_sum]
  have hle : (∑ i, ‖a i‖^2) ≤ ∑ i, ‖c i‖^2 := by
    apply Finset.sum_le_sum
    intro i _
    unfold a
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hd _ _)) _
  calc
    _ ≤ 2 * ((6 * (W:ℝ))⁻¹ * ∑ i, ‖c i‖^2) := by gcongr
    _ = _ := by rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev]; ring

theorem revisedCore_gaussian_columnMoment (d : Fin 2 → R → ℂ)
    (hd : ∀ b j, ‖d b j‖ ≤ 1) : RevisedCoreColumnMoment W (revisedCoreGaussianLaw d) :=
  fun j ↦ ⟨revisedCoreGaussianColumn d j,inferInstance,revisedCore_resample_column d j,
    revisedCore_column_variance d hd j⟩

end NHBandPoisson
