module

public import NHBandPoisson.RevisedCoreCenteredLaw
public import NHBandPoisson.GaussianInverseMoment
public import NHBandPoisson.RingVarianceProfile
public import NHBandPoisson.OpenResolventShortInterval
public import Mathlib.Analysis.Convex.Jensen

/-! The squared norm of an image of a standard complex Gaussian vector,
divided by the squared Hilbert–Schmidt norm, is a convex combination of
unit exponential variables. No independence of the rows is required. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [Fintype K]

private theorem revisedCore_centered_row (a : K → ℂ) (ha : 0 < directionTotal a) :
    MeasurePreserving (fun v ↦ ‖gaussianRowAction a v‖^2 / directionTotal a)
      (directionGaussian K) ((circularGaussian (1/2)).map (fun z : ℂ ↦ ‖z‖^2)) := by
  let c := (Real.sqrt (directionTotal a))⁻¹
  let T (z : ℂ) := (c:ℂ)*z
  let F (z : ℂ) := ‖z‖^2
  have hc : 0 < c := by unfold c; positivity
  have hT : Measurable T := (continuous_const.mul continuous_id).measurable
  have hF : Measurable F := (continuous_norm.pow 2).measurable
  have hA := (continuous_gaussianRowAction a).measurable
  have hId : (fun v ↦ ‖gaussianRowAction a v‖^2 / directionTotal a) =
      F ∘ T ∘ gaussianRowAction a := by
    funext v
    simp only [Function.comp_apply,F,T,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le,
      mul_pow]
    unfold c
    rw [inv_pow,Real.sq_sqrt ha.le,div_eq_inv_mul]
  let d : ℝ≥0 := ⟨c^2,sq_nonneg c⟩
  have hScale : d * gaussianRowActionVariance (1/2) a = 1/2 := by
    apply NNReal.eq
    change c^2 * (gaussianRowActionVariance (1/2) a : ℝ) = ((1/2:ℝ≥0):ℝ)
    unfold gaussianRowActionVariance
    push_cast
    rw [← Finset.mul_sum,show (∑ j,‖a j‖^2)=directionTotal a by rfl]
    unfold c
    rw [inv_pow,Real.sq_sqrt ha.le]
    field_simp
  rw [hId]
  refine ⟨hF.comp (hT.comp hA),?_⟩
  rw [← Measure.map_map hF (hT.comp hA),← Measure.map_map hT hA,
    directionGaussian,map_gaussianRowAction_circularGaussian]
  unfold T
  rw [circularGaussian_map_real_mul,hScale]

theorem revisedCore_centered_jensen (A : Matrix I K ℂ) (hA : 0 < matrixSquareMass A)
    (f : ℝ → ℝ) (hf : Measurable f) (hc : ConvexOn ℝ (Ioi 0) f)
    (hpos : ∀ t : ℝ, 0<t → 0≤f t) :
    (∫⁻ v, ENNReal.ofReal (f (directionTotal (A *ᵥ v) / matrixSquareMass A))
      ∂directionGaussian K) ≤
    ∫⁻ z : ℂ, ENNReal.ofReal (f (‖z‖^2)) ∂circularGaussian (1/2) := by
  classical
  let S := Finset.univ.filter (fun i ↦ 0 < directionTotal (A i))
  let R (i : I) (v : K → ℂ) := ‖gaussianRowAction (A i) v‖^2 / directionTotal (A i)
  let w (i : I) := directionTotal (A i) / matrixSquareMass A
  let ν := (circularGaussian (1/2)).map (fun z : ℂ ↦ ‖z‖^2)
  have hw (i : I) : 0 ≤ w i := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA.le
  have hwS : ∑ i ∈ S, w i = 1 := by
    have hM : (∑ i, directionTotal (A i)) = matrixSquareMass A := Finset.sum_comm
    have hSum : (∑ i∈S,directionTotal (A i)) = ∑ i, directionTotal (A i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi h
      exact le_antisymm (le_of_not_gt fun h' ↦ h (Finset.mem_filter.mpr ⟨hi,h'⟩))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    unfold w
    rw [← Finset.sum_div,hSum,hM,div_self hA.ne']
  have hm (i : I) (hi : i ∈ S) : MeasurePreserving (R i) (directionGaussian K) ν :=
    revisedCore_centered_row _ (Finset.mem_filter.mp hi).2
  have he (v : K → ℂ) : ∑ i ∈ S, w i • R i v = directionTotal (A *ᵥ v)/matrixSquareMass A := by
    have hSupport : ∑ i ∈ S, ‖gaussianRowAction (A i) v‖^2 = directionTotal (A *ᵥ v) := by
      change _ = ∑ i, ‖gaussianRowAction (A i) v‖^2
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi h
      have h0 : directionLengthSq (A i) = 0 := le_antisymm
        (le_of_not_gt fun h' ↦ h (Finset.mem_filter.mpr ⟨hi,h'⟩)) (directionLengthSq_nonneg _)
      rw [(directionLengthSq_eq_zero_iff _).mp h0]
      simp [gaussianRowAction]
    rw [← hSupport,Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : 0<directionTotal (A i) := (Finset.mem_filter.mp hi).2
    unfold w R
    rw [smul_eq_mul]
    field_simp
  have hν : ∀ᵐ z ∂ν, 0<z := by
    have hN : NullSingletonClass (circularGaussian (1/2)) :=
      nullSingletonClass_circularGaussian (by norm_num)
    have hM : Measurable (fun z : ℂ ↦ ‖z‖^2) := (continuous_norm.pow 2).measurable
    unfold ν
    rw [ae_map_iff hM.aemeasurable (measurableSet_Ioi (a:=(0:ℝ)))]
    have hZ : ∀ᵐ z ∂circularGaussian (1/2), z ≠ 0 := by
      rw [ae_iff]
      simpa using measure_singleton (μ:=circularGaussian (1/2)) (0:ℂ)
    filter_upwards [hZ] with z hz
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hR : ∀ᵐ v ∂directionGaussian K, ∀ i ∈ S, 0 < R i v := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun hi ↦ (hm i hi).quasiMeasurePreserving.ae hν
  let F (i : I) v := ENNReal.ofReal (w i) * ENNReal.ofReal (f (R i v))
  have hF (i : I) (hi : i ∈ S) : Measurable (F i) :=
    measurable_const.mul (hf.comp (hm i hi).measurable).ennreal_ofReal
  calc
    _ ≤ ∫⁻ v, ∑ i∈S, F i v ∂directionGaussian K := by
      apply lintegral_mono_ae
      filter_upwards [hR] with v hv
      have hJ := hc.map_sum_le (t:=S) (w:=w) (p:=fun i ↦ R i v) (fun i _ ↦ hw i) hwS hv
      rw [he v] at hJ
      refine (ENNReal.ofReal_le_ofReal hJ).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ smul_nonneg (hw i) (hpos _ (hv i hi)))]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hw i)
    _ = _ := by
      rw [lintegral_finsetSum _ hF]
      let g (t : ℝ) := ENNReal.ofReal (f t)
      have hg : Measurable g := hf.ennreal_ofReal
      have hId (i) (hi : i ∈ S) :
          (∫⁻ v, F i v ∂directionGaussian K) = ENNReal.ofReal (w i) * ∫⁻ t, g t ∂ν := by
        unfold F
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← (hm i hi).lintegral_comp hg]
      rw [Finset.sum_congr rfl hId,← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i),hwS,ENNReal.ofReal_one,one_mul]
      exact lintegral_map hg (continuous_norm.pow 2).measurable

end NHBandPoisson
