module

public import NHBandPoisson.RingMassRatioBound
public import NHBandPoisson.EntryMarginals
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-! The ring is the doubly stochastic Gaussian variance-profile model
with diffuse entry variances as the width grows. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

noncomputable def ringVarianceProfile (W ℓ : ℕ) : Matrix (Site W ℓ) (Site W ℓ) ℝ :=
  fun i j ↦ if Adjacent i.1 j.1 then (3*(W:ℝ))⁻¹ else 0

variable {W ℓ : ℕ}

theorem ringVarianceProfile_nonneg (i j : Site W ℓ) : 0≤ringVarianceProfile W ℓ i j := by
  unfold ringVarianceProfile
  split <;> positivity

theorem ringVarianceProfile_le (i j : Site W ℓ) : ringVarianceProfile W ℓ i j≤(3*(W:ℝ))⁻¹ := by
  unfold ringVarianceProfile
  split <;> first | exact le_rfl | positivity

theorem ringVarianceProfile_symm (i j : Site W ℓ) : ringVarianceProfile W ℓ i j=ringVarianceProfile W ℓ j i := by
  unfold ringVarianceProfile
  by_cases h : Adjacent i.1 j.1
  · rw [if_pos h,if_pos (adjacent_symm h)]
  · rw [if_neg h,if_neg (fun hr ↦ h (adjacent_symm hr))]

theorem sum_ringVarianceProfile_row (hW : 0<W) (hℓ : 3≤ℓ) (i : Site W ℓ) :
    ∑ j, ringVarianceProfile W ℓ i j=1 := by
  let v : BandVector W ℓ := fun _ ↦ 1
  have hMass : (∑ j : AdjacentRowColumns Adjacent i, (1:ℝ))=3*(W:ℝ) := by
    have h := rowSupportMass_eq_neighborhoodMass hW hℓ i v
    unfold v at h
    have hr : neighborhoodMass (fun _ : Site W ℓ ↦ (1:ℂ)) i.1=3*(W:ℝ) := by
      unfold neighborhoodMass blockMass
      simp only [norm_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_one]
      ring
    simpa only [hr,norm_one,one_pow] using h
  have hs : (∑ j : Site W ℓ, if Adjacent i.1 j.1 then (1:ℝ) else 0)=
      ∑ j : AdjacentRowColumns Adjacent i, (1:ℝ) := by
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
      (p:=fun j : Site W ℓ ↦ Adjacent i.1 j.1) (fun _ ↦ (1:ℝ))).symm
  unfold ringVarianceProfile
  calc
    _ = (∑ j : Site W ℓ, if Adjacent i.1 j.1 then (1:ℝ) else 0)*(3*(W:ℝ))⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ ↦ by split <;> simp_all)
    _ = _ := by rw [hs,hMass,mul_inv_cancel₀ (by positivity)]

theorem sum_ringVarianceProfile_col (hW : 0<W) (hℓ : 3≤ℓ) (j : Site W ℓ) :
    ∑ i, ringVarianceProfile W ℓ i j=1 := by
  have h (i : Site W ℓ) : ringVarianceProfile W ℓ i j=ringVarianceProfile W ℓ j i :=
    ringVarianceProfile_symm i j
  simp_rw [h]
  exact sum_ringVarianceProfile_row hW hℓ j

theorem isGaussian_circularGaussian (σ : ℝ≥0) : IsGaussian (circularGaussian σ) := by
  unfold circularGaussian
  infer_instance

theorem circularGaussian_map_real_mul (σ : ℝ≥0) (c : ℝ) :
    (circularGaussian σ).map (fun z : ℂ ↦ (c:ℂ)*z)=
      circularGaussian (⟨c^2,sq_nonneg c⟩*σ) := by
  let g := gaussianReal 0 σ
  let e : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  let m (x : ℝ) := c*x
  let f (z : ℂ) := (c:ℂ)*z
  have he : Measurable e := Complex.equivRealProdCLM.symm.continuous.measurable
  have hm : Measurable m := continuous_id.const_mul c |>.measurable
  have hf : Measurable f := continuous_id.const_mul (c:ℂ) |>.measurable
  have hp : Measurable (Prod.map m m) := hm.prodMap hm
  have hEq : f ∘ e=e ∘ Prod.map m m := by
    funext x
    apply Complex.ext <;> simp [f,e,m,Complex.mul_re,Complex.mul_im]
  change ((g.prod g).map e).map f=((gaussianReal 0 _).prod (gaussianReal 0 _)).map e
  rw [Measure.map_map hf he,hEq,← Measure.map_map he hp,← Measure.map_prod_map _ _ hm hm]
  have h : g.map m=gaussianReal 0 (⟨c^2,sq_nonneg c⟩*σ) := by
    unfold g m
    rw [gaussianReal_map_const_mul,mul_zero]
    rfl
  rw [h]

theorem circularGaussian_half_map_ring_scale (hW : 0<W) :
    (circularGaussian (1/2)).map (fun z : ℂ ↦ (Real.sqrt ((3*(W:ℝ))⁻¹):ℂ)*z)=entryLaw W := by
  rw [circularGaussian_map_real_mul,entryLaw_eq_circularGaussian]
  congr 1
  apply NNReal.eq
  change (Real.sqrt ((3*(W:ℝ))⁻¹))^2*(1/2:ℝ)=(6*(W:ℝ))⁻¹
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

/-- Sampling every coordinate at unit variance and then scaling by the
profile realizes exactly the original ring law. -/
theorem matrixLaw_eq_map_ringVarianceProfile (hW : 0<W) :
    matrixLaw W ℓ =
      (Measure.pi (fun _ : Site W ℓ × Site W ℓ ↦ circularGaussian (1/2))).map
        (fun x i j ↦ (Real.sqrt (ringVarianceProfile W ℓ i j):ℂ)*x (i,j)) := by
  let I := DirectedEntry W ℓ
  let J := Site W ℓ × Site W ℓ
  let μ := Measure.pi (fun _ : J ↦ circularGaussian (1/2))
  let e : I ↪ J := Function.Embedding.subtype _
  let T (x : J → ℂ) (i : I) := x (e i)
  let s := (Real.sqrt ((3*(W:ℝ))⁻¹):ℂ)
  let S (x : I → ℂ) (i : I) := s*x i
  have hT := measurePreserving_pi_restrict_embedding e (circularGaussian (1/2))
  have hS : Measurable S := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).const_mul _
  have hm : μ.map (S ∘ T)=sampleLaw W ℓ := by
    rw [← Measure.map_map hS hT.measurable,hT.map_eq]
    unfold sampleLaw S
    rw [Measure.pi_map_pi (f:=fun _ ↦ fun z : ℂ ↦ s*z) (fun _ ↦ (continuous_const.mul continuous_id).measurable.aemeasurable)]
    simp_rw [show (circularGaussian (1/2)).map (fun z : ℂ ↦ s*z)=entryLaw W from
      circularGaussian_half_map_ring_scale hW]
    rfl
  have hEq (x : J → ℂ) :
      assemble ((S ∘ T) x)=(fun i j ↦ (Real.sqrt (ringVarianceProfile W ℓ i j):ℂ)*x (i,j)) := by
    ext i j
    by_cases h : Adjacent i.1 j.1
    · simp only [ringVarianceProfile,assemble,dite_eq_left h,ite_eq_left h]
      rfl
    · simp [ringVarianceProfile,assemble,h]
  unfold matrixLaw
  rw [← hm,Measure.map_map (continuous_assemble W ℓ).measurable (hS.comp hT.measurable)]
  congr 1
  exact funext hEq

end NHBandPoisson
