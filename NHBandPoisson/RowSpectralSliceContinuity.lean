module

public import NHBandPoisson.RowSpectralSliceShift
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Bounded tests of the shifted matrix have continuous spectral
row averages, including measurable tests of the constrained matrix. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem pi_entryLaw_eq_withDensity {J : Type*} [Fintype J] (hW : 0<W) :
    Measure.pi (fun _ : J ↦ entryLaw W)=
      (volume : Measure (J→ℂ)).withDensity (fun x ↦ ∏ j,entryDensity W (x j)) := by
  simp_rw [entryLaw_eq_withDensity hW]
  exact pi_eq_withDensity_prod _ (fun _ ↦ measurable_entryDensity W)
    (fun _ ↦ by rw [← entryLaw_eq_withDensity hW]; infer_instance)

private theorem measurable_entryProductDensity (J : Type*) [Fintype J] (W : ℕ) :
    Measurable (fun x : J→ℂ ↦ ∏ j,entryDensity W (x j)) :=
  Finset.measurable_fun_prod _ fun j _ ↦ (measurable_entryDensity W).comp (measurable_pi_apply j)

private theorem entryProductDensity_ne_top {J : Type*} [Fintype J] (hW : 0<W) (x : J→ℂ) :
    (∏ j,entryDensity W (x j))≠⊤ := by
  have hσ : 0<(6*(W:ℝ≥0))⁻¹ := by positivity
  apply ENNReal.prod_ne_top
  intro j _
  change circularGaussianDensity _ (x j)≠⊤
  rw [circularGaussianDensity_eq_ofReal hσ]
  exact ENNReal.ofReal_ne_top

private theorem continuous_entryProductDensity (J : Type*) [Fintype J] (hW : 0<W) :
    Continuous (fun x : J→ℂ ↦ ∏ j,entryDensity W (x j)) := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  have hσ : 0<σ := by positivity
  let F (x : J→ℂ) := ∏ j,circularGaussianDensityReal σ (x j)
  have hF : Continuous F := continuous_finsetProd _ (fun j _ ↦
    (continuous_circularGaussianDensityReal σ).comp (continuous_apply j))
  have hE (x : J→ℂ) : (∏ j,entryDensity W (x j))=ENNReal.ofReal (F x) := by
    unfold F
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ circularGaussianDensityReal_nonneg _ _)]
    exact Finset.prod_congr rfl (fun j _ ↦ circularGaussianDensity_eq_ofReal hσ (x j))
  simp_rw [hE]
  exact ENNReal.continuous_ofReal.comp hF

noncomputable def boxRowSliceSourceDensity (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ)
    (p : BoxRowSliceSample P i) : ℝ≥0∞ :=
  (∏ j,entryDensity W (p.1 j))*(∏ j,entryDensity W (p.2 j))

theorem measurable_boxRowSliceSourceDensity (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ) :
    Measurable (boxRowSliceSourceDensity P i) :=
  ((measurable_entryProductDensity (BoxRowExterior P i) W).comp measurable_fst).mul
    ((measurable_entryProductDensity (BoxRowColumns P i) W).comp measurable_snd)

theorem continuous_boxRowSliceSourceDensity (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ)
    (hW : 0<W) : Continuous (boxRowSliceSourceDensity P i) := by
  exact ((continuous_entryProductDensity (BoxRowExterior P i) hW).comp continuous_fst).ennreal_mul
    ((continuous_entryProductDensity (BoxRowColumns P i) hW).comp continuous_snd)
    (fun p ↦ Or.inr (entryProductDensity_ne_top hW p.2))
    (fun p ↦ Or.inr (entryProductDensity_ne_top hW p.1))

theorem boxRowSliceSource_eq_withDensity (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ)
    (hW : 0<W) :
    boxRowSliceSource P i=(volume : Measure (BoxRowSliceSample P i)).withDensity (boxRowSliceSourceDensity P i) := by
  unfold boxRowSliceSource
  rw [pi_entryLaw_eq_withDensity hW,pi_entryLaw_eq_withDensity hW]
  exact prod_withDensity (measurable_entryProductDensity (BoxRowExterior P i) W)
    (measurable_entryProductDensity (BoxRowColumns P i) W)

private theorem continuous_boxRowSliceDiagonalShift (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (hPin : P (i,i)) : Continuous (boxRowSliceDiagonalShift P i hPin) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro j
    change Continuous (fun z : ℂ ↦ if j.val.val.1=j.val.val.2 then z else (0 : ℂ))
    by_cases h : j.val.val.1=j.val.val.2
    · simp only [ite_eq_left h]
      exact continuous_id
    · simp only [ite_eq_right h]
      exact continuous_const
  · apply continuous_pi
    intro j
    change Continuous (fun z : ℂ ↦ Pi.single (M := fun _ : BoxRowColumns P i ↦ ℂ) ⟨i,hPin⟩ z j)
    by_cases h : j=⟨i,hPin⟩
    · subst j
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simp only [Pi.single_eq_of_ne h]
      exact continuous_const

set_option maxHeartbeats 850000 in
theorem continuous_lintegral_boxRowSpectralSlice_shift (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0<W) (hP : ∀ j,P (j,j)) (i : Site W ℓ)
    {F : BandMatrix W ℓ→ℝ≥0∞} (hF : Measurable F) (hFBound : ∀ A,F A≤1) :
    Continuous (fun z ↦ ∫⁻ A,F (A-z • 1) ∂boxRowSpectralSlice P i z) := by
  let X := BoxRowSliceSample P i
  let D := boxRowSliceSourceDensity P i
  let S := boxRowSliceDiagonalShift P i (hP i)
  let T (z : ℂ) (p : X) := p+S z
  let q (z : ℂ) (p : X) := D (T z p)
  let G (p : X) := F (boxRowSliceMatrix P i 0 p)
  let w (z : ℂ) (p : X) := boxRowSliceWeight P i z (T z p).1
  let H (z : ℂ) (p : X) := w z p*G p
  have hShift (z : ℂ) : MeasurePreserving (T z) (volume : Measure X) volume :=
    (measurePreserving_add_right (volume : Measure (BoxRowExterior P i→ℂ)) (S z).1).prod
      (measurePreserving_add_right (volume : Measure (BoxRowColumns P i→ℂ)) (S z).2)
  have hT (z : ℂ) : Measurable (T z) := measurable_id.add_const _
  have hD : Measurable D := measurable_boxRowSliceSourceDensity P i
  have hQ (z : ℂ) : Measurable (q z) := hD.comp (hT z)
  have hQc (p : X) : Continuous (fun z ↦ q z p) :=
    (continuous_boxRowSliceSourceDensity P i hW).comp
      (continuous_const.add (continuous_boxRowSliceDiagonalShift P i (hP i)))
  have hMass (z : ℂ) : (∫⁻ p,q z p)=1 := by
    let : IsProbabilityMeasure (boxRowSliceSource P i) := by unfold boxRowSliceSource; infer_instance
    have hμ : boxRowSliceSource P i Set.univ=1 := measure_univ
    rw [boxRowSliceSource_eq_withDensity P i hW,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hμ
    calc
      (∫⁻ p,q z p) = ∫⁻ p,D p := (hShift z).lintegral_comp hD
      _ = 1 := hμ
  have hG : Measurable G := hF.comp (measurable_boxRowSliceMatrix P i 0)
  have hH (z : ℂ) : Measurable (H z) := ((measurable_boxRowSliceWeight P i z).comp
    (measurable_fst.comp (hT z))).mul hG
  have hHc (p : X) : Continuous (fun z ↦ H z p) := by
    have hw : Continuous (fun z ↦ w z p) := by
      have he (z : ℂ) := boxRowSliceWeight_eq_of_shift P hP i z p
      simp_rw [show ∀ z,w z p=_ from he]
      apply ENNReal.continuous_ofReal.comp
      exact (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _)).div_const _
    have hGtop : G p≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hFBound _)
    convert (ENNReal.continuous_const_mul hGtop).comp hw using 1
    funext z
    exact mul_comm ..
  have hB (z : ℂ) (p : X) : H z p≤1 := by
    have hw : w z p≤1 := by
      rw [show w z p=_ from boxRowSliceWeight_eq_of_shift P hP i z p,← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_one Real.pi_pos).mpr
      apply le_trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ?_))
      · linarith [Real.pi_gt_three]
      · unfold gaussianRowSpectralVariance
        positivity
    calc
      H z p ≤ 1*1 := mul_le_mul' hw (hFBound _)
      _ = 1 := one_mul _
  have hInt (z : ℂ) : (∫⁻ A,F (A-z • 1) ∂boxRowSpectralSlice P i z)=∫⁻ p,q z p*H z p := by
    let f (A : BandMatrix W ℓ) := F (A-z • 1)
    let g (p : X) := boxRowSliceWeight P i z p.1
    let M := boxRowSliceMatrix P i z
    have hf : Measurable f := hF.comp (continuous_id.sub continuous_const).measurable
    have hg : Measurable g := (measurable_boxRowSliceWeight P i z).comp measurable_fst
    have hM : Measurable M := measurable_boxRowSliceMatrix P i z
    let Gf (p : X) := g p*f (M p)
    have hGf : Measurable Gf := hg.mul (hf.comp hM)
    let K (p : X) := D p*Gf p
    have hK : Measurable K := hD.mul hGf
    change (∫⁻ A,f A ∂((boxRowSliceSource P i).withDensity g).map M)=_
    calc
      (∫⁻ A,f A ∂((boxRowSliceSource P i).withDensity g).map M) =
          ∫⁻ p,(f ∘ M) p ∂(boxRowSliceSource P i).withDensity g := lintegral_map hf hM
      _ = ∫⁻ p,Gf p ∂boxRowSliceSource P i :=
        lintegral_withDensity_eq_lintegral_mul _ hg (hf.comp hM)
      _ = ∫⁻ p,K p := by
        rw [boxRowSliceSource_eq_withDensity P i hW]
        exact lintegral_withDensity_eq_lintegral_mul _ hD hGf
      _ = ∫⁻ p,K (T z p) := ((hShift z).lintegral_comp hK).symm
      _ = _ := by
        apply lintegral_congr
        intro p
        change D (T z p)*(g (T z p)*F (M (T z p)-z • 1))=
          D (T z p)*(g (T z p)*F (boxRowSliceMatrix P i 0 p))
        rw [boxRowSliceMatrix_sub_smul P hP i z p]
  simp_rw [hInt]
  refine continuous_lintegral_density_mul_of_le_one_varying volume hQ hQc ?_ ?_ hH hHc hB
  · simp_rw [hMass]
    exact continuous_const
  · intro z
    rw [hMass]
    exact ENNReal.one_ne_top

theorem continuous_lintegral_boxSigma_shift (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0<W) (hℓ : 0<ℓ) (hP : ∀ j,P (j,j))
    {F : BandMatrix W ℓ→ℝ≥0∞} (hF : Measurable F) (hFBound : ∀ A,F A≤1) :
    Continuous (fun z ↦ ∫⁻ A,F (A-z • 1) ∂boxSigma P z) := by
  let N := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  have hN : N≠⊤ := by
    apply ENNReal.inv_ne_top.mpr
    exact_mod_cast (Nat.mul_pos hW hℓ).ne'
  have hE (z : ℂ) : (∫⁻ A,F (A-z • 1) ∂boxSigma P z)=
      N*∑ i : Site W ℓ,∫⁻ A,F (A-z • 1) ∂boxRowSpectralSlice P i z := by
    unfold boxSigma
    rw [lintegral_smul_measure,lintegral_finsetSum_measure,smul_eq_mul]
  simp_rw [hE]
  exact (ENNReal.continuous_const_mul hN).comp
    (continuous_finsetSum _ fun i _ ↦ continuous_lintegral_boxRowSpectralSlice_shift P hW hP i hF hFBound)

end NHBandPoisson
