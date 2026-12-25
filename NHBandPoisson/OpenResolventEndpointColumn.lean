module

public import NHBandPoisson.OpenKernelEndpointMoment
public import NHBandPoisson.BoxResolventMoments

/-! The conditional row estimate converts the endpoint mass ratio into a
short-path Green function moment for the terminal pinned column. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W ℓ k n : ℕ}

def boxBlockSites (W : ℕ) {ℓ : ℕ} (b : Fin ℓ) : Finset (Site W ℓ) :=
  ({b} : Finset (Fin ℓ)).product Finset.univ

theorem restrictedMass_boxBlockSites (v : BandVector W ℓ) (b : Fin ℓ) :
    restrictedMass (boxBlockSites W b) v=blockMass v b := by
  simp [restrictedMass,boxBlockSites,blockMass]

theorem blockMass_le_activeOpenRow (v : BandVector W ℓ) (i : Site W ℓ) :
    blockMass v i.1 ≤
      ∑ j : BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ OpenAdjacent p.1.1 p.2.1) i,
        ‖v j.val‖^2 := by
  rw [← restrictedMass_boxBlockSites]
  calc
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Site W ℓ ↦ OpenAdjacent i.1 j.1), ‖v j‖^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have hj' : j.1=i.1 := Finset.mem_singleton.mp (Finset.mem_product.mp hj).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hj'.symm⟩
      · intro j _ _
        positivity
    _ = _ := by
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j : Site W ℓ ↦
          OpenAdjacent i.1 j.1) (fun j ↦ ‖v j‖^2)).symm

theorem blockMass_pinnedRowCandidate_pos (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    0<blockMass (pinnedRowCandidate A z i) i.1 := by
  let v := pinnedRowCandidate A z i
  have h : ‖v (i.1,i.2)‖^2≤blockMass v i.1 :=
    Finset.single_le_sum (f := fun a : Fin W ↦ ‖v (i.1,a)‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i.2)
  have hAt : v (i.1,i.2)=1 := pinnedRowCandidate_at_pin A z i
  rw [hAt,norm_one,one_pow] at h
  exact zero_lt_one.trans_le h

theorem fixedKernelPinnedVector_eq_pinnedRowCandidate (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)=pinnedRowCandidate A z i := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [fixedKernelPinnedVector]
  · exact fixedKernelPinnedVector_retained i _ ⟨j,hj⟩

theorem measurable_pinnedRowCandidate_fixedParameter (z : ℂ) (i : Site W ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ pinnedRowCandidate A z i) := by
  change Measurable ((fun p : BandMatrix W ℓ × ℂ ↦ pinnedRowCandidate p.1 p.2 i) ∘
    (fun A : BandMatrix W ℓ ↦ (A,z)))
  exact (measurable_pinnedRowCandidate_joint i).comp (measurable_id.prodMk measurable_const)

theorem lintegral_splitBoxPinnedRowCandidate_eq_exterior (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (i : Site W ℓ) (H : BandVector W ℓ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ A, H (pinnedRowCandidate A z i) ∂((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
      (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i)) =
      ∫⁻ x, H (pinnedRowCandidate (assembleBoxRowExterior P i x) z i)
        ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W) := by
  let F (A : BandMatrix W ℓ) := H (pinnedRowCandidate A z i)
  let α := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let β := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let A := assembleSplitBoxRow P i
  have hF : Measurable F := hH.comp (measurable_pinnedRowCandidate_fixedParameter z i)
  have hA : Measurable A := (continuous_assembleSplitBoxRow P i).measurable
  have hG : Measurable (fun p ↦ F (A p)) := hF.comp hA
  change (∫⁻ x, F x ∂(α.prod β).map A) = ∫⁻ x, F (assembleBoxRowExterior P i x) ∂α
  rw [lintegral_map hF hA,lintegral_prod _ hG.aemeasurable]
  apply lintegral_congr
  intro x
  have h (y : BoxRowColumns P i → ℂ) : F (A (x,y)) = F (assembleBoxRowExterior P i x) := by
    unfold A assembleSplitBoxRow F
    rw [pinnedRowCandidate_addGaussianRow]
  simp only [h,lintegral_const,measure_univ,mul_one]

theorem lintegral_openPinnedRowCandidate_eq_exterior (z : ℂ) (i : Site W ℓ)
    (H : BandVector W ℓ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ A, H (pinnedRowCandidate A z i) ∂openMatrixLaw W ℓ) =
      ∫⁻ x, H (pinnedRowCandidate
        (assembleBoxRowExterior (fun p ↦ OpenAdjacent p.1.1 p.2.1) i x) z i)
        ∂Measure.pi (fun _ : BoxRowExterior (fun p ↦ OpenAdjacent p.1.1 p.2.1) i ↦ entryLaw W) := by
  rw [openMatrixLaw_eq_map_splitBoxRow W ℓ i]
  exact lintegral_splitBoxPinnedRowCandidate_eq_exterior _ z i H hH

set_option maxHeartbeats 650000 in
theorem lintegral_openResolventEndpointColumn_le_ratio (hW : 0<W) (z : ℂ) (a : Fin W) :
    let i : Site W (n+1) := (Fin.last n,a)
    (∫⁻ A, ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col i) 0)^(3/4 : ℝ))
      ∂openMatrixLaw W (n+1)) ≤
    ENNReal.ofReal (5*(3*(W : ℝ))^(3/4 : ℝ)) *
      ∫⁻ A, openEndpointMassRatioPower (3/4) (pinnedRowCandidate A z i) ∂openMatrixLaw W (n+1) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let P : BoxEntrySupport W (n+1) := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let S := boxBlockSites W (0 : Fin (n+1))
  let s : ℝ := 2*(((6*(W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)
  let μ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let v (x : BoxRowExterior P i → ℂ) := pinnedRowCandidate (assembleBoxRowExterior P i x) z i
  let U (x : BoxRowExterior P i → ℂ) := ∑ j : BoxRowColumns P i, ‖v x j.val‖^2
  let α := ENNReal.ofReal (5*(3*(W : ℝ))^(3/4 : ℝ))
  have hS (u : BandVector W (n+1)) : blockMass u 0=restrictedMass S u := (restrictedMass_boxBlockSites u 0).symm
  simp_rw [hS]
  have hExt : ∀ᵐ x ∂μ, (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) z) i).det≠0 := by
    apply ae_boxRowExterior_minor_ne_zero
    unfold P
    rw [← openMatrixLaw_eq_map_splitBoxRow]
    exact ae_openShiftedPrincipalMinor_ne_zero hW z i
  have h := lintegral_boxResolventColumn_le P hW z i (Or.inl rfl) S
    (show (0 : ℝ)<3/4 by norm_num) (show (3/4 : ℝ)<1 by norm_num) hExt
  unfold P at h
  rw [← openMatrixLaw_eq_map_splitBoxRow] at h
  refine h.trans ?_
  have hs : 0<s := by unfold s; positivity
  have hsInv : s⁻¹=3*(W : ℝ) := by
    unfold s
    push_cast
    have hw : (W : ℝ)≠0 := by positivity
    field_simp
    ring
  have hpt (x : BoxRowExterior P i → ℂ) :
      ENNReal.ofReal ((1+(1-(3/4 : ℝ))⁻¹)*(restrictedMass S (v x)/(s*U x))^(3/4 : ℝ)) ≤
        α*openEndpointMassRatioPower (3/4) (v x) := by
    have hMass : blockMass (v x) (Fin.last n)≤U x := blockMass_le_activeOpenRow (v x) i
    have hPos : 0<blockMass (v x) (Fin.last n) := blockMass_pinnedRowCandidate_pos _ z i
    have hNum : 0≤blockMass (v x) 0 := by rw [hS]; exact restrictedMass_nonneg _ _
    have hR : restrictedMass S (v x)/(s*U x)≤
        (3*(W : ℝ))*(blockMass (v x) 0/blockMass (v x) (Fin.last n)) := by
      rw [← hS,← hsInv]
      refine (div_le_div_of_nonneg_left hNum (mul_pos hs hPos) (mul_le_mul_of_nonneg_left hMass hs.le)).trans_eq ?_
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    unfold α openEndpointMassRatioPower
    rw [← ENNReal.ofReal_mul (by positivity),mul_assoc (5 : ℝ),← Real.mul_rpow (by positivity) (div_nonneg hNum hPos.le)]
    apply ENNReal.ofReal_le_ofReal
    norm_num only [one_div,show (1 : ℝ)-3/4=1/4 by norm_num,
      show (1 : ℝ)+(1/4 : ℝ)⁻¹=5 by norm_num]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (restrictedMass_nonneg _ _) (mul_nonneg hs.le
        (hPos.le.trans hMass))) hR (by norm_num)) (by norm_num)
  have hMark : Measurable (fun x : BoxRowExterior P i → ℂ ↦ openEndpointMassRatioPower (3/4) (v x)) := by
    have hv : Measurable v := (measurable_pinnedRowCandidate_fixedParameter z i).comp
      (continuous_assembleBoxRowExterior P i).measurable
    exact (measurable_openEndpointMassRatioPower (3/4) (by norm_num)).comp hv
  have hI := lintegral_openPinnedRowCandidate_eq_exterior z i (openEndpointMassRatioPower (3/4))
    (measurable_openEndpointMassRatioPower (3/4) (by norm_num))
  change _ ≤ α*∫⁻ A, openEndpointMassRatioPower (3/4) (pinnedRowCandidate A z i) ∂openMatrixLaw W (n+1)
  rw [hI,← lintegral_const_mul α hMark]
  exact lintegral_mono hpt

end NHBandPoisson
