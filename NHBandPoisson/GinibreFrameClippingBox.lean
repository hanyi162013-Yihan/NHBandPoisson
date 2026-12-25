module

public import NHBandPoisson.GinibreFrameSmoothShiftSize
public import NHBandPoisson.GinibreFrameConstantShiftMoments

/-! Closed increments stay in the clipping box except on a set of
arbitrarily small polynomial mass at the length-to-width scale. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

open GinibreFrameBulkParameters

section

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameClippingBox (ε : ℝ) : Set U :=
  {x | ∀ i p, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) p|≤ε}

theorem measurableSet_ginibreFrameClippingBox (ε : ℝ) :
    MeasurableSet (ginibreFrameClippingBox (k:=k) (n:=n) ε) := by
  let Z := ginibreFrameFieldCoordinates ∘ ginibreFrameClosedTangentField (k:=k) (n:=n)
  have hZ : Measurable Z := measurable_ginibreFrameFieldCoordinates.comp measurable_ginibreFrameClosedTangentField
  have h (i : Fin (n+1)) (p : GinibreHermitianComponent (k+1)) :
      Measurable (fun x : U ↦ |Z x (i,p)|) :=
    continuous_abs.measurable.comp ((EuclideanSpace.proj (𝕜:=ℝ) (i,p)).continuous.measurable.comp hZ)
  have hEq : ginibreFrameClippingBox (k:=k) (n:=n) ε =
      ⋂ (i : Fin (n+1)) (p : GinibreHermitianComponent (k+1)), {x | |Z x (i,p)|≤ε} := by
    ext x
    simp only [ginibreFrameClippingBox,Set.mem_ofPred_eq,Set.mem_iInter]
    rfl
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun p ↦ measurableSet_le (h i p) measurable_const

private theorem abs_euclideanCoordinate_le_norm {I : Type*} [Fintype I]
    (y : EuclideanSpace ℝ I) (i : I) : |y i|≤‖y‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (y j)) (Finset.mem_univ i)

theorem mem_ginibreFrameClippingBox_of_norm_le {ε : ℝ} (x : U)
    (hx : ‖ginibreFrameTangentCoordinates x‖+ginibreFrameClosedTangentShiftSize x≤ε) :
    x ∈ ginibreFrameClippingBox ε := by
  intro i p
  rw [ginibreFrameClosedTangentField_eq_shift,ginibreHermitianTangentComponent_add]
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans hx)
  · rw [ginibreHermitianTangentComponent_tangentField]
    exact abs_euclideanCoordinate_le_norm (ginibreFrameTangentCoordinates x) (i,p)
  · exact abs_euclideanCoordinate_le_norm
      (ginibreFrameFieldCoordinates (n:=0) (fun _ ↦ ginibreFrameClosedTangentShift x)) (0,p)

end

set_option maxHeartbeats 5400000 in
theorem exists_measureReal_ginibreFrameClippingBox_compl_le
    {δ ε : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hε : 0<ε) (k m : ℕ) :
    ∃ C > (0:ℝ), ∀ (p : GinibreFrameBulkParameters δ),
      (p.tangentLaw (k+1)).real (ginibreFrameClippingBox (k:=k) (n:=p.sitesMinusOne) ε)ᶜ ≤
        C*((p.sitesMinusOne+1:ℝ)/p.width)^(m+1) := by
  obtain ⟨A,hA,hT⟩ := exists_integral_norm_ginibreFrameTangentCoordinates_evenPow_le hδ hδ' (k+1) m
  obtain ⟨B,hB,hC⟩ := exists_ginibreFrameClosedTangentShiftSize_even_le hδ hδ' k (m+1)
  let r := 2*(m+1)
  let a := ε⁻¹^r*(2:ℝ)^r
  refine ⟨a*(A+B),by unfold a; positivity,?_⟩
  intro p
  let U := TangentSamples (k+1) p
  let μ := p.tangentLaw (k+1)
  let z (x : U) := ‖ginibreFrameTangentCoordinates x‖
  let c := ginibreFrameClosedTangentShiftSize (k:=k) (n:=p.sitesMinusOne)
  let h := (p.sitesMinusOne+1:ℝ)/p.width
  let V := (ginibreFrameClippingBox (k:=k) (n:=p.sitesMinusOne) ε)ᶜ
  have hV : MeasurableSet V := (measurableSet_ginibreFrameClippingBox _).compl
  have hT' := hT p.mark_nonneg p.mark_bulk p.width_pos p.sitesMinusOne
  have hC' := hC p
  have hZ : Integrable (fun x ↦ (z x)^r) μ := hT'.1
  have hSh : Integrable (fun x ↦ (c x)^r) μ := hC'.1
  have hNonneg (x : U) : 0≤a*((z x)^r+(c x)^r) := by
    unfold a z
    exact mul_nonneg (by positivity) (add_nonneg (by positivity)
      (pow_nonneg (ginibreFrameClosedTangentShiftSize_nonneg x) _))
  have hDom (x : U) : V.indicator (fun _ ↦ (1:ℝ)) x≤a*((z x)^r+(c x)^r) := by
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      have hStrict : ε<z x+c x := lt_of_not_ge fun hh ↦
        hx (mem_ginibreFrameClippingBox_of_norm_le x hh)
      have hZ₀ : 0≤z x := norm_nonneg _
      have hC₀ : 0≤c x := ginibreFrameClosedTangentShiftSize_nonneg x
      have hPow := pow_le_pow_left₀ hε.le hStrict.le r
      have hSum : (z x+c x)^r≤(2:ℝ)^r*((z x)^r+(c x)^r) := by
        simpa only [abs_of_nonneg hZ₀,abs_of_nonneg hC₀,abs_of_nonneg (add_nonneg hZ₀ hC₀)] using
          UniformPowerIntegralBounds.abs_add_pow_le (z x) (c x) r
      have hBound := mul_le_mul_of_nonneg_left (hPow.trans hSum) (pow_nonneg (inv_nonneg.mpr hε.le) r)
      rw [← mul_pow,inv_mul_cancel₀ hε.ne',one_pow] at hBound
      exact hBound.trans_eq (by unfold a; ring)
    · rw [Set.indicator_of_notMem hx]
      exact hNonneg x
  have hF : Integrable (fun x ↦ a*((z x)^r+(c x)^r)) μ := (hZ.add hSh).const_mul a
  have hI : Integrable (V.indicator (fun _ : U ↦ (1:ℝ))) μ := (integrable_const 1).indicator hV
  have hB' : (∫ x, (c x)^r ∂μ)≤B*h^(m+1) := hC'.2.trans (by
    have h₀ : 0≤p.width⁻¹ := inv_nonneg.mpr p.width_pos.le
    have hH : p.width⁻¹≤h := by
      unfold h
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) p.sitesMinusOne]) p.width_pos.le
    have hSq : p.width⁻¹^2≤h := (pow_le_pow_left₀ h₀ hH 2).trans
      (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right p.ratio_le_one (h₀.trans hH))
    rw [div_eq_mul_inv,← inv_pow,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hSq _) hB.le)
  have he : (∫ x, V.indicator (fun _ : U ↦ (1:ℝ)) x ∂μ)= μ.real V :=
    integral_indicator_one hV
  change μ.real V≤_
  rw [← he]
  refine (integral_mono hI hF hDom).trans ?_
  rw [integral_const_mul,integral_add hZ hSh]
  exact (mul_le_mul_of_nonneg_left (add_le_add hT'.2 hB') (by unfold a; positivity)).trans_eq
    (by unfold h; ring)

end NHBandPoisson
