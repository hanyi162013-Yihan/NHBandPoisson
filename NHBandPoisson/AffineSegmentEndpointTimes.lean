module

public import NHBandPoisson.PoissonAffineSwitchProcess

/-! An interior nearest tie on an endpoint-parameterized segment
occurs at the fraction of the corresponding arclength time. -/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped Topology

namespace NHBandPoisson

def segmentEndpointDirection (a b : ℂ) : ℂ :=
  (‖b-a‖:ℂ)⁻¹*(b-a)

theorem norm_segmentEndpointDirection {a b : ℂ} (hab : a ≠ b) :
    ‖segmentEndpointDirection a b‖ = 1 := by
  have h : ‖b-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  rw [segmentEndpointDirection,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ h]

theorem tendsto_segmentEndpointDirection {F : Type*} {l : Filter F}
    {A B : F → ℂ} {a b : ℂ} (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hab : a ≠ b) :
    Tendsto (fun n ↦ segmentEndpointDirection (A n) (B n)) l (𝓝 (segmentEndpointDirection a b)) := by
  have hD := hB.sub hA
  have hN := (Complex.continuous_ofReal.tendsto ‖b-a‖).comp hD.norm
  have hne : (‖b-a‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  exact (hN.inv₀ hne).mul hD

def segmentEndpointTieFractions {I : Type*} (x : I → ℂ) (a b : ℂ) : Set ℝ :=
  affineNearestTieTimes x a (b-a) ∩ Ioo 0 1

theorem affineNearestTieTimes_endpoint_mem_iff {I : Type*} (x : I → ℂ)
    {a b : ℂ} (hab : a ≠ b) (t : ℝ) :
    ‖b-a‖*t ∈ affineNearestTieTimes x a (segmentEndpointDirection a b) ↔
      t ∈ affineNearestTieTimes x a (b-a) := by
  have hne : (‖b-a‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hCenter : a+((‖b-a‖*t:ℝ):ℂ)*segmentEndpointDirection a b = a+(t:ℂ)*(b-a) := by
    rw [Complex.ofReal_mul,segmentEndpointDirection]
    congr 1
    field_simp
  simp only [affineNearestTieTimes,mem_ofPred_eq,hCenter]

theorem segmentEndpointTieFractions_eq_image {I : Type*} (x : I → ℂ)
    {a b : ℂ} (hab : a ≠ b) :
    segmentEndpointTieFractions x a b =
      (fun t ↦ t/‖b-a‖) '' (affineNearestTieTimes x a (segmentEndpointDirection a b) ∩ Ioo 0 ‖b-a‖) := by
  have hpos : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  ext t
  constructor
  · rintro ⟨hTie,ht₀,ht₁⟩
    refine ⟨‖b-a‖*t,⟨(affineNearestTieTimes_endpoint_mem_iff x hab t).mpr hTie,?_⟩,?_⟩
    · exact ⟨mul_pos hpos ht₀,by simpa only [mul_one] using mul_lt_mul_of_pos_left ht₁ hpos⟩
    · exact mul_div_cancel_left₀ t hpos.ne'
  · rintro ⟨s,⟨hTie,hs₀,hs₁⟩,rfl⟩
    refine ⟨(affineNearestTieTimes_endpoint_mem_iff x hab (s/‖b-a‖)).mp ?_,
      div_pos hs₀ hpos,(div_lt_one hpos).mpr hs₁⟩
    simpa only [mul_div_cancel₀ _ hpos.ne'] using hTie

end NHBandPoisson
