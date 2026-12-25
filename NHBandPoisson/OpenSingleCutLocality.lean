module

public import NHBandPoisson.RingArcGreenLocality

/-! A prefix or suffix of an open path has only one actual cut.
The locality estimate uses the distance from that cut. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem openAdjacent_prefixExterior_right (hr : 0+r≤ℓ)
    (u : Site W r) (v : RestrictionExterior (boxIntervalSiteEmbedding W 0 hr))
    (h : OpenAdjacent (boxIntervalSiteEmbedding W 0 hr u).1 v.val.1) :
    u.1.val+1=r := by
  have hv := mt (mem_range_boxIntervalSiteEmbedding_iff 0 hr v.val).mpr v.property
  have hu := u.1.isLt
  have he : (boxIntervalSiteEmbedding W 0 hr u).1.val=u.1.val := by
    change 0+u.1.val=u.1.val
    omega
  obtain h₀ | h₀ | h₀ := h
  · have h₁ := congrArg Fin.val h₀
    rw [he] at h₁
    omega
  · rw [he] at h₀
    omega
  · rw [he] at h₀
    omega

theorem openAdjacent_suffixExterior_left (s : ℕ) (hr : s+r≤ℓ) (hs : s+r=ℓ)
    (u : Site W r) (v : RestrictionExterior (boxIntervalSiteEmbedding W s hr))
    (h : OpenAdjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1) :
    u.1.val=0 := by
  have hv := mt (mem_range_boxIntervalSiteEmbedding_iff s hr v.val).mpr v.property
  have hu := u.1.isLt
  have hv' := v.val.1.isLt
  have he : (boxIntervalSiteEmbedding W s hr u).1.val=s+u.1.val := rfl
  obtain h₀ | h₀ | h₀ := h
  · have h₁ := congrArg Fin.val h₀
    rw [he] at h₁
    omega
  · rw [he] at h₀
    omega
  · rw [he] at h₀
    omega

theorem lintegral_openPrefixGreenDiagonal_norm_le (hW : 0<W) (z : ℂ) (hr : 0+r≤ℓ)
    (x : Site W r) (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hD : D≤r-1-x.1.val) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W 0 hr) z x x A‖
      ∂openMatrixLaw W ℓ)≤ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*D/W)) := by
  refine lintegral_openIntervalGreenDiagonal_norm_le hW z 0 hr x D hq hq' hC hc hz hDecay ?_
  intro u v huv
  have hu : u.1.val+1=r := openAdjacent_prefixExterior_right hr u v huv
  have hx := x.1.isLt
  unfold openBlockDistance
  omega

theorem lintegral_openSuffixGreenDiagonal_norm_le (hW : 0<W) (z : ℂ) (s : ℕ)
    (hr : s+r≤ℓ) (hs : s+r=ℓ) (x : Site W r) (D : ℕ)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hD : D≤x.1.val) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x x A‖
      ∂openMatrixLaw W ℓ)≤ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*D/W)) := by
  refine lintegral_openIntervalGreenDiagonal_norm_le hW z s hr x D hq hq' hC hc hz hDecay ?_
  intro u v huv
  have hu : u.1.val=0 := openAdjacent_suffixExterior_left s hr hs u v huv
  simpa only [openBlockDistance,hu,Nat.sub_zero,Nat.zero_sub,add_zero] using hD

end NHBandPoisson
