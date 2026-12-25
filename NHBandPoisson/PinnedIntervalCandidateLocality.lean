module

public import NHBandPoisson.PinnedIntervalCandidateMoment

/-! Right pin candidates are close on a shared interval when the pin
lies away from its boundary. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ r m : ℕ}

theorem intervalEnds_sub_one_le_of_adjacent {a y u : Site W r}
    (h : OpenAdjacent a.1 y.1) (hu : u∈intervalBoundarySites W r) :
    blockDistanceToIntervalEnds a.1 - 1≤openBlockDistance y.1 u.1 := by
  have h₁ := blockDistanceToIntervalEnds_le a u hu
  have h₂ := openBlockDistance_triangle a.1 y.1 u.1
  have h₃ := openBlockDistance_le_one_of_adjacent h
  omega

theorem interior_not_intervalBoundary {a : Site W r}
    (h : 0<blockDistanceToIntervalEnds a.1) : a∉intervalBoundarySites W r := by
  intro hu
  have h' := blockDistanceToIntervalEnds_le a a hu
  rw [openBlockDistance_self] at h'
  omega

theorem one_le_minorDifferencePrefactor (hW : 0<W) (C : ℝ) : 1≤12*(max 1 C)^2*(W:ℝ)^79 := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hB : (1:ℝ)≤(max 1 C)^2 := one_le_pow₀ (le_max_left ..)
  have hPW := mul_le_mul hB (one_le_pow₀ hw : 1≤(W:ℝ)^79) zero_le_one (by positivity)
  nlinarith

theorem lintegral_openIntervalPinnedCandidateDifference_le (hW : 0<W) (z : ℂ) (s : ℕ) (hr : s+r≤ℓ)
    (a x : Site W r) (ha : 0<blockDistanceToIntervalEnds a.1)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    (∫⁻ A, scalarSquarePower (q/6) (boxIntervalPinnedCandidateDifference (boxIntervalSiteEmbedding W s hr) z a x A)
      ∂openMatrixLaw W ℓ) ≤
      ENNReal.ofReal (72*(max 1 C)^2*(W:ℝ)^81*Real.exp (-(c/6)*(blockDistanceToIntervalEnds a.1-1:ℕ)/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  let D := blockDistanceToIntervalEnds a.1-1
  have hNoCut (v : RestrictionExterior e) : ¬OpenAdjacent (e a).1 v.val.1 := fun h ↦
    interior_not_intervalBoundary ha (openAdjacent_intervalExterior_boundary s hr a v h)
  have h := lintegral_boxIntervalPinnedCandidateDifference_le OpenAdjacent
    (fun {_ _} h ↦ openAdjacent_comm.mp h) hW z e a x
    (fun y ↦ openAdjacent_boxInterval_iff s hr a.1 y.1) hNoCut
    (show 0<q/3 by positivity) (by linarith : q/3≤1)
    (one_le_minorDifferencePrefactor hW C) (ae_openMatrixLaw_supported W ℓ)
    (t := -(c/3)*(D:ℝ)/W) (by
      intro x' _ y hy
      change (∫⁻ A, scalarSquarePower (q/3) (boxIntervalMinorGreenDifference e z a x' y A)
        ∂openMatrixLaw W ℓ) ≤ _
      rw [lintegral_boxIntervalMinorGreenDifference_swap _ (openMatrixLaw_map_transpose W ℓ)]
      exact lintegral_openIntervalMinorGreenDifference_le hW z s hr a y x' D hq hq' hC hc hSub hFull
        (fun u v hu ↦ intervalEnds_sub_one_le_of_adjacent (Finset.mem_filter.mp hy).2
          (openAdjacent_intervalExterior_boundary s hr u v hu)))
  rw [show q/3/2=q/6 by ring] at h
  refine h.trans_eq ?_
  congr 1
  rw [show (-(c/3)*(D:ℝ)/W)/2 = -(c/6)*D/W by ring]
  change _ = 72*(max 1 C)^2*(W:ℝ)^81*Real.exp (-(c/6)*D/W)
  ring

theorem lintegral_ringIntervalPinnedCandidateDifference_le (hW : 0<W) (z : ℂ) (s : ℕ)
    (hr : s+r≤m+3) (hr' : r<m+3)
    (a x : Site W r) (ha : 0<blockDistanceToIntervalEnds a.1)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (matrixLaw W (m+3)) cyclicBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    (∫⁻ A, scalarSquarePower (q/6) (boxIntervalPinnedCandidateDifference (boxIntervalSiteEmbedding W s hr) z a x A)
      ∂matrixLaw W (m+3)) ≤
      ENNReal.ofReal (72*(max 1 C)^2*(W:ℝ)^81*Real.exp (-(c/6)*(blockDistanceToIntervalEnds a.1-1:ℕ)/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  let D := blockDistanceToIntervalEnds a.1-1
  have hNoCut (v : RestrictionExterior e) : ¬Adjacent (e a).1 v.val.1 := fun h ↦
    interior_not_intervalBoundary ha (adjacent_intervalExterior_boundary s hr a v h)
  have h := lintegral_boxIntervalPinnedCandidateDifference_le Adjacent
    (@adjacent_symm (m+3)) hW z e a x
    (fun y ↦ adjacent_boxInterval_iff s hr hr' a.1 y.1) hNoCut
    (show 0<q/3 by positivity) (by linarith : q/3≤1)
    (one_le_minorDifferencePrefactor hW C) (ae_ringMatrixLaw_supported W (m+3))
    (t := -(c/3)*(D:ℝ)/W) (by
      intro x' _ y hy
      change (∫⁻ A, scalarSquarePower (q/3) (boxIntervalMinorGreenDifference e z a x' y A)
        ∂matrixLaw W (m+3)) ≤ _
      rw [lintegral_boxIntervalMinorGreenDifference_swap _ (matrixLaw_map_transpose W (m+3))]
      exact lintegral_ringIntervalMinorGreenDifference_le hW z s hr hr' a y x' D hq hq' hC hc hSub hFull
        (fun u v hu ↦ intervalEnds_sub_one_le_of_adjacent (Finset.mem_filter.mp hy).2
          (adjacent_intervalExterior_boundary s hr u v hu)))
  rw [show q/3/2=q/6 by ring] at h
  refine h.trans_eq ?_
  congr 1
  rw [show (-(c/3)*(D:ℝ)/W)/2 = -(c/6)*D/W by ring]
  change _ = 72*(max 1 C)^2*(W:ℝ)^81*Real.exp (-(c/6)*D/W)
  ring

end NHBandPoisson
