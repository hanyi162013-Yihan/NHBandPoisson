module

public import NHBandPoisson.GinibreFrameClosedQuartic
public import NHBandPoisson.GinibreFrameTangentQuarticMoments

/-! Closed quartic moments retain scale L/W² after the constant shift
on the clipping box. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem exists_integral_ginibreFrameClippedClosedQuartic_pow_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C > (0:ℝ), ∀ (b : GinibreFrameBulkParameters δ) {ε : ℝ}, 0<ε → ε≤1 →
      let F := (ginibreFrameClippingBox (k:=k) (n:=b.sitesMinusOne) ε).indicator
        (fun x ↦ (ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))^(p+1))
      Integrable F (b.tangentLaw (k+1)) ∧
        (∫ x, F x ∂b.tangentLaw (k+1))≤C*((b.sitesMinusOne+1:ℝ)/b.width^2)^(p+1) := by
  obtain ⟨A,hA,hTangent⟩ := exists_integral_pow_ginibreFrameTangentQuartic_le hδ hδ' (k+1) p
  obtain ⟨B,hB,hShift⟩ := exists_ginibreFrameClosedTangentShiftSize_even_le hδ hδ' k (p+1)
  let K := GinibreHermitianComponent (k+1)
  let d := (Fintype.card K:ℝ)
  have hd : 0<d := by unfold d K; exact_mod_cast Fintype.card_pos
  let c := d^(p+1)*(2:ℝ)^p
  let C := c*((16:ℝ)^(p+1)*A+4^(p+1)*B)
  refine ⟨C,by unfold C c; positivity,?_⟩
  intro b ε hε hε' F
  let n := b.sitesMinusOne
  let W := b.width
  let L := (n+1:ℝ)
  let V := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let U := K → RingIncrements (n+1)
  let μ := b.tangentLaw (k+1)
  let Z (x : U) := ∑ i : Fin (n+1) × K, (ginibreFrameTangentCoordinates x i)^4
  let s := ginibreFrameClosedTangentShiftSize (k:=k) (n:=n)
  let H (x : U) := c*((16:ℝ)^(p+1)*(Z x)^(p+1)+(4*L)^(p+1)*(s x)^(2*(p+1)))
  have hL : 0<L := by unfold L; positivity
  have hZ (x : U) : 0≤Z x := by unfold Z; positivity
  have hPoint (x : U) : F x≤H x := by
    by_cases hx : x∈V
    · have hQ := ginibreFrameClosedQuartic_le x hx
      have hZ' : ginibreFrameTangentClippedQuartic ε x≤Z x :=
        Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      have hε₂ : ε^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hε.le hε' 2
      have hs : 4*ε^2*L*(s x)^2≤4*L*(s x)^2 := by
        have h := mul_le_mul_of_nonneg_right hε₂ (show 0≤4*L*(s x)^2 by positivity)
        linarith only [show 4*ε^2*L*(s x)^2=ε^2*(4*L*(s x)^2) by ring,h]
      have hu : ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)≤
          d*(16*Z x+(4*L)*(s x)^2) := hQ.trans
        (mul_le_mul_of_nonneg_left (add_le_add (by gcongr) hs) hd.le)
      change V.indicator (fun x ↦ (ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))^(p+1)) x≤H x
      rw [Set.indicator_of_mem hx]
      refine (pow_le_pow_left₀ (ginibreFrameFieldQuartic_nonneg _) hu _).trans ?_
      rw [mul_pow]
      have ht := add_pow_le (show 0≤16*Z x by positivity)
        (show 0≤(4*L)*(s x)^2 by positivity) (p+1)
      rw [Nat.add_sub_cancel,mul_pow,mul_pow,← pow_mul] at ht
      exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by unfold H c; ring)
    · change V.indicator (fun x ↦ (ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))^(p+1)) x≤H x
      rw [Set.indicator_of_notMem hx]
      unfold H
      exact mul_nonneg (by unfold c; positivity)
        (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (hZ x) _))
          (mul_nonneg (by positivity) (pow_nonneg (ginibreFrameClosedTangentShiftSize_nonneg x) _)))
  have hF₀ (x : U) : 0≤F x := by
    change 0≤V.indicator (fun x ↦ (ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))^(p+1)) x
    by_cases hx : x∈V
    · rw [Set.indicator_of_mem hx]
      exact pow_nonneg (ginibreFrameFieldQuartic_nonneg _) _
    · rw [Set.indicator_of_notMem hx]
  have hFM : Measurable F :=
    ((measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField).pow_const
      (p+1)).indicator (measurableSet_ginibreFrameClippingBox ε)
  have hZp := hTangent b.mark_nonneg b.mark_bulk b.width_pos n
  have hSp := hShift b
  change Integrable (fun x : U ↦ (Z x)^(p+1)) μ ∧
    (∫ x : U, (Z x)^(p+1) ∂μ)≤A*(L/W^2)^(p+1) at hZp
  change Integrable (fun x : U ↦ (s x)^(2*(p+1))) μ ∧
    (∫ x : U, (s x)^(2*(p+1)) ∂μ)≤B/W^(2*(p+1)) at hSp
  have hHi : Integrable H μ :=
    (((hZp.1.const_mul ((16:ℝ)^(p+1))).add (hSp.1.const_mul ((4*L)^(p+1)))).const_mul c)
  have hFi : Integrable F μ := hHi.mono' hFM.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hF₀ x)]
    exact hPoint x)
  refine ⟨hFi,(integral_mono hFi hHi hPoint).trans ?_⟩
  change (∫ x, H x ∂μ)≤C*(L/W^2)^(p+1)
  unfold H
  rw [integral_const_mul,integral_add (hZp.1.const_mul _) (hSp.1.const_mul _),
    integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hZp.2 (by positivity))
    (mul_le_mul_of_nonneg_left hSp.2 (by positivity))) (by positivity : 0≤c)).trans_eq ?_
  unfold C
  rw [mul_pow 4 L,div_pow,pow_mul W 2 (p+1)]
  ring

end NHBandPoisson
