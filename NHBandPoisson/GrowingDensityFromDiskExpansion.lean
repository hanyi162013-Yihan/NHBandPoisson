module

public import NHBandPoisson.GrowingDensityReferenceRing
public import NHBandPoisson.GrowingDensityFiniteRingRate
public import NHBandPoisson.GrowingDensityAnnulusScales
public import NHBandPoisson.PoissonGrowingWidthDensity
public import NHBandPoisson.OpenShortPathSecondMoment

/-! Step 6 of the v64 appendix converts the disk expansion on the exact
comparison rings to the infinite-volume point density rate. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology ENNReal

namespace NHBandPoisson

/-- The disk expansion and the bounded slope of its first correction. -/
def GrowingWidthRingDiskExpansion : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ K>0,
    ∃ κ≥K, ∃ A≥0, ∃ B≥0, ∃ χ : ℝ→ℝ,
      (∀ a∈Icc 0 (1-δ/2),∀ b∈Icc 0 (1-δ/2),|χ b-χ a|≤B*|b-a|) ∧
      ∀ᶠ W : ℕ in atTop, ∀ q∈Icc 0 (1-δ/2),
        |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) q-(q+χ q/W)|≤
          A*(q*(W:ℝ)^(-(41/40:ℝ))+(W:ℝ)⁻¹^5)

theorem growingWidthBulkDensityRate_of_ringDiskExpansion (h : GrowingWidthRingDiskExpansion) :
    GrowingWidthBulkDensityRate bulkMeanDensityLimit := by
  intro δ hδ hδ'
  obtain ⟨K₀,hK₀,E,hE,hError⟩ := exists_growingDensityReferenceRing_density_error hδ hδ'
  obtain ⟨C,hC,P,_,_,_,_,hUpper,_,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  let K := max K₀ (P/8)
  have hK : 0<K := hK₀.trans_le (le_max_left _ _)
  obtain ⟨κ,hκ,A,hA,B,hB,χ,hχ,hExp⟩ := h δ hδ hδ' K hK
  have hκ₀ : 0<κ := hK.trans_le hκ
  have hPK : P≤8*κ := by
    have hAux := (le_max_right K₀ (P/8)).trans hκ
    linarith
  let L := growingDensityReferenceRingBlocks κ
  let U := 8*κ+12/Real.log 2
  have hU : 0<U := by
    unfold U
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hκ₀)
      (div_nonneg (by norm_num) (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  have hBounds {W : ℕ} (hW : 0<W) :
      6≤L W ∧ P*((W:ℝ)*Real.log (2*(W:ℝ)))≤(L W:ℝ) ∧
        (L W:ℝ)≤U*((W:ℝ)*Real.log (2*(W:ℝ))) := by
    obtain ⟨hL,hLow,hHigh⟩ := growingDensityReferenceRingBlocks_bounds hκ₀ hW
    have hw : (1:ℝ)≤W := by exact_mod_cast Nat.succ_le_iff.mpr hW
    have hLog : 0≤Real.log (2*(W:ℝ)) := Real.log_nonneg (by linarith)
    exact ⟨hL,(mul_le_mul_of_nonneg_right hPK (by positivity)).trans hLow,hHigh⟩
  let T := Real.sqrt U*Real.sqrt ((2:ℝ)^(3/200:ℝ))
  have hVariation := eventually_growingDensityAnnulusWidth_mul_sqrt_size_le L hU
    ((eventually_gt_atTop 0).mono fun _ hW ↦ (hBounds hW).2.2)
  have hPow : Tendsto (fun W : ℕ ↦ (W:ℝ)^(-(1/200:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/200)).comp tendsto_natCast_atTop_atTop
  have hSmall : ∀ᶠ W : ℕ in atTop, T*(W:ℝ)^(-(1/200:ℝ))<δ/16 := by
    have hv : Tendsto (fun W : ℕ ↦ T*(W:ℝ)^(-(1/200:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hPow.const_mul T
    exact hv.eventually (gt_mem_nhds (by positivity : 0<δ/16))
  let g := Real.sqrt (1-δ/2)-Real.sqrt (1-δ)
  have hg : 0<g := sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have hRadius := tendsto_growingDensityAnnulusWidth_zero.eventually (gt_mem_nhds hg)
  let D := Real.pi*(992*Real.exp 24/3)*C*8/δ
  have hD : 0≤D := by unfold D; positivity
  refine ⟨1+(B+4*A)+D*T+Real.pi*E,by positivity,?_⟩
  filter_upwards [hExp,eventually_gt_atTop 0,hVariation,hSmall,hRadius] with W hExp hW hVariation hSmall hRadius
  intro z hz
  let w := (W:ℝ)
  let s := growingDensityAnnulusWidth W
  let p := w^(-(1/200:ℝ))
  have hw₀ : 0<w := by unfold w; positivity
  have hw : 1≤w := by unfold w; exact_mod_cast Nat.succ_le_iff.mpr hW
  have hs : 0<s := Real.rpow_pos_of_pos hw₀ _
  obtain ⟨hL,hLow,_⟩ := hBounds hW
  have hm : 0<Real.sqrt ((W*L W:ℕ):ℝ) := by positivity
  have hsSmall : s≤δ/(16*Real.sqrt ((W*L W:ℕ):ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hP : s*Real.sqrt ((W*L W:ℕ):ℝ)<δ/16 := hVariation.trans_lt hSmall
    nlinarith only [hP]
  have hx : ‖z‖≤Real.sqrt (1-δ) :=
    (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr (show ‖z‖^2≤1-δ from hz)
  have hx₁ : ‖z‖≤1 := hx.trans (by
    have hSqrt : Real.sqrt (1-δ)≤Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    simpa only [Real.sqrt_one] using hSqrt)
  have hy : ‖z‖+s≤Real.sqrt (1-δ/2) := by
    change s<g at hRadius
    unfold g at hRadius
    linarith
  let q₀ := ‖z‖^2
  let q₁ := (‖z‖+s)^2
  have hq₁ : q₁∈Icc 0 (1-δ/2) := ⟨sq_nonneg _,
    (Real.le_sqrt (by positivity) (by linarith)).mp hy⟩
  have hqq : q₀≤q₁ := pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right hs.le) _
  have hq₀ : q₀∈Icc 0 (1-δ/2) := ⟨sq_nonneg _,hqq.trans hq₁.2⟩
  have hPexp : ∀ q∈({q₀,q₁}:Set ℝ),
      |ringSpectralDiskFraction W (L W) q-(q+χ q/W)|≤A*(q*w^(-(41/40:ℝ))+w⁻¹^5) := by
    intro q hq
    rcases hq with rfl | rfl
    · exact hExp _ hq₀
    · exact hExp _ hq₁
  have hSlope : |χ q₁-χ q₀|≤B*(q₁-q₀) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hqq)] using hχ _ hq₀ _ hq₁
  have hUpper' : ∀ u∈bulk (δ/2), (finiteRingDensity W (L W) u).toReal≤C :=
    hUpper W (L W) hW hL (by simpa only [mul_assoc] using hLow)
  have hRing := abs_pi_mul_finiteRingDensity_sub_one_le_of_diskExpansion hW (by omega : 4≤L W)
    hδ hδ' hA (Real.rpow_nonneg hw₀.le _) hs hsSmall hUpper' χ z hz hPexp hSlope
  have hAnn := growingDensityAnnulus_error_bound hW hx₁ hA hB
  have hAnn' : (B+4*A)*w^(-(1/80:ℝ))≤(B+4*A)*p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (by norm_num)) (by positivity)
  have hV : D*s*Real.sqrt ((W*L W:ℕ):ℝ)≤D*(T*p) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hVariation hD
  let d := (finiteRingDensity W (L W) z).toReal
  let ν := bulkMeanDensityLimit W z
  have hRef : |d-ν|≤E*w⁻¹^5 := hError κ ((le_max_left _ _).trans hκ) W hW z hz
  have hRefPow : w⁻¹^5≤p := by
    rw [show w⁻¹^5=w^(-(5:ℝ)) by
      rw [Real.rpow_neg hw₀.le,show (5:ℝ)=((5:ℕ):ℝ) from rfl,Real.rpow_natCast,inv_pow]]
    exact Real.rpow_le_rpow_of_exponent_le hw (by norm_num)
  change |Real.pi*ν-1|≤(1+(B+4*A)+D*T+Real.pi*E)*p
  calc
    _ ≤ |Real.pi*ν-Real.pi*d|+|Real.pi*d-1| := abs_sub_le _ _ _
    _ = Real.pi*|d-ν|+|Real.pi*d-1| := by rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos,abs_sub_comm ν d]
    _ ≤ Real.pi*(E*p)+((B+4*A)*p+D*(T*p)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hRef.trans (mul_le_mul_of_nonneg_left hRefPow hE.le)) Real.pi_pos.le
      · exact hRing.trans (add_le_add (hAnn.trans hAnn') hV)
    _ ≤ _ := by nlinarith only [Real.rpow_nonneg hw₀.le (-(1/200:ℝ))]

end NHBandPoisson
