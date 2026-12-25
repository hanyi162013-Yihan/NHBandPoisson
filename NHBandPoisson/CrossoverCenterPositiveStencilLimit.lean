module

public import NHBandPoisson.CrossoverCenterScalarPositiveLag
public import NHBandPoisson.CrossoverWeightedPairLagLimit
public import NHBandPoisson.CrossoverRankOneQuadraticReferenceTrace

/-! Each positive stencil pair has a summable critical Gaussian limit
with the exact stationary scalar contraction. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

local notation "Entry" => ℤ × ℤ × ℚ

def crossoverCenterScalarPositiveStencilInfiniteLag (u v : Entry) (h : ℤ) : ℂ :=
  crossoverRankOneInfiniteFlatAugmentedInverse 0 false false (h+(v.2.1-u.1))*
    crossoverRankOneInfiniteFlatAugmentedInverse 0 false false ((u.2.1-v.1)-h)

theorem tendsto_crossoverCenterScalarPositiveStencilLag (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (u v : Entry) (h : ℤ) : Tendsto (fun n ↦ crossoverCenterScalarPositiveStencilLag (l:=l n) u v (Int.cast h))
      atTop (𝓝 (crossoverCenterScalarPositiveStencilInfiniteLag u v h)) := by
  have hInv (j : ℤ) := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag
    (by norm_num : (0:ℝ)<1) le_rfl (fun _ ↦ 0) 0 tendsto_const_nhds
    (by simp) (.of_forall (fun _ : ℕ ↦ by simp)) l hl (fun _ ↦ 0) false false j
  simpa only [crossoverCenterScalarPositiveStencilLag,crossoverCenterScalarPositiveStencilInfiniteLag,
    ginibreSiteEdgeLabel,Bool.false_eq_true,ite_false,zero_add,Int.cast_add,Int.cast_sub] using
    (hInv (h+(v.2.1-u.1))).mul (hInv ((u.2.1-v.1)-h))

theorem exists_crossoverCenterScalarPositiveStencilLag_geometric (u v : Entry) :
    ∃ C q : ℝ, 0<C ∧ 0<q ∧ q<1 ∧ ∀ l : ℕ, 3≤l+1 → ∀ h : Fin (l+1),
      ‖crossoverCenterScalarPositiveStencilLag u v h‖≤C*q^(cyclicBlockDistance h 0) := by
  obtain ⟨D,q,hD,hq,hq₁,hInv⟩ := exists_crossoverRankOneFlatInverse_entry_geometric (by norm_num : (0:ℝ)<1)
  let s := v.2.1-u.1
  refine ⟨D^2/(q^s.natAbs),q,by positivity,hq,hq₁,?_⟩
  intro l hl h
  let e : Fin (l+1) := h+Int.cast s
  let d : Fin (l+1) := Int.cast (u.2.1-v.1)-h
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  have he := hInv l hl 0 (by simp) false false e 0
  have hd := (hInv l hl 0 (by simp) false false d 0).trans
    (mul_le_of_le_one_right hD.le (pow_le_one₀ hq.le hq₁.le))
  change ‖G⁻¹ (.inr e) (.inr 0)‖≤_ at he
  change ‖G⁻¹ (.inr d) (.inr 0)‖≤D at hd
  have hDis := (cyclicBlockDistance_triangle h e 0).trans
    (Nat.add_le_add_right (cyclicBlockDistance_le_natAbs_of_shift h e s rfl) _)
  have hPow : q^(cyclicBlockDistance e 0)≤q^(cyclicBlockDistance h 0)/(q^s.natAbs) := by
    apply (le_div_iff₀ (pow_pos hq _)).mpr
    rw [← pow_add,add_comm]
    exact pow_le_pow_of_le_one hq.le hq₁.le hDis
  change ‖G⁻¹ (.inr e) (.inr 0)*G⁻¹ (.inr d) (.inr 0)‖≤_
  rw [norm_mul]
  refine (mul_le_mul he hd (norm_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hD.le) hD.le).trans_eq ?_
  ring

set_option maxHeartbeats 7500000 in
theorem tsum_crossoverCenterScalarPositiveStencilInfiniteLag (u v : Entry) (τ : ℝ)
    (hu : u.2.1-v.1∈Icc (-2:ℤ) 2) (hv : u.1-v.2.1∈Icc (-2:ℤ) 2) :
    (∑' h : ℤ, crossoverCenterScalarPositiveStencilInfiniteLag u v h*
      (crossoverScalarPairLagAverageLimit 0 τ h false false:ℂ)) =
      ((τ*(3*Real.sqrt 3/2)^3*crossoverScalarEdgeLagFactor (Real.sqrt 3-2)
        (u.2.1-v.1) (u.1-v.2.1):ℝ):ℂ) := by
  let s := Real.sqrt 3
  let r := s-2
  let V := 3*s/2
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0≤s := Real.sqrt_nonneg _
  have hr : |r|<1 := by
    unfold r
    rw [abs_lt]
    constructor <;> nlinarith only [hs,hs₀]
  have hI (j : ℤ) : crossoverRankOneInfiniteFlatAugmentedInverse 0 false false j = ((r^j.natAbs*V:ℝ):ℂ) := by
    simp [crossoverRankOneInfiniteFlatAugmentedInverse,crossoverRankOneInfiniteFlatEdgeInverse,
      crossoverScalarARParameter_critical,crossoverScalarInfiniteVariance_critical,r,V,s]
  have hCov (j : ℤ) : (crossoverScalarPairLagAverageLimit 0 τ j false false:ℂ) = ((τ*(r^j.natAbs*V):ℝ):ℂ) := by
    simp [crossoverScalarPairLagAverageLimit,crossoverScalarARParameter_critical,
      crossoverScalarInfiniteVariance_critical,r,V,s]
  have hTerm (j : ℤ) : crossoverCenterScalarPositiveStencilInfiniteLag u v j *
      (crossoverScalarPairLagAverageLimit 0 τ j false false:ℂ) =
      ((τ*V^3*r^crossoverScalarEdgeLagDegree (u.2.1-v.1) (u.1-v.2.1) j:ℝ):ℂ) := by
    unfold crossoverCenterScalarPositiveStencilInfiniteLag crossoverScalarEdgeLagDegree
    have hAbs : (u.1-v.2.1-j).natAbs=(j+(v.2.1-u.1)).natAbs := by
      rw [show u.1-v.2.1-j= -(j+(v.2.1-u.1)) by abel, Int.natAbs_neg]
    rw [hI,hI,hCov,hAbs]
    simp only [pow_add]
    push_cast
    ring
  simp_rw [hTerm]
  rw [← Complex.ofReal_tsum,tsum_mul_left,tsum_crossoverScalarEdgeLagKernel hr hu hv]

set_option maxHeartbeats 8000000 in
theorem tendsto_integral_norm_crossoverCenterPositiveStencilLagGaussian (l : ℕ→ℕ)
    (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop) {τ : ℝ}
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (u v : Entry)
    (hu : u.2.1-v.1∈Icc (-2:ℤ) 2) (hv : u.1-v.2.1∈Icc (-2:ℤ) 2) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ∫ x, ‖crossoverWeightedPairLagSum (w n) (W n)
      (crossoverCenterScalarPositiveStencilLag (l:=l n) u v) 0 false false x-
        ((τ*(3*Real.sqrt 3/2)^3*crossoverScalarEdgeLagFactor (Real.sqrt 3-2)
          (u.2.1-v.1) (u.1-v.2.1):ℝ):ℂ)‖ ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  obtain ⟨C,q,hC,hq,hq₁,hGeo⟩ := exists_crossoverCenterScalarPositiveStencilLag_geometric u v
  have hBound : ∀ᶠ n in atTop, ∀ h : Fin (l n+1),
      ‖crossoverCenterScalarPositiveStencilLag u v h‖≤C*q^(cyclicBlockDistance h 0) := by
    filter_upwards [hl.eventually_ge_atTop 2] with n hn
    exact hGeo (l n) (by omega)
  have h := tendsto_integral_norm_crossoverWeightedPairLagSum_sub
    (by norm_num : (0:ℝ)<1) le_rfl le_rfl (by norm_num : (0:ℝ)≤1-1)
    (fun _ ↦ 0) W tendsto_const_nhds (by simp) l hl hW hAspect
    (fun n ↦ crossoverCenterScalarPositiveStencilLag (l:=l n) u v)
    (crossoverCenterScalarPositiveStencilInfiniteLag u v) hC.le hq.le hq₁ hBound
    (tendsto_crossoverCenterScalarPositiveStencilLag l hl u v) 0 false false
  simpa only [add_zero,tsum_crossoverCenterScalarPositiveStencilInfiniteLag u v τ hu hv] using h

end NHBandPoisson
