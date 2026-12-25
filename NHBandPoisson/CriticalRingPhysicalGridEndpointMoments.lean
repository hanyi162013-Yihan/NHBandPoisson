module

public import NHBandPoisson.CriticalRingPhysicalGridZoom
public import NHBandPoisson.CriticalRingWindowMassIncrements
public import NHBandPoisson.RingDiscreteMassMeanIncrementEnergy

/-! Endpoint moments on the actual finite ring are uniformly bounded
even along the shrinking-arc diagonal. The backward bound follows
from the finite physical reflection symmetry. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem unitDyadicGridInterpolateCLM_apply_grid (m : ℕ) (x : Fin (2^m+1) → ℝ)
    (i : Fin (2^m+1)) :
    unitDyadicGridInterpolateCLM m x (unitDyadicGrid m i) = x i := by
  change unitDyadicLinearInterpolant m (fun t ↦ x (unitDyadicIndex m t)) (unitDyadicGrid m i) = _
  rw [unitDyadicLinearInterpolant_eq]
  have hTime : (2:ℝ)^m*(unitDyadicGrid m i:ℝ) = (i.val:ℝ) := by
    rw [unitDyadicGrid_val]
    field_simp
  rw [hTime,Nat.floor_natCast,sub_self,sub_zero,one_mul,zero_mul,add_zero]
  unfold clampedDyadicGrid
  rw [unitDyadicIndex_grid]
  congr 1
  apply Fin.ext
  exact min_eq_left (by omega)

def criticalRingGridEndpointSite (L : ℕ) [NeZero L] (j : ℕ) : Fin L :=
  criticalRingZoomGridSite L j (Fin.last (2^j))

theorem blockCoordinate_criticalRingGridEndpointSite_le (L : ℕ) [NeZero L] (j : ℕ) :
    blockCoordinate (criticalRingGridEndpointSite L j) ≤ (criticalRingZoomRadius j:ℝ) := by
  let q := criticalRingZoomRadius j
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hT : unitIntervalScaledTime q (unitDyadicGrid j (Fin.last (2^j))) = q := by
    rw [unitDyadicGrid_last]
    exact Subtype.ext (by change (q:ℝ)*1 = q; ring)
  have h : criticalRingGridEndpointSite L j = quadraticRingLowerSite L (NeZero.pos L) q := by
    unfold criticalRingGridEndpointSite criticalRingZoomGridSite
    rw [hT]
  rw [h]
  change ((min ⌊(L:ℝ)*(q:ℝ)⌋₊ (L-1):ℕ):ℝ)/(L:ℝ) ≤ q
  apply (div_le_iff₀ hL).mpr
  rw [mul_comm (q:ℝ)]
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hL.le q.2.1))

def criticalRingGridEndpointIncrement (L : ℕ) [NeZero L] (j : ℕ) (forward : Bool)
    (x : Fin L → ℝ) : ℝ :=
  let b := criticalRingGridEndpointSite L j
  (x (if forward then b else -b)-x 0)/Real.sqrt (criticalRingZoomRadius j:ℝ)

theorem continuous_criticalRingGridEndpointIncrement (L : ℕ) [NeZero L] (j : ℕ) (forward : Bool) :
    Continuous (criticalRingGridEndpointIncrement L j forward) := by
  let b := criticalRingGridEndpointSite L j
  let i : Fin L := if forward then b else -b
  exact ((continuous_apply i).sub (continuous_apply (0:Fin L))).div_const _

theorem criticalRingGridMassVectorZoom_endpoint (L : ℕ) [NeZero L] (j : ℕ) (x : Fin L → ℝ) :
    let p := criticalRingGridMassVectorZoom L j x
    (p.1 1,p.2 1) =
      (criticalRingGridEndpointIncrement L j true x,criticalRingGridEndpointIncrement L j false x) := by
  intro p
  unfold p criticalRingGridMassVectorZoom criticalRingGridEndpointIncrement criticalRingGridEndpointSite
  rw [← unitDyadicGrid_last j,unitDyadicGridInterpolateCLM_apply_grid,unitDyadicGridInterpolateCLM_apply_grid]
  rfl

theorem integrable_criticalRingGridEndpointIncrement_abs_pow
    (W L : ℕ) [NeZero L] (left : Bool) (U : Set ℂ) (j p : ℕ) (forward : Bool) :
    Integrable (fun x ↦ |criticalRingGridEndpointIncrement L j forward x|^p)
      (ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ)) := by
  let r := Real.sqrt (criticalRingZoomRadius j:ℝ)
  let b := criticalRingGridEndpointSite L j
  let a := if forward then b else -b
  refine Integrable.of_bound
    ((continuous_criticalRingGridEndpointIncrement L j forward).abs.fun_pow p).aestronglyMeasurable
    ((2*(L:ℝ)/r)^p) ?_
  filter_upwards [ae_ringWindowPhysicalBlockMassProbability_abs_sub_one_le_length W L left U] with x hx
  have hr : 0 < r := Real.sqrt_pos.mpr (criticalRingZoomRadius_pos j)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ p
  change |(x a-x 0)/r| ≤ 2*(L:ℝ)/r
  rw [abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  rw [show x a-x 0 = (x a-1)-(x 0-1) by ring]
  exact (abs_sub _ _).trans ((add_le_add (hx a) (hx 0)).trans_eq (by ring))

theorem exists_eventually_integral_criticalRingGridEndpointIncrement_abs_pow_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (p : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, ∀ left forward : Bool,
      (∫ x, |criticalRingGridEndpointIncrement (k n+1) j forward x|^p
        ∂(ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
          Measure (Fin (k n+1) → ℝ))) ≤ C := by
  by_cases hp : p = 0
  · subst p
    exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ _ ↦ by simp⟩
  have hp₀ : 0 < p := Nat.pos_of_ne_zero hp
  obtain ⟨C,hC,hInc⟩ := exists_eventually_integral_abs_physicalRingMassIncrement_pow_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius U hU hSub hCount p hp₀
  refine ⟨C,hC,?_⟩
  filter_upwards [hInc] with n hn j left forward
  let L := k n+1
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let μ := (ringWindowPhysicalBlockMassProbability (m n+2) L left (U n) : Measure (Fin L → ℝ))
  let b := criticalRingGridEndpointSite L j
  let d := (criticalRingZoomRadius j:ℝ)
  let s := Real.sqrt d
  have hs : 0 < s := Real.sqrt_pos.mpr (criticalRingZoomRadius_pos j)
  have hD : dist (quadraticRingSiteTime b) (quadraticRingSiteTime (0:Fin L)) = blockCoordinate b := by
    change |blockCoordinate b-blockCoordinate (0:Fin L)| = _
    rw [show blockCoordinate (0:Fin L) = 0 by simp [blockCoordinate],sub_zero,
      abs_of_nonneg (by unfold blockCoordinate; positivity)]
  let F (x : Fin L → ℝ) := |criticalRingGridEndpointIncrement L j true x|^p
  have hF : Measurable F := ((continuous_criticalRingGridEndpointIncrement L j true).abs.fun_pow p).measurable
  have hBound : (∫ x, F x ∂μ) ≤ C := by
    have h := hn b 0 left
    change (∫ x, |x b-x 0|^p ∂μ) ≤ C*(Real.sqrt (dist (quadraticRingSiteTime b) (quadraticRingSiteTime (0:Fin L))))^p at h
    rw [hD] at h
    have he (x : Fin L → ℝ) : F x = |x b-x 0|^p/s^p := by
      change |(x b-x 0)/s|^p = _
      rw [abs_div,abs_of_pos hs,div_pow]
    simp_rw [he,integral_div]
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (blockCoordinate_criticalRingGridEndpointSite_le L j)) p) hC.le)
  cases forward
  · let S := reflectBlockMassVector (L := L)
    have hS : Measurable S := measurable_reflectBlockMassVector L
    have hPres : μ.map S = μ := congrArg ProbabilityMeasure.toMeasure
      (ringWindowPhysicalBlockMassProbability_map_reflect (W := m n+2) (L := L) left (hU n))
    have he (x : Fin L → ℝ) : |criticalRingGridEndpointIncrement L j false x|^p = F (S x) := by
      change |(x (-b)-x 0)/s|^p = |(x (-b)-x (-0))/s|^p
      rw [neg_zero]
    change (∫ x, |criticalRingGridEndpointIncrement L j false x|^p ∂μ) ≤ C
    simp_rw [he]
    rw [← integral_map hS.aemeasurable hF.aestronglyMeasurable,hPres]
    exact hBound
  · exact hBound

end NHBandPoisson
