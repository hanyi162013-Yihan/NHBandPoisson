module

public import NHBandPoisson.PoissonBufferCost

/-! Conditioning on exterior rows. A positive configuration witnessing the
event suffices to lower-bound the local denominator on its entire fiber. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


def probeBufferUnit (W : ℕ) (D : ℝ) : ℝ :=
  probeBufferBase W * ((1/(W:ℝ))^3 * (Real.exp (-3*D)/3))

def probeBufferDenom (W : ℕ) (D : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(8*(W:ℝ))) * (probeBufferUnit W D)^m

def probeBufferPenalty (W : ℕ) (D ε : ℝ) (m : ℕ) : ℝ :=
  ((Real.exp (2*D)*(1+3*(W:ℝ)))^m / probeBufferDenom W D m) *
    (8*Real.exp (-(W:ℝ)*ε^2/16))^m

theorem probeBuffer_weight_nonneg (hW : 2≤W)
    (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q D : ℝ)
    (hq : 0≤q) (hq' : q≤1) (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r) :
    0 ≤ growingDensityPinnedWindowWeight W r transverse κ q y R x := by
  apply mul_nonneg _ (growingDensityPinnedWindowFactor_bounds hW r transverse κ q D hq hq' hD y hy R x hx).1
  exact Finset.prod_nonneg fun i _ ↦ mul_nonneg
    (by unfold kernelPoissonWeight; positivity) (kernelMultinomialWeight_nonneg _ _)

set_option maxHeartbeats 800000 in
theorem probeBuffer_allBad_event (hW : 2≤W)
    (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D ε : ℝ)
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hD : 0≤D) (hδW : 12≤δ*(W:ℝ))
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (R : Finset (Fin (n+1))) (good : KernelFullTable n → Prop) [DecidablePred good]
    (hDen : ∀ x∈growingDensityPinnedFeasibleTables W r, good x →
      0 < growingDensityPinnedFixedSignTableWeight W r transverse κ q y x →
      probeBufferDenom W D R.card ≤
        ∑ z∈growingDensityPinnedExteriorFiber W r R x,
          growingDensityPinnedWindowWeight W r transverse κ q y R z)
    (hε : 0≤ε) (hε' : ε≤2) (hεW : 2≤(W:ℝ)*ε) :
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if good z ∧ ∀ i : ↥R, kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i.val)
      then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤
        probeBufferPenalty W D ε R.card := by
  classical
  let S := growingDensityPinnedFeasibleTables W r
  let key := growingDensityPinnedExteriorKey R
  let raw := growingDensityPinnedFixedSignTableWeight W r transverse κ q y
  let Z := growingDensityPinnedFixedSignTableNormalizer W r transverse κ q y
  let bad (z : KernelFullTable n) := ∀ i : ↥R, kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i.val)
  let F := fun z ↦ if good z ∧ bad z then raw z else 0
  let C := probeBufferPenalty W D ε R.card
  have hW₀ : 0<W := by omega
  have hq₁ : q<1 := by linarith
  have hZN := growingDensityPinnedFixedSignTableNormalizer_lower hW r transverse κ q δ D hq hδ hq' hδW hD y hy
  have hZ : 0<Z := (by unfold growingDensityPinnedFixedSignNormalizerLower; positivity :
    0<growingDensityPinnedFixedSignNormalizerLower W n δ D).trans_le hZN
  have hC : 0≤C := by unfold C probeBufferPenalty probeBufferDenom probeBufferUnit probeBufferBase; positivity
  have hRaw (z : KernelFullTable n) (hz : z∈S) : 0≤raw z := by
    have h := (growingDensityPinnedFixedSignTableProbability_bounds hW r transverse κ q δ D
      hq hδ hq' hδW hD y hy z hz).1
    change 0≤raw z/Z at h
    simpa only [zero_mul] using (le_div_iff₀ hZ).mp h

  have hDenPos : 0 < probeBufferDenom W D R.card := by
    unfold probeBufferDenom probeBufferUnit probeBufferBase
    positivity
  have hF (x : KernelFullTable n) (hx : x∈S) :
      (∑ z∈growingDensityPinnedExteriorFiber W r R x,F z)≤
        C*(∑ z∈growingDensityPinnedExteriorFiber W r R x,raw z) := by
    let T := growingDensityPinnedExteriorFiber W r R x
    let J := ∑ z∈T,raw z
    let L := growingDensityPinnedWindowWeight W r transverse κ q y R
    let E := growingDensityPinnedWindowWeight W r transverse κ q y Rᶜ x
    let U := (Real.exp (2*D)*(1+3*(W:ℝ)))^R.card
    have ht (z : KernelFullTable n) (hz : z∈T) : 0≤raw z :=
      hRaw z ((mem_growingDensityPinnedExteriorFiber W r R x z).mp hz).1
    have hJ : 0≤J := Finset.sum_nonneg ht
    change (∑ z∈T,F z)≤C*J
    by_cases ha : ∃ z∈T,good z ∧ 0<raw z
    · obtain ⟨z,hz,hg,hp⟩ := ha
      have hf : growingDensityPinnedExteriorFiber W r R z = T := by
        have he : key z=key x := by
          rw [show T=growingDensityPinnedExteriorFiber W r R x from rfl,
            growingDensityPinnedExteriorFiber_eq_filter] at hz
          exact (Finset.mem_filter.mp hz).2
        unfold T
        rw [growingDensityPinnedExteriorFiber_eq_filter,growingDensityPinnedExteriorFiber_eq_filter]
        simp only [key] at he
        rw [he]
      have hDen' := hDen z ((mem_growingDensityPinnedExteriorFiber W r R x z).mp hz).1 hg hp
      rw [hf] at hDen'
      have hJP : 0<J := hp.trans_le (Finset.single_le_sum ht hz)
      have hExt : E ≠ 0 := by
        have h : raw z=L z*E :=
          growingDensityPinnedFixedSignTableWeight_eq_window_mul_exterior W r transverse κ q y R x z hz
        intro he
        rw [h,he,mul_zero] at hp
        exact lt_irrefl _ hp
      apply (div_le_iff₀ hJP).mp
      rw [Finset.sum_div]
      calc
        _ ≤ ∑ u∈T, U/probeBufferDenom W D R.card *
            (if bad u then growingDensityPinnedWindowReferenceProduct W r q R u else 0) := by
          apply Finset.sum_le_sum
          intro u hu
          have hu' := ((mem_growingDensityPinnedExteriorFiber W r R x u).mp hu).1
          have hRef : 0≤growingDensityPinnedWindowReferenceProduct W r q R u := by
            exact Finset.prod_nonneg fun i _ ↦ mul_nonneg
              (by unfold kernelPoissonWeight; positivity) (kernelMultinomialWeight_nonneg _ _)
          by_cases h : good u ∧ bad u
          · rw [show F u=raw u from ite_eq_left h,ite_eq_left h.2]
            have huB := growingDensityPinnedWindowFactor_bounds hW r transverse κ q D hq hq₁.le hD y hy R u hu'
            have he : raw u/J=L u/(∑ v∈T,L v) :=
              growingDensityPinnedFixedSignTableProbability_conditioned_exterior W r transverse κ q y R x u hu hExt
            rw [he,mul_comm (U/_),show L u = growingDensityPinnedWindowReferenceProduct W r q R u *
              growingDensityPinnedWindowFactor W r transverse κ q y R u from rfl,mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div₀ (by unfold U; positivity) huB.2 hDenPos hDen') hRef
          · rw [show F u=0 from ite_eq_right h,zero_div]
            exact mul_nonneg (by unfold U; positivity) (by split <;> positivity)
        _ ≤ C := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (probeBuffer_reference_allBad hW₀ r q ε hq hq₁.le hε hε' hεW R x)
            (by unfold U; positivity)
    · refine le_trans (b:=0) (Finset.sum_nonpos ?_) (mul_nonneg hC hJ)
      intro z hz
      unfold F
      split
      · rename_i hg
        exact le_of_not_gt fun hp ↦ ha ⟨z,hz,hg.1,hp⟩
      · exact le_rfl
  have hSum : (∑ z∈S,F z)≤C*Z := by
    let T := S.image key
    have hMap : ∀ x∈S, key x∈T := fun x hx ↦ Finset.mem_image_of_mem key hx
    dsimp only [Z,growingDensityPinnedFixedSignTableNormalizer]
    rw [← Finset.sum_fiberwise_of_maps_to hMap F,← Finset.sum_fiberwise_of_maps_to hMap raw,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    have hh := hF x hx
    rw [growingDensityPinnedExteriorFiber_eq_filter W r R x] at hh
    exact hh
  have he : (∑ z∈S,if good z ∧ bad z then
      growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) =
        (∑ z∈S,F z)/Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    unfold F growingDensityPinnedFixedSignTableProbability
    split <;> simp [raw,Z]
  change (∑ z∈S,if good z ∧ bad z then
    growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0)≤C
  rw [he]
  exact (div_le_iff₀ hZ).mpr hSum

end NHBandPoisson

