module

public import NHBandPoisson.PoissonSwitchBridgeExtremePairLaw

/-! Pairing successive terms writes the unequal-level bridge probability
using the sum of the upper and lower thresholds as the interval width. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 6000000 in
theorem poissonSwitchBridgeAsymmetricExceedance_eq_paired_series
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let S := u+v
    let g (x : ℝ) := Real.exp (-(2*x^2)/poissonSwitchVarianceRate)
    poissonSwitchBridgeAsymmetricExceedance u v =
      ∑' k : ℕ, (g (u+(k:ℝ)*S)+g (v+(k:ℝ)*S)-2*g (((k+1:ℕ):ℝ)*S)) := by
  intro S g
  let a := (u+v)/2
  let c := (u-v)/2
  let q := poissonSwitchBridgeCenteredAlternationWeight a
  let F (n : ℕ) := (-1:ℝ)^n*(q c n+q (-c) n)
  have hC : |c| < a := by dsimp [c,a]; exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hS : Summable F :=
    ((summable_poissonSwitchBridgeCenteredAlternationWeight hC).add
      (summable_poissonSwitchBridgeCenteredAlternationWeight (by simpa only [abs_neg] using hC))).alternating
  have hEvenS : Summable (fun k : ℕ ↦ F (2*k)) :=
    hS.comp_injective (by intro i j hij; change 2*i = 2*j at hij; omega)
  have hOddS : Summable (fun k : ℕ ↦ F (2*k+1)) :=
    hS.comp_injective (by intro i j hij; change 2*i+1 = 2*j+1 at hij; omega)
  change (∑' n, F n) = _
  rw [← tsum_even_add_odd hEvenS hOddS,← hEvenS.tsum_add hOddS]
  apply tsum_congr
  intro k
  have hEven (j : ℕ) : (-1:ℝ)^(2*j) = 1 := by rw [pow_mul]; norm_num
  have hOdd : (-1:ℝ)^(2*k+1) = -1 := by rw [pow_succ,hEven,one_mul]
  have hShift : 2*k+1+1 = 2*(k+1) := by omega
  have hUp : bridgeAlternatingEndpointCenter c a (2*k+1) = 2*(u+(k:ℝ)*S) := by
    unfold bridgeAlternatingEndpointCenter
    rw [hOdd]
    push_cast
    dsimp [c,a,S]
    ring
  have hDown : bridgeAlternatingEndpointCenter (-c) a (2*k+1) = 2*(v+(k:ℝ)*S) := by
    unfold bridgeAlternatingEndpointCenter
    rw [hOdd]
    push_cast
    dsimp [c,a,S]
    ring
  have hBoth (b : ℝ) : bridgeAlternatingEndpointCenter b a (2*k+1+1) = 2*(((k+1:ℕ):ℝ)*S) := by
    unfold bridgeAlternatingEndpointCenter
    rw [hShift,hEven]
    push_cast
    dsimp [a,S]
    ring
  have hWeight {b x : ℝ} {n : ℕ} (h : bridgeAlternatingEndpointCenter b a (n+1) = 2*x) :
      q b n = g x := by
    dsimp [q,poissonSwitchBridgeCenteredAlternationWeight,g]
    rw [h]
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
  dsimp only [F]
  rw [hEven,hOdd,hWeight hUp,hWeight hDown,hWeight (hBoth c),hWeight (hBoth (-c))]
  ring

end NHBandPoisson.PlanarPoissonSample
