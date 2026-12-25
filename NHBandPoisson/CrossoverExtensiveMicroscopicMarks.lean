module

public import NHBandPoisson.CrossoverExtensiveMarkedStability
public import NHBandPoisson.CrossoverMarkedRadialTraceCancellation

/-! On the regular chart the extensive determinant is insensitive to
traceless spectral marks at the critical scale. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

set_option maxHeartbeats 5000000 in
theorem tendsto_crossoverExtensiveMicroscopicMarks_ratio
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ) {δ B T : ℝ}
    (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hB : 0≤B) (hT : 0≤T)
    (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (g h S : ∀ n,J[l n]→M) (y : ∀ n,J[l n]→U)
    (σ η : ℕ→ℝ) (hσ : Tendsto σ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,0≤σ n ∧ (l n+1:ℝ)*σ n≤T) :
    let z n j := a n+(σ n:ℂ)*d j
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let G n := ginibreRingGaugedAugmented (g n) (h n)
      (fun i ↦ S n i-ginibreRingRadialShift (fun _ ↦ a n) (y n) i) (y n) (a n)
    let G' n := ginibreRingGaugedAugmented (g n) (h n)
      (fun i ↦ S n i-ginibreRingRadialShift (z n) (y n) i) (y n) (a n)
    (∀ᶠ n in atTop,IsUnit (G n).det ∧ ‖(G n)⁻¹‖≤B) →
    Tendsto (fun n ↦ ‖(G n)⁻¹-(F₀ n)⁻¹‖) atTop (𝓝 0) →
    (∀ᶠ n in atTop,0≤η n ∧ (∀ j,‖z n j‖≤1) ∧
      ∀ i,IsUnit (ginibreRingRadialAngularFactor (y n) i).det ∧
        ‖(ginibreRingRadialAngularFactor (y n) i)⁻¹-1‖≤η n) →
    Tendsto (fun n ↦ (G' n).det/(G n).det) atTop (𝓝 1) := by
  intro z F₀ G G' hG hFreeze hChart
  let L n := (l n+1:ℝ)
  let D n i := ginibreRingRadialShift (fun _ ↦ a n) (y n) i-ginibreRingRadialShift (z n) (y n) i
  let b := ‖(Matrix.diagonal d)‖
  let η' n := (k+1:ℝ)*(2*T*b*η n+2*T*b^2*σ n)
  let B' := max B (4*T*b)
  have hb : 0≤b := norm_nonneg _
  have ha' (n : ℕ) : ‖a n‖≤1 := by nlinarith only [ha n,hδ,norm_nonneg (a n)]
  have hη' : Tendsto η' atTop (𝓝 0) := by
    simpa only [η',mul_zero,add_zero] using ((hη.const_mul (2*T*b)).add (hσ.const_mul (2*T*b^2))).const_mul (k+1:ℝ)
  have hD : ∀ᶠ n in atTop,∀ i,‖D n i‖≤B'/L n ∧ ‖(D n i).trace‖≤η' n/L n := by
    filter_upwards [hScale,hChart,hη.eventually_le_const zero_lt_one] with n hn hc hη₁ i
    have hL : 0<L n := by unfold L; positivity
    have hσ' : σ n≤T/L n := (le_div_iff₀ hL).mpr (by rw [mul_comm]; exact hn.2)
    have hOff (j : F) : ‖z n j-a n‖≤σ n*b := by
      unfold z
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn.1]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Matrix.diagonal_apply_eq] using norm_entry_le_ginibreL2OperatorNorm (Matrix.diagonal d) j j) hn.1
    let Γ := (ginibreRingRadialAngularFactor (y n) i)⁻¹
    have hΓ : ‖Γ‖≤2 := by
      have h := norm_add_le (Γ-1) (1:M)
      rw [sub_add_cancel,norm_one] at h
      exact h.trans ((add_le_add (hc.2.2 i).2 le_rfl).trans (by linarith only [hη₁]))
    have hNorm := norm_ginibreRing_shiftedRadial_sub_markless_le (a n) (z n) (y n) i (hc.2.2 i).1
      (ha' n) hc.2.1 (mul_nonneg hn.1 hb) hOff
    have hTrace := norm_trace_ginibreRing_shiftedRadial_sub_markless_le (a n) d hd (σ n) (y n) i (hc.2.2 i).1
    change ‖(ginibreRingRadialShift (z n) (y n) i-ginibreRingRadialShift (fun _ ↦ a n) (y n) i).trace‖≤
      (k+1:ℝ)*(2 * |σ n| *‖a n‖*b*‖Γ-1‖+(σ n)^2*b^2*‖Γ‖) at hTrace
    rw [abs_of_nonneg hn.1] at hTrace
    constructor
    · unfold D
      rw [norm_sub_rev]
      refine hNorm.trans ?_
      calc
        _ ≤ 2*((T/L n)*b)*2 := by gcongr
        _ = (4*T*b)/L n := by ring
        _ ≤ B'/L n := div_le_div_of_nonneg_right (le_max_right _ _) hL.le
    · unfold D
      rw [Matrix.trace_sub,norm_sub_rev,← Matrix.trace_sub]
      refine hTrace.trans ?_
      have hSquare : (σ n)^2≤(T/L n)*σ n := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hσ' hn.1
      calc
        _ ≤ (k+1:ℝ)*(2*(T/L n)*1*b*η n+((T/L n)*σ n)*b^2*2) := by
          gcongr <;> first
            | exact ha' n
            | exact (hc.2.2 i).2
            | exact mul_nonneg (mul_nonneg (div_nonneg hT hL.le) hn.1) (sq_nonneg b)
        _ = _ := by unfold η'; ring
  have h := tendsto_det_crossoverExtensiveRadialUpdate_ratio l hl a hδ ha
    (hB.trans (le_max_left _ _)) G D η' hη'
    (hG.mono fun n hn ↦ ⟨hn.1,hn.2.trans (le_max_left _ _)⟩) hFreeze hD
  apply h.congr
  intro n
  have hEq : G' n-G n=crossoverExtensiveRadialUpdate (D n) := by
    unfold G G'
    rw [ginibreRingGaugedAugmented_sub_radial]
    congr 1
    funext i
    change S n i-ginibreRingRadialShift (z n) (y n) i-
      (S n i-ginibreRingRadialShift (fun _ ↦ a n) (y n) i)=D n i
    unfold D
    abel
  rw [← hEq,add_comm (G n),sub_add_cancel]

end NHBandPoisson
