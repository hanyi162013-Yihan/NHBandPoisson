module

public import NHBandPoisson.CrossoverBulkScalarLogProbability

/-! The quadratic trace limit yields convergence of the phase- and
radial-normalized scalar factor on retained moving charts. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)
local notation "X" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 6500000 in
theorem tendsto_measureReal_crossoverBulkNormalizedScalarFactor_of_chart
    {δ : ℝ} (hδ : 0<δ)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    [∀ n,IsFiniteMeasure (μ n)]
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (X₀ : ∀ n,Ω n→J[l n]→X) (Z : ∀ n,Ω n→V[l n])
    (h : ∀ n,Ω n→U) (S : ∀ n,Ω n→J[l n]→M)
    (r : ∀ n,Ω n→J[l n]→ℝ) (b : ℕ→ℝ) (hb : ∀ n,0≤b n)
    (hB : Tendsto b atTop (𝓝 0))
    (A : ∀ n,Set (Ω n)) (hExit : Tendsto (fun n ↦ (μ n).real (A n)ᶜ) atTop (𝓝 0))
    (c : ℂ) :
    let Y n (z : Ω n) := crossoverCenterPhysicalAngularLog (h n z) (Z n z)
    let u n (z : Ω n) := ginibreClosedHeightReadout (h n z) (crossoverCompactDecodedChartIncrements (Z n z))
    let Q n (z : Ω n) := crossoverBulkShiftedScalarQuadratic (a n) (X₀ n z) (S n z) (Y n z) (u n z)
    let f n (z : Ω n) := crossoverBulkNormalizedScalarFactor (a n) (X₀ n z) (h n z) (Z n z) (S n z)
    (∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖Q n z-c‖}) atTop (𝓝 0)) →
    (∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<b n*∑ i,(r n z i)^2}) atTop (𝓝 0)) →
    (∀ᶠ n in atTop,∀ z∈A n,
      ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z))=1 ∧
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ X₀ n z)=1 ∧
      ∀ i,0≤r n z i ∧ r n z i≤b n ∧ ‖S n z i-1‖≤r n z i ∧
        (‖Y n z i‖≤r n z i ∧ ‖Y n z ((finRotate (l n+1)).symm i)‖≤r n z i) ∧
        ginibreFrameCoordinateSize (X₀ n z ((finRotate (l n+1)).symm i))≤r n z i ∧
        ginibreFrameCoordinateSize (X₀ n z i)≤r n z i ∧
        ginibreFrameCoordinateSize (X₀ n z (finRotate (l n+1) i))≤r n z i) →
    ∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖(A n).indicator (f n) z-Complex.exp c‖}) atTop (𝓝 0) := by
  intro Y u Q f hQ hE hTube
  obtain ⟨C,H,ε,hC,_,hε,hLog⟩ := exists_crossoverBulkNormalizedScalarFactor_log_control (k:=k) hδ
  let E n (z : Ω n) := C*(b n*∑ i,(r n z i)^2)
  have hES : ∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<E n z}) atTop (𝓝 0) := by
    intro e he
    let s := e/(C+1)
    have hs : 0<s := div_pos he (by positivity)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _))
      (hE s hs)
    intro z hz
    change s<b n*∑ i,(r n z i)^2
    by_contra! h
    have hCE := mul_le_mul_of_nonneg_left h hC
    have hCS : C*s≤e := by
      refine (mul_le_mul_of_nonneg_right (show C≤C+1 by linarith) hs.le).trans_eq ?_
      dsimp only [s]
      field_simp
    exact (not_lt_of_ge (hCE.trans hCS)) hz
  refine tendsto_measureReal_norm_exp_sub_of_log_control μ (fun n ↦ (A n).indicator (f n)) Q E A c
    hExit hQ hES ?_
  filter_upwards [hTube,hBulk,hB.eventually_le_const hε,hl.eventually_ge_atTop 2] with n hGood ha hbn hln z hz
  obtain ⟨hClosed,hFrame,hAll⟩ := hGood z hz
  obtain ⟨s,hs,hErr,_⟩ := hLog (l n) (by omega) (a n) ha (X₀ n z) (h n z) (Z n z) (S n z) (r n z)
    (hb n) hbn (fun i ↦ ⟨(hAll i).1,(hAll i).2.1⟩) hClosed hFrame (fun i ↦ (hAll i).2.2.1)
    (fun i ↦ (hAll i).2.2.2.1) (fun i ↦ (hAll i).2.2.2.2.1)
    (fun i ↦ (hAll i).2.2.2.2.2.1) (fun i ↦ (hAll i).2.2.2.2.2.2)
  refine ⟨s,?_,?_⟩
  · rw [Set.indicator_of_mem hz]
    exact hs
  · change ‖s-Q n z‖≤C*(b n*∑ i,(r n z i)^2)
    simpa only [mul_assoc] using hErr

end NHBandPoisson
