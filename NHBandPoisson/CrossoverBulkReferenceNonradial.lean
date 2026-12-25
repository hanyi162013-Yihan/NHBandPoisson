module

public import NHBandPoisson.CrossoverBulkClosedFrameEnergy
public import NHBandPoisson.CrossoverBulkPositiveClosedTraceLimit
public import NHBandPoisson.CrossoverBulkPhysicalMixedLimit
public import NHBandPoisson.CrossoverBulkPhysicalTraceIndependence

/-! The product of the angular and closed positive references carries
the positive trace limit, the mixed cancellation, and bounded energies. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M

set_option maxHeartbeats 5400000 in
theorem exists_crossoverBulkNonradialReference_energy
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : ∀ n,1≤l n)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n)).PosDef)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (Y : ∀ n,Ω n→J[l n]→M) (hY : ∀ n,Measurable (Y n))
    (hI : ∀ n,Integrable (fun z ↦ ∑ i,‖Y n z i‖^2) (ν n))
    {B : ℝ} (hB : 0≤B) (hE : ∀ᶠ n in atTop,(∫ z,∑ i,‖Y n z i‖^2 ∂ν n)≤B) :
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    let ρ n := (ν n).prod (κ n)
    let P n (z : Ω n×(Fin (l n)→X)) := ginibreFrameCloseCoordinates z.2
    let Q n (z : Ω n×(Fin (l n)→X)) := Y n z.1
    (∀ n,Integrable (fun z ↦ ∑ i,‖P n z i‖^2) (ρ n)) ∧
    (∀ n,Integrable (fun z ↦ ∑ i,‖Q n z i‖^2) (ρ n)) ∧
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,
      (∫ z,∑ i,‖P n z i‖^2 ∂ρ n)+(∫ z,∑ i,‖Q n z i‖^2 ∂ρ n)≤C := by
  intro κ ρ P Q
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦
    isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) (k+1)
  obtain ⟨C,hC,hClosed⟩ := exists_integrable_and_integral_crossoverBulkClosedFrameEnergy_le (k:=k) hδ hδ₁
  let F n (x : Fin (l n)→X) := ∑ i,‖ginibreFrameCloseCoordinates x i‖^2
  let G n (y : Ω n) := ∑ i,‖Y n y i‖^2
  have hF n : Integrable (F n) (κ n) := (hClosed (l n) (hl n) (sq_nonneg _) (by linarith [hBulk n]) (hW n) (hK n)).1
  have hF' n : (∫ z,F n z ∂κ n)≤C*((l n+1:ℕ):ℝ)/W n :=
    (hClosed (l n) (hl n) (sq_nonneg _) (by linarith [hBulk n]) (hW n) (hK n)).2
  have hP n : MeasurePreserving (Prod.snd : Ω n×(Fin (l n)→X)→Fin (l n)→X) (ρ n) (κ n) :=
    measurePreserving_snd
  have hQ n : MeasurePreserving (Prod.fst : Ω n×(Fin (l n)→X)→Ω n) (ρ n) (ν n) :=
    measurePreserving_fst
  refine ⟨fun n ↦ (hP n).integrable_comp_of_integrable (hF n),
    fun n ↦ (hQ n).integrable_comp_of_integrable (hI n), C*(|τ|+1)+B,by positivity,?_⟩
  filter_upwards [hE,hRatio.eventually_le_const (show τ < |τ| + 1 by linarith only [le_abs_self τ])] with n hn hRn
  have hPEq : (∫ z,∑ i,‖P n z i‖^2 ∂ρ n)=∫ z,F n z ∂κ n :=
    calc
      _ = ∫ z,F n z ∂(ρ n).map Prod.snd :=
        (integral_map measurable_snd.aemeasurable (by rw [(hP n).map_eq]; exact (hF n).aestronglyMeasurable)).symm
      _ = _ := by rw [(hP n).map_eq]
  have hQEq : (∫ z,∑ i,‖Q n z i‖^2 ∂ρ n)=∫ z,G n z ∂ν n :=
    calc
      _ = ∫ z,G n z ∂(ρ n).map Prod.fst :=
        (integral_map measurable_fst.aemeasurable (by rw [(hQ n).map_eq]; exact (hI n).aestronglyMeasurable)).symm
      _ = _ := by rw [(hQ n).map_eq]
  rw [hPEq,hQEq]
  exact add_le_add ((hF' n).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hRn hC)) hn

set_option maxHeartbeats 5900000 in
theorem exists_tendsto_measureReal_crossoverBulkPhysicalPositiveTrace_closedFrame
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n)).PosDef) :
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    ∃ c : ℂ,∀ e>0,Tendsto (fun n ↦ (κ n).real {z |
      e<‖crossoverBulkPhysicalPositiveTrace (a n) (ginibreFrameCloseCoordinates z)-c‖}) atTop (𝓝 0) := by
  intro κ
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦
    isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) (k+1)
  obtain ⟨c,hI,hMean⟩ := exists_integrable_and_tendsto_integral_norm_crossoverBulkPhysicalPositiveTrace_closedFrame
    (k:=k) hδ hδ₁ a a₀ ha hA hBulk l hl W hW hRatio hK
  let F n (z : Fin (l n)→X) := crossoverBulkPhysicalPositiveTrace (a n) (ginibreFrameCloseCoordinates z)-c
  have hFn : ∀ᶠ n in atTop,Integrable (fun z ↦ ‖F n z‖) (κ n) :=
    hI.mono fun _ hn ↦ (hn.sub (integrable_const c)).norm
  exact ⟨c,tendsto_measureReal_norm_of_tendsto_integral_norm (E:=ℂ) κ F hFn hMean⟩

end NHBandPoisson
