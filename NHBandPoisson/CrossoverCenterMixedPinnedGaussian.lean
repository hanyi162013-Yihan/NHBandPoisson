module

public import NHBandPoisson.CrossoverCenterMixedTrace
public import NHBandPoisson.CrossoverCenterMixedFilteredLag
public import NHBandPoisson.CrossoverRankOneQuadraticReferenceTrace

/-! The mixed trace with the pinned positive AR filter vanishes
against independent compact trace data of bounded expected energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Fin.CommRing Kronecker

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverCenterMixedPinnedEdgePair (d : J) (W : ℝ) (x y : J→ℝ) : ℂ :=
  let w := crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight 0 (l+1))
  crossoverCenterMixedFilteredLag (crossoverCenterMixedEdgeLag d) (fun i ↦ w i.val)
    (fun i ↦ (finRotate (l+1)).symm^i.val) W x y

set_option maxHeartbeats 7000000 in
theorem crossoverCenterMixedPinnedEdgePair_eq_lag (d : J) (W : ℝ) (x y : J→ℝ) :
    let w := crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight 0 (l+1))
    let b i := crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1)) w x i / Real.sqrt W
    crossoverCenterMixedPinnedEdgePair d W x y =
      ∑ h : J, crossoverCenterMixedEdgeLag d h*∑ i : J, (b i:ℂ)*(y (i+h):ℂ) := by
  intro w b
  have hF (i : J) : (∑ r : J, (w r.val:ℂ)*(x (((finRotate (l+1)).symm^r.val) i):ℂ))=
      (crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1)) w x i:ℂ) := by
    simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,crossoverFilteredInnovation]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun r ↦ w r*x (((finRotate (l+1)).symm^r) i)) (l+1)
  change (∑ h : J, crossoverCenterMixedEdgeLag d h*∑ i : J,
      (∑ r : J, (w r.val:ℂ)*(x (((finRotate (l+1)).symm^r.val) i):ℂ))*(y (i+h):ℂ)) /
      (Real.sqrt W:ℂ)=_
  simp only [hF,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro i _
  unfold b
  push_cast
  ring

set_option maxHeartbeats 7000000 in
theorem tendsto_measureReal_crossoverCenterMixedPinnedEdgePair_norm_gt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)] (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (d : ∀ n, Fin (l n+1)) (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (y : ∀ n, Ω n → Fin (l n+1) → ℝ) (hy : ∀ n, Measurable (y n)) {B : ℝ}
    (hEnergy : ∀ᶠ n in atTop, Integrable (fun ω ↦ ∑ j, (y n ω j)^2) (ν n) ∧
      (∫ ω, ∑ j, (y n ω j)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let γ n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ((ν n).prod (γ n)).real
      {x | ε < ‖crossoverCenterMixedPinnedEdgePair (d n) (W n) x.2 (y n x.1)‖}) atTop (𝓝 0) := by
  obtain ⟨C,q,hC,hq,hq₁,hGeo⟩ := exists_crossoverCenterMixedEdgeLag_geometric
  have hCoeff : ∀ᶠ n in atTop, (∑ h, ‖crossoverCenterMixedEdgeLag (d n) h‖)≤C*(2*(1-q)⁻¹) := by
    filter_upwards [hl.eventually_ge_atTop 2] with n hn
    calc
      _ ≤ ∑ h : Fin (l n+1), C*q^(cyclicBlockDistance h 0) :=
        Finset.sum_le_sum fun h _ ↦ hGeo (l n) (by omega) (d n) h
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        simp_rw [cyclicBlockDistance_comm _ (0:Fin (l n+1))]
        exact mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le 0 hq.le hq₁) hC.le
  let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
  have hFilter : ∀ᶠ n in atTop, (∑ j : Fin (l n+1), |w n j.val|)≤24 := by
    refine .of_forall fun n ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ |w n j|)]
    have hW₀ : (∑ j ∈ Finset.range (l n+1), |crossoverScalarARWeight 0 (l n+1) j|)≤12 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one,one_pow,div_one] using
        sum_abs_crossoverScalarARWeight_tail_le (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl
          (by norm_num) (Nat.succ_pos (l n)) (Nat.zero_le (l n+1))
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _)
      (crossoverScalarARWeight 0 (l n+1))).trans ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by norm_num))
  exact tendsto_measureReal_crossoverCenterMixedFilteredLag_norm_gt ν l
    (fun n ↦ crossoverCenterMixedEdgeLag (d n)) (fun n i ↦ w n i.val) (fun n i ↦ (finRotate (l n+1)).symm^i.val)
    W hW y hy (by positivity) hCoeff hFilter hEnergy hε

end NHBandPoisson
