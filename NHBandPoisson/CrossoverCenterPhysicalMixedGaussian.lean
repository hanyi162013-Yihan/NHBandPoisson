module

public import NHBandPoisson.CrossoverCenterPhysicalMixedLag

/-! With the pinned Gaussian spatial trace, the actual mixed
determinant term vanishes against an independent compact trace field
of bounded expected energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

def crossoverCenterPhysicalMixedPinnedLag (l : ℕ) (W : ℝ) (x y : J[l]→ℝ) : ℂ :=
  let w := crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight 0 (l+1))
  crossoverCenterMixedFilteredLag crossoverCenterPhysicalMixedLag (fun i ↦ w i.val)
    (fun i ↦ (finRotate (l+1)).symm^i.val) W x y

theorem crossoverCenterPhysicalMixedPinnedLag_eq_lag (l : ℕ) (W : ℝ) (x y : J[l]→ℝ) :
    let w := crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight 0 (l+1))
    let b i := crossoverRankOneReferenceIncrement w W false (x,x) i
    crossoverCenterPhysicalMixedPinnedLag l W x y =
      ∑ h : J[l], crossoverCenterPhysicalMixedLag h*∑ i : J[l], (b i:ℂ)*(y (i+h):ℂ) := by
  intro w b
  have hF (i : J[l]) : (∑ r : J[l], (w r.val:ℂ)*(x (((finRotate (l+1)).symm^r.val) i):ℂ))=
      (crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1)) w x i:ℂ) := by
    simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,crossoverFilteredInnovation]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun r ↦ w r*x (((finRotate (l+1)).symm^r) i)) (l+1)
  change (∑ h : J[l], crossoverCenterPhysicalMixedLag h*∑ i : J[l],
      (∑ r : J[l], (w r.val:ℂ)*(x (((finRotate (l+1)).symm^r.val) i):ℂ))*(y (i+h):ℂ)) /
      (Real.sqrt W:ℂ)=_
  simp only [hF,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro i _
  simp only [b,crossoverRankOneReferenceIncrement,Bool.false_eq_true,ite_false]
  push_cast
  ring

theorem crossoverCenterPhysicalMixedTraceLog_eq_pinnedLag
    (W : ℝ) (x y : J[l]→ℝ) (a : J[l]→X[k]) (Y : J[l]→M[k])
    (c : ℝ)
    (ha : ∀ i, (∑ j,(a i).1 j)=c*crossoverRankOneReferenceIncrement
      (crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight 0 (l+1))) W false (x,x) i)
    (hY : ∀ i,(Y i).trace=(y i:ℂ)) :
    crossoverCenterPhysicalMixedTraceLog a Y=((-Complex.I)*c)*crossoverCenterPhysicalMixedPinnedLag l W x y := by
  rw [crossoverCenterPhysicalMixedTraceLog_eq_lag,crossoverCenterPhysicalMixedPinnedLag_eq_lag]
  simp only [ha,Matrix.trace_smul,smul_eq_mul,hY,Complex.ofReal_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 8500000 in
theorem tendsto_measureReal_crossoverCenterPhysicalMixedPinnedLag_norm_gt
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (ν n)]
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (y : ∀ n,Ω n→J[l n]→ℝ) (hy : ∀ n,Measurable (y n)) {B : ℝ}
    (hEnergy : ∀ᶠ n in atTop, Integrable (fun ω ↦ ∑ i,(y n ω i)^2) (ν n) ∧
      (∫ ω,∑ i,(y n ω i)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let γ n := Measure.pi (fun _ : J[l n] ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ((ν n).prod (γ n)).real
      {z | ε<‖crossoverCenterPhysicalMixedPinnedLag (l n) (W n) z.2 (y n z.1)‖}) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := exists_sum_norm_crossoverCenterPhysicalMixedLag_le
  have hCoeff : ∀ᶠ n in atTop, (∑ h : J[l n],‖crossoverCenterPhysicalMixedLag h‖)≤C :=
    (hl.eventually_ge_atTop 2).mono fun n hn ↦ H (l n) (by omega)
  let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
  have hFilter : ∀ᶠ n in atTop, (∑ j : J[l n],|w n j.val|)≤24 := by
    refine .of_forall fun n ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ |w n j|)]
    have hW₀ : (∑ j ∈ Finset.range (l n+1), |crossoverScalarARWeight 0 (l n+1) j|)≤12 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one,one_pow,div_one] using
        sum_abs_crossoverScalarARWeight_tail_le (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl
          (by norm_num) (Nat.succ_pos (l n)) (Nat.zero_le (l n+1))
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _)
      (crossoverScalarARWeight 0 (l n+1))).trans ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by norm_num))
  exact tendsto_measureReal_crossoverCenterMixedFilteredLag_norm_gt ν l
    (fun n ↦ crossoverCenterPhysicalMixedLag (l:=l n)) (fun n i ↦ w n i.val)
    (fun n i ↦ (finRotate (l n+1)).symm^i.val) W hW y hy hC.le hCoeff hFilter hEnergy hε

end NHBandPoisson
