module

public import NHBandPoisson.CrossoverArcBridgeMeshBorderLimit
public import NHBandPoisson.CrossoverArcBridgeMeshTransferDet

/-! A second-moment bound for the ideal finite bordered determinants.
The bound is independent of the mesh size and winding number. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem mul_det_crossoverArcBridgeMeshBorder_eq_trace_sub (r s : ℂ)
    (d : ℝ) (m : ℤ) (f : P×P) (n : ℕ) :
    r*s*(crossoverArcBridgeMeshBorder r s d m f n).det=
      (crossoverArcBridgeMeshTransfer r s d n m f).trace-
        crossoverArcBridgeMeshTransferDet r s d n-1 := by
  rw [← det_crossoverArcBridgeMeshTransfer_eq r s d n m f]
  unfold crossoverArcBridgeMeshBorder crossoverArcBridgeMeshTransfer
  rw [det_crossoverArcEulerCausalBorder,crossoverArcEulerReadout_det_trace_balance]

set_option maxHeartbeats 2000000 in
theorem memLp_and_lpNorm_crossoverArcBridgeMeshBorder_nat_le {T : ℝ} (hT : 0≤T)
    (r s : ℂ) (hrs : r*s≠0) (d : ℝ) (n : ℕ) (m : ℤ) (k : ℕ) (hk : 1≤k) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (f : P×P) := (crossoverArcBridgeMeshBorder r s d m f n).det
    MemLp F (k:ℝ≥0∞) μ ∧ lpNorm F (k:ℝ≥0∞) μ≤
      ‖(r*s)⁻¹‖*(2*Real.exp (T/8*k)*Real.exp (1+‖r*s‖)+Real.exp ‖r*s‖+1) := by
  intro μ F
  have hProb : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let A (f : P×P) := (crossoverArcBridgeMeshTransfer r s d n m f).trace
  let D (f : P×P) := crossoverArcBridgeMeshTransferDet r s d n
  let E (f : P×P) : ℂ := 1
  have hA : MemLp A (k:ℝ≥0∞) μ ∧ lpNorm A (k:ℝ≥0∞) μ≤2*Real.exp (T/8*k)*Real.exp (1+‖r*s‖) :=
    memLp_and_lpNorm_crossoverArcBridgeMeshTransfer_trace_nat_le hT r s d n m k hk
  have hD : MemLp D (k:ℝ≥0∞) μ := memLp_const _
  have hE : MemLp E (k:ℝ≥0∞) μ := memLp_const _
  have hEq : F=(r*s)⁻¹ • (A-D-E) := by
    funext f
    change (crossoverArcBridgeMeshBorder r s d m f n).det=(r*s)⁻¹*(A f-D f-E f)
    rw [← mul_det_crossoverArcBridgeMeshBorder_eq_trace_sub r s d m f n,← mul_assoc,
      inv_mul_cancel₀ hrs,one_mul]
  have hk₀ : (k:ℝ≥0∞)≠0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  have hkTop : (k:ℝ≥0∞)≠∞ := by simp
  have hDnorm : lpNorm D (k:ℝ≥0∞) μ≤Real.exp ‖r*s‖ := by
    dsimp only [D]
    rw [lpNorm_const' hk₀ hkTop,probReal_univ,Real.one_rpow,mul_one]
    exact norm_crossoverArcBridgeMeshTransferDet_le r s d n
  have hEnorm : lpNorm E (k:ℝ≥0∞) μ=1 := by
    dsimp only [E]
    rw [lpNorm_const' hk₀ hkTop,probReal_univ,Real.one_rpow,mul_one,norm_one]
  rw [hEq]
  refine ⟨((hA.1.sub hD).sub hE).const_smul _,?_⟩
  have hp : (1:ℝ≥0∞)≤k := by exact_mod_cast hk
  have hSum : lpNorm (A-D-E) (k:ℝ≥0∞) μ≤
      2*Real.exp (T/8*k)*Real.exp (1+‖r*s‖)+Real.exp ‖r*s‖+1 := calc
    _ ≤ lpNorm (A-D) (k:ℝ≥0∞) μ+lpNorm E (k:ℝ≥0∞) μ :=
      lpNorm_sub_le (f:=A-D) (g:=E) (hA.1.sub hD) hp
    _ ≤ lpNorm A (k:ℝ≥0∞) μ+lpNorm D (k:ℝ≥0∞) μ+lpNorm E (k:ℝ≥0∞) μ :=
      add_le_add (lpNorm_sub_le (f:=A) (g:=D) hA.1 hp) le_rfl
    _ ≤ _ := by
      rw [hEnorm]
      exact add_le_add (add_le_add hA.2 hDnorm) le_rfl
  calc
    _ = ‖(r*s)⁻¹‖*lpNorm (A-D-E) (k:ℝ≥0∞) μ :=
      lpNorm_const_smul (p:=(k:ℝ≥0∞)) ((r*s)⁻¹) (A-D-E) μ
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (norm_nonneg _)

theorem memLp_and_lpNorm_crossoverArcBridgeMeshBorder_le {T : ℝ} (hT : 0≤T)
    (r s : ℂ) (hrs : r*s≠0) (d : ℝ) (n : ℕ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (f : P×P) := (crossoverArcBridgeMeshBorder r s d m f n).det
    MemLp F 2 μ ∧ lpNorm F 2 μ≤
      ‖(r*s)⁻¹‖*(2*Real.exp (T/4)*Real.exp (1+‖r*s‖)+Real.exp ‖r*s‖+1) := by
  have h := memLp_and_lpNorm_crossoverArcBridgeMeshBorder_nat_le hT r s hrs d n m 2 (by norm_num)
  simpa only [Nat.cast_ofNat,show T/8*(2:ℝ)=T/4 by ring] using h

end NHBandPoisson
