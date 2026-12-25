module

public import NHBandPoisson.KernelBalancedWitnessNormalization
public import NHBandPoisson.KernelReferenceTableBadMoment
public import NHBandPoisson.OpenKernelD2Slopes

/-! The normalized allocation law has a quantitative bad-count bound. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {k n : ℕ}

noncomputable def kernelTableEnvelopeUpper (W n : ℕ) (D : ℝ) : ℝ :=
  (2 : ℝ)^n * (Real.exp (2*D)*(1+3*(W : ℝ)))^(n+1)

theorem kernelTableEnvelopeUpper_pos (W n : ℕ) (D : ℝ) : 0 < kernelTableEnvelopeUpper W n D := by
  unfold kernelTableEnvelopeUpper
  positivity

noncomputable def kernelNormalizedTableWeight (k : ℕ) (hk : 0 < k) (z : ℂ) (y : Fin n → ℝ)
    (θ : ℝ) (x : KernelFullTable n) : ℝ :=
  kernelFeasibleTableReferenceWeight (k+1) (‖z‖^2) x * kernelReferenceTableAngleWeight k hk z y θ x /
    kernelReferenceTerminalMixture k hk z y θ

theorem kernelReferenceTerminalMixture_pos (hk : 0 < k) (z : ℂ) (y : Fin n → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ' : θ≤1) : 0 < kernelReferenceTerminalMixture k hk z y θ := by
  have h := kernelReferencePrefactor_pos hk z y θ hθ hθ'
  unfold kernelReferencePrefactor at h
  exact pos_of_mul_pos_right h (openPathPrefactorMass_pos y).le

theorem sum_kernelNormalizedTableWeight (hk : 0 < k) (z : ℂ) (y : Fin n → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ' : θ≤1) :
    ∑ x ∈ kernelFeasibleTables (k+1) n, kernelNormalizedTableWeight k hk z y θ x = 1 := by
  unfold kernelNormalizedTableWeight
  rw [← Finset.sum_div,← kernelReferenceTerminalMixture_eq_feasibleTableSum,
    div_self (kernelReferenceTerminalMixture_pos hk z y θ hθ hθ').ne']

/-- Jensen's inequality transfers the independent reference bad-count
moment through the density ratio of the actual table law. -/
theorem kernelNormalizedTable_expectedBad_le (hk : 0 < k) (z : ℂ) (δ D ε : ℝ)
    (hδ : 0 < δ) (hz : ‖z‖^2≤1-δ) (hLarge : 6 ≤ δ*((k+1 : ℕ) : ℝ))
    (hD : 0 ≤ D) (y : Fin n → ℝ) (hy : ∀ i, |y i|≤D) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ≤1)
    (hε : 0 < ε) (hε' : ε≤2) (hRate : 32*Real.log 8 ≤ ((k+1 : ℕ) : ℝ)*ε^2) :
    let W := k+1
    let s := (W : ℝ)*ε^2/32
    (∑ x ∈ kernelFeasibleTables W n, kernelNormalizedTableWeight k hk z y θ x *
        kernelReferenceTableBadCount W (‖z‖^2) ε x) ≤
      (Real.log (kernelTableEnvelopeUpper W n D / kernelBalancedNormalizerLower W n δ D) +
        ((n+1 : ℕ) : ℝ)*Real.log 2) / s := by
  let W := k+1
  let q := ‖z‖^2
  let s := (W : ℝ)*ε^2/32
  let U := kernelTableEnvelopeUpper W n D
  let L := kernelBalancedNormalizerLower W n δ D
  let Z := kernelReferenceTerminalMixture k hk z y θ
  let S := kernelFeasibleTables W n
  let T := ↥S
  let w (x : T) := kernelFeasibleTableReferenceWeight W q x.val
  let v (x : T) := kernelNormalizedTableWeight k hk z y θ x.val
  let X (x : T) := kernelReferenceTableBadCount W q ε x.val
  have hW : 0 < W := by unfold W; omega
  have hq : 0 ≤ q := sq_nonneg _
  have hq' : q≤1 := by unfold q; linarith only [hz,hδ]
  have hL : 0 < L := kernelBalancedNormalizerLower_pos W n δ D hδ
  have hU : 0 < U := kernelTableEnvelopeUpper_pos W n D
  have hLZ : L≤Z := kernelReferenceTerminalMixture_lower hk z δ D hδ hz hLarge hD y hy θ hθ hθ'
  have hZ : 0 < Z := hL.trans_le hLZ
  have hw (x : T) : 0 ≤ w x := kernelReferenceTableProduct_nonneg (by positivity) _ _ _
  have hv (x : T) : 0 ≤ v x := div_nonneg (mul_nonneg (hw x)
    (kernelReferenceTableAngleWeight_nonneg hk z y θ hθ hθ' x.val)) hZ.le
  have hSum : ∑ x : T, v x=1 := by
    rw [show (∑ x : T, v x) = ∑ x ∈ S, kernelNormalizedTableWeight k hk z y θ x from
      Finset.sum_coe_sort S (kernelNormalizedTableWeight k hk z y θ)]
    exact sum_kernelNormalizedTableWeight hk z y θ hθ hθ'
  have hdom (x : T) : v x ≤ Real.exp (Real.log (U/L))*w x := by
    have hA : kernelReferenceTableAngleWeight k hk z y θ x.val ≤ U :=
      kernelReferenceTableAngleWeight_upper hk z hq' y D hD hy θ hθ hθ' x.val x.property
    change w x * kernelReferenceTableAngleWeight k hk z y θ x.val / Z ≤ _
    rw [Real.exp_log (div_pos hU hL),mul_comm (U/L),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ hU.le hA hL hLZ) (hw x)
  have hs : 0 < s := by unfold s; positivity
  have hRare : 8*Real.exp (-(W : ℝ)*ε^2/16) ≤ Real.exp (-s) := by
    rw [show (8 : ℝ) = Real.exp (Real.log 8) from (Real.exp_log (by norm_num)).symm,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold s W
    linarith only [hRate]
  have hMoment : (∑ x : T, w x*Real.exp (s*X x)) ≤ Real.exp (((n+1 : ℕ) : ℝ)*Real.log 2) := by
    rw [show (∑ x : T, w x*Real.exp (s*X x)) = ∑ x ∈ S, kernelFeasibleTableReferenceWeight W q x *
      Real.exp (s*kernelReferenceTableBadCount W q ε x) from Finset.sum_coe_sort S (fun x ↦ kernelFeasibleTableReferenceWeight W q x *
        Real.exp (s*kernelReferenceTableBadCount W q ε x)),Real.exp_nat_mul,Real.exp_log (by norm_num)]
    exact kernelReferenceTable_badMoment_le hW q ε s hq hq' hε.le hε' hRare
  have h := kernelTiltedBadCount_mean_le v w X hs hv hSum hdom hMoment
  rw [show (∑ x : T, v x*X x) = ∑ x ∈ S, kernelNormalizedTableWeight k hk z y θ x *
    kernelReferenceTableBadCount W q ε x from Finset.sum_coe_sort S (fun x ↦ kernelNormalizedTableWeight k hk z y θ x *
      kernelReferenceTableBadCount W q ε x)] at h
  exact h

end NHBandPoisson
