module

public import NHBandPoisson.CrossoverRankOneStaircaseMinors

/-! The entries of the two normal columns and the gradient Jacobian
are controlled by the one-interval Gaussian support. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

private theorem abs_crossoverCutHeight_sub_le_of_le (a : Fin l→ℝ)
    {i j : J} (h : i≤j) :
    |crossoverCutHeight a j-crossoverCutHeight a i|≤ginibreScalarDiagonalIntervalSupport 1 a := by
  let I := ginibreCutInterval (l+1) i.val j.val
  rw [crossoverCutHeight_sub a h]
  have hSet : ∀ s∈({I}:Finset (Finset J)), s∈ginibreCutIntervals (l+1) := by
    intro s hs
    rw [Finset.mem_singleton.mp hs]
    exact ⟨i.val,j.val,j.isLt.le,rfl⟩
  have hPair : (({I}:Finset (Finset J)):Set (Finset J)).PairwiseDisjoint id := by
    simp
  simpa only [Finset.sum_singleton,I,ginibreScalarDiagonalIntervalSupport] using sum_abs_ginibreScalarCutIntervalSum_le_support
    (ginibreScalarDiagonalSiteReadout a) {I} 1 (by simp) hSet hPair

theorem abs_crossoverCutHeight_sub_le (a : Fin l→ℝ) (i j : J) :
    |crossoverCutHeight a i-crossoverCutHeight a j|≤ginibreScalarDiagonalIntervalSupport 1 a := by
  rcases le_total i j with hij | hji
  · rw [abs_sub_comm]
    exact abs_crossoverCutHeight_sub_le_of_le a hij
  · exact abs_crossoverCutHeight_sub_le_of_le a hji

private theorem div_sum_le_of_pair_upper (w : J→ℝ) (hw : ∀ i, 0<w i)
    {C : ℝ} (hC : ∀ i j, w i≤C*w j) (i : J) :
    w i/(∑ j,w j)≤C/((l+1:ℕ):ℝ) := by
  have hSum : 0<∑ j,w j := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  apply (div_le_div_iff₀ hSum (by positivity : 0<((l+1:ℕ):ℝ))).mpr
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ hC i j)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm _ (w i),
    Finset.mul_sum] using h

theorem crossoverRankOnePhysicalMass_le_exp_support_mul (a : Fin l→ℝ) (i j : J) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ i,a i)
    crossoverRankOnePhysicalMass b i≤
      Real.exp (ginibreScalarDiagonalIntervalSupport 1 a)*crossoverRankOnePhysicalMass b j := by
  intro b
  let S := ginibreScalarDiagonalIntervalSupport 1 a
  unfold crossoverRankOnePhysicalMass
  rw [← mul_div_assoc]
  have hDen : 0<(∑ i,Real.exp (cyclicPrefixValues b i))/((l+1:ℕ):ℝ) :=
    div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) (by positivity)
  apply div_le_div_of_nonneg_right _ hDen.le
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [show ∀ i, cyclicPrefixValues b i=crossoverCutHeight a i from
    cyclicPrefixValues_free_eq_crossoverCutHeight a]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_crossoverCutHeight_sub_le a i j))

set_option maxHeartbeats 1200000 in
theorem crossoverRankOnePhysicalNormals_le_exp_support (a : Fin l→ℝ) (i : J) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ i,a i)
    let F := crossoverRankOnePhysicalMass b
    let M := ginibreScalarDiagonalIntervalSupport 1 a
    crossoverRankOnePositiveNormal F i≤Real.exp (M/2)/Real.sqrt ((l+1:ℕ):ℝ) ∧
      crossoverRankOneReciprocalNormal F i≤Real.exp (M/2)/Real.sqrt ((l+1:ℕ):ℝ) ∧
      crossoverRankOnePhysicalReciprocalJacobian b≤Real.exp M := by
  intro b F M
  let C := Real.exp M
  have hC : 0<C := Real.exp_pos _
  have hF (j : J) : 0<F j := crossoverRankOnePhysicalMass_pos b j
  have hRatio (i j : J) : F i≤C*F j := crossoverRankOnePhysicalMass_le_exp_support_mul a i j
  have hInvRatio (i j : J) : (F i)⁻¹≤C*(F j)⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div]
    apply (div_le_div_iff₀ (hF i) (hF j)).mpr
    simpa only [one_mul] using hRatio j i
  have hNrm := div_sum_le_of_pair_upper F hF hRatio i
  rw [show (∑ j,F j)=((l+1:ℕ):ℝ) from sum_crossoverRankOnePhysicalMass b] at hNrm
  have hNrmInv := div_sum_le_of_pair_upper (fun j ↦ (F j)⁻¹) (fun j ↦ inv_pos.mpr (hF j))
    hInvRatio i
  have hSqrt : Real.sqrt (C/((l+1:ℕ):ℝ))=Real.exp (M/2)/Real.sqrt ((l+1:ℕ):ℝ) := by
    rw [Real.sqrt_div hC.le,← Real.exp_half]
  refine ⟨(Real.sqrt_le_sqrt hNrm).trans_eq hSqrt,
    (Real.sqrt_le_sqrt hNrmInv).trans_eq hSqrt,?_⟩
  have hInv (i : J) : (F i)⁻¹≤C := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (hF i)).mpr
    have hL : 0<((l+1:ℕ):ℝ) := by positivity
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ hRatio j i)
    rw [sum_crossoverRankOnePhysicalMass b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at h
    exact (le_mul_iff_one_le_right hL).mp h
  change (∑ i,(F i)⁻¹)/((l+1:ℕ):ℝ)≤C
  apply (div_le_iff₀ (by positivity : 0<((l+1:ℕ):ℝ))).mpr
  calc
    _ ≤ ∑ _ : J,C := Finset.sum_le_sum (fun i _ ↦ hInv i)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

end NHBandPoisson
