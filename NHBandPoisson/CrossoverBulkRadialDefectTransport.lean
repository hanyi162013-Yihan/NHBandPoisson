module

public import NHBandPoisson.CrossoverWishartClippedRadialMoments
public import NHBandPoisson.CrossoverCenterAngularConjugationError

/-! The determinant envelope is evaluated at the translated radial
matrix. These bounds return its clipped trace and energy to the
underlying Wishart variable, charging every exceptional site once. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}

local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem abs_ginibreWishartCenteredTrace_le_of_norm {A : M} {r : ℝ}
    (hA : ‖A-1‖≤r) : |ginibreWishartCenteredTrace A|≤(k:ℝ)*r := by
  have hEq : ginibreWishartCenteredTrace A=(A-1).trace.re := by
    simp only [ginibreWishartCenteredTrace,Matrix.trace_sub,Complex.sub_re,
      Matrix.trace_one,Fintype.card_fin,Complex.natCast_re]
  rw [hEq]
  have hTrace : ‖(A-1).trace‖≤(k:ℝ)*‖A-1‖ := by
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ ↦ norm_entry_le_ginibreL2OperatorNorm (A-1) i i)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact ((Complex.abs_re_le_norm _).trans hTrace).trans
    (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg k))

set_option maxHeartbeats 4100000 in
theorem crossoverBulkRadialDefectTransport (R S Ξ : J→M) (B : Finset J) {r : ℝ}
    (hr : 0≤r) (hBase : ∀ i∉B, ‖S i-1‖≤r/2) (hShift : ∀ i∉B,‖Ξ i‖≤r/2)
    (hR : ∀ i∉B,R i=S i+Ξ i) :
    let I := Finset.univ \ B
    crossoverWishartRadiusDefectSites r R⊆B ∧
    ginibreWishartFieldClippedOperatorEnergy R ≤
      2*ginibreWishartFieldClippedOperatorEnergy S + 2*(∑ i∈I,‖Ξ i‖^2)+(B.card:ℝ) ∧
    |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)| ≤
      |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip (r/2) S)| +
        (∑ i∈I,|(Ξ i).trace.re|) + ((3/2:ℝ)*(k:ℝ)*r)*(B.card:ℝ) := by
  classical
  intro I
  have hDiff (i : J) (hi : i∉B) : R i-1=(S i-1)+Ξ i := by rw [hR i hi]; abel
  have hR₀ (i : J) (hi : i∉B) : ‖R i-1‖≤r := by
    rw [hDiff i hi]
    exact (norm_add_le _ _).trans ((add_le_add (hBase i hi) (hShift i hi)).trans_eq (by ring))
  have hClip (i : J) (hi : i∉B) : crossoverWishartRadiusClip r R i=R i ∧
      crossoverWishartRadiusClip (r/2) S i=S i := by
    unfold crossoverWishartRadiusClip
    rw [ite_eq_right (show ¬crossoverWishartRadiusDefect r R i from not_lt_of_ge (hR₀ i hi)),
      ite_eq_right (show ¬crossoverWishartRadiusDefect (r/2) S i from not_lt_of_ge (hBase i hi))]
    exact ⟨rfl,rfl⟩
  refine ⟨fun i hi ↦ by
    by_contra hb
    have h := (Finset.mem_filter.mp hi).2
    exact (not_lt_of_ge (hR₀ i hb)) h,?_⟩
  have hEnergy (i : J) (hi : i∉B) : min 1 (‖R i-1‖^2) ≤
      2*min 1 (‖S i-1‖^2)+2*‖Ξ i‖^2 := by
    by_cases h : 1≤‖S i-1‖^2
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by nlinarith only [sq_nonneg ‖Ξ i‖])
    · rw [min_eq_right (le_of_not_ge h)]
      rw [hDiff i hi]
      refine (min_le_right _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_)
      nlinarith only [sq_nonneg (‖S i-1‖-‖Ξ i‖)]
  constructor
  · unfold ginibreWishartFieldClippedOperatorEnergy
    have hPart : (∑ i∈I,min 1 (‖R i-1‖^2))+(∑ i∈B,min 1 (‖R i-1‖^2)) =
        ∑ i,min 1 (‖R i-1‖^2) := Finset.sum_sdiff (Finset.subset_univ _)
    rw [← hPart]
    have hG := Finset.sum_le_sum (s:=I) fun i hi ↦ hEnergy i (Finset.mem_sdiff.mp hi).2
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hG
    have hB : (∑ i∈B,min 1 (‖R i-1‖^2))≤(B.card:ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq (by simp)
    refine (add_le_add hG hB).trans ?_
    apply add_le_add_left
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun i _ _ ↦ le_min zero_le_one (sq_nonneg _))
  · let f (i : J) := ginibreWishartCenteredTrace (crossoverWishartRadiusClip r R i)
    let g (i : J) := ginibreWishartCenteredTrace (crossoverWishartRadiusClip (r/2) S i)
    let b := (3/2:ℝ)*(k:ℝ)*r
    have hF : (∑ i,f i)=(∑ i,g i)+∑ i,(f i-g i) := by rw [Finset.sum_sub_distrib]; abel
    have hGood (i : J) (hi : i∈I) : f i-g i=(Ξ i).trace.re := by
      have h := (Finset.mem_sdiff.mp hi).2
      simp only [f,g,(hClip i h).1,(hClip i h).2,hR i h,ginibreWishartCenteredTrace,
        Matrix.trace_add,Complex.add_re]
      ring
    have hBad (i : J) : |f i-g i|≤b := by
      have h₁ := abs_ginibreWishartCenteredTrace_le_of_norm (norm_crossoverWishartRadiusClip_sub_one_le hr R i)
      have h₂ := abs_ginibreWishartCenteredTrace_le_of_norm
        (norm_crossoverWishartRadiusClip_sub_one_le (show 0≤r/2 by positivity) S i)
      exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold b; ring))
    change |∑ i,f i|≤|∑ i,g i|+(∑ i∈I,|(Ξ i).trace.re|)+b*(B.card:ℝ)
    rw [hF]
    refine (abs_add_le _ _).trans ?_
    have hPart : (∑ i∈I,|f i-g i|)+(∑ i∈B,|f i-g i|)=∑ i,|f i-g i| :=
      Finset.sum_sdiff (Finset.subset_univ _)
    have hG : (∑ i∈I,|f i-g i|)=∑ i∈I,|(Ξ i).trace.re| :=
      Finset.sum_congr rfl fun i hi ↦ congrArg abs (hGood i hi)
    have hB : (∑ i∈B,|f i-g i|)≤b*(B.card:ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ hBad i).trans_eq (by simp [mul_comm])
    have hTotal : |∑ i,(f i-g i)|≤(∑ i∈I,|(Ξ i).trace.re|)+b*(B.card:ℝ) :=
      (Finset.abs_sum_le_sum_abs (s:=Finset.univ) (fun i ↦ f i-g i)).trans (by
      rw [← hPart,hG]
      exact add_le_add le_rfl hB)
    exact (add_le_add le_rfl hTotal).trans_eq (by ring)

end NHBandPoisson
