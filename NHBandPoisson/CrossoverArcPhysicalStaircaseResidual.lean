module

public import NHBandPoisson.CrossoverArcAmplitudeMeanNorm
public import NHBandPoisson.CrossoverCausalSource

/-! After the physical staircase, the spatial base potential contributes
only along the two local cuts and the wrap rows. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverArcAmplitudeStaircase (q : J→ℂ) : Matrix J J ℂ :=
  Matrix.of fun i e ↦ if e < i then q i/q e else 0

def crossoverArcAmplitudeCutFraction (q : J→ℂ) (i e : J) : ℝ :=
  (∑ j : J,if Adjacent i j ∧ e < j then ‖q j‖^2 else 0)/crossoverArcAmplitudeNeighborMass q i

theorem crossoverArcAmplitudeCutFraction_mem_Icc (q : J→ℂ) (hq : ∀ i,q i≠0) (i e : J) :
    crossoverArcAmplitudeCutFraction q i e∈Set.Icc (0:ℝ) 1 := by
  have hm : 0<crossoverArcAmplitudeNeighborMass q i :=
    (sq_pos_of_pos (norm_pos_iff.mpr (hq i))).trans_le (sq_norm_le_crossoverArcAmplitudeNeighborMass q i)
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity) hm.le
  · apply (div_le_one hm).mpr
    apply Finset.sum_le_sum
    intro j _
    by_cases h : Adjacent i j <;> by_cases he : e < j <;> simp [h,he]

private theorem arcCut_agrees_of_adjacent (i e j : J) (h : (i,e)∉crossoverSourceExceptionalCuts (l+1))
    (hAdj : Adjacent i j) : e < j ↔ e < i := by
  have hFirst : (i:ℕ)≠0 := fun hi ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hi⟩)
  have hLast : (i:ℕ)+1≠l+1 := fun hi ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inl hi)⟩)
  have he₀ : (e:ℕ)≠(i:ℕ) := fun he ↦ h (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Or.inr (Or.inr (Or.inl (Fin.ext he)))⟩)
  have he₁ : (e:ℕ)+1≠i := fun he ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr (Or.inr he))⟩)
  change (e:ℕ)<(j:ℕ) ↔ (e:ℕ)<(i:ℕ)
  rcases hAdj with rfl | hNext | hPrev
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)] at hNext
    omega
  · by_cases hjL : (j:ℕ)+1=l+1
    · rw [hjL,Nat.mod_self] at hPrev
      exact (hFirst hPrev.symm).elim
    · rw [Nat.mod_eq_of_lt (by omega)] at hPrev
      omega

theorem crossoverArcAmplitudeCutFraction_eq_off_exceptionalCuts
    (q : J→ℂ) (hq : ∀ i,q i≠0) (i e : J) (h : (i,e)∉crossoverSourceExceptionalCuts (l+1)) :
    crossoverArcAmplitudeCutFraction q i e=if e < i then 1 else 0 := by
  have hm : 0<crossoverArcAmplitudeNeighborMass q i :=
    (sq_pos_of_pos (norm_pos_iff.mpr (hq i))).trans_le (sq_norm_le_crossoverArcAmplitudeNeighborMass q i)
  unfold crossoverArcAmplitudeCutFraction
  by_cases he : e < i
  · rw [ite_eq_left he,div_eq_one_iff_eq hm.ne']
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Adjacent i j
    · simp [hj,(arcCut_agrees_of_adjacent i e j h hj).mpr he]
    · simp [hj]
  · rw [ite_eq_right he]
    have hz (j : J) : ¬(Adjacent i j ∧ e < j) := fun ⟨hj,hc⟩ ↦
      he ((arcCut_agrees_of_adjacent i e j h hj).mp hc)
    simp [hz]

theorem crossoverArcAmplitudeMeanKernel_mul_staircase (q : J→ℂ) (i e : J) :
    (crossoverArcAmplitudeMeanKernel q*crossoverArcAmplitudeStaircase q) i e=
      (q i/q e)*(crossoverArcAmplitudeCutFraction q i e:ℂ) := by
  have h (j : J) : crossoverArcAmplitudeMeanKernel q i j*crossoverArcAmplitudeStaircase q j e=
      (q i/q e)*((if Adjacent i j ∧ e < j then ‖q j‖^2 else 0:ℝ):ℂ)/
        (crossoverArcAmplitudeNeighborMass q i:ℂ) := by
    by_cases hj : Adjacent i j <;> by_cases he : e < j
    · simp only [crossoverArcAmplitudeMeanKernel,crossoverArcAmplitudeStaircase,Matrix.of_apply,hj,he,
        true_and,ite_true]
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      ring
    all_goals simp [crossoverArcAmplitudeMeanKernel,crossoverArcAmplitudeStaircase,hj,he]
  rw [Matrix.mul_apply]
  simp only [h,crossoverArcAmplitudeCutFraction,Complex.ofReal_div,Complex.ofReal_sum,
    Finset.sum_div,Finset.mul_sum,mul_div_assoc]

theorem crossoverArcAmplitudeStaircaseResidual_apply
    (q a : J→ℂ) (i e : J) :
    (Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel q)*crossoverArcAmplitudeStaircase q) i e=
      a i*(q i/q e)*((if e < i then 1 else 0)-(crossoverArcAmplitudeCutFraction q i e:ℂ)) := by
  rw [Matrix.mul_assoc,Matrix.diagonal_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,
    crossoverArcAmplitudeMeanKernel_mul_staircase]
  by_cases h : e < i <;> simp [crossoverArcAmplitudeStaircase,h] <;> ring

set_option maxHeartbeats 2100000 in
theorem ginibreComplexFrobeniusSq_crossoverArcAmplitudeStaircaseResidual_le
    (q a : J→ℂ) (hq : ∀ i,q i≠0) (ε : ℂ) {W B R : ℝ} (hW : 0<W)
    (hB₀ : 0≤B) (hR₀ : 0≤R) (hB : ∀ i,‖a i‖≤B) (hR : ∀ i e,‖q i/q e‖≤R)
    (hε : ‖ε‖≤(Real.sqrt ((l+1:ℝ)*W))⁻¹) :
    ginibreComplexFrobeniusSq (Matrix.diagonal (fun i ↦ ε*a i)*(1-crossoverArcAmplitudeMeanKernel q)*
      crossoverArcAmplitudeStaircase q)≤4*(B*R)^2/W := by
  let A := Matrix.diagonal (fun i ↦ ε*a i)*(1-crossoverArcAmplitudeMeanKernel q)*crossoverArcAmplitudeStaircase q
  let u (p : J×J) := ‖A p.1 p.2‖
  have hZ (p : J×J) (hp : p∉crossoverSourceExceptionalCuts (l+1)) : u p=0 := by
    unfold u A
    rw [crossoverArcAmplitudeStaircaseResidual_apply,crossoverArcAmplitudeCutFraction_eq_off_exceptionalCuts q hq _ _ hp]
    by_cases h : p.2 < p.1 <;> simp [h]
  have hBound (p : J×J) : |u p|≤(B*R)/Real.sqrt (((l+1:ℕ):ℝ)*W) := by
    obtain ⟨i,e⟩ := p
    have hf := crossoverArcAmplitudeCutFraction_mem_Icc q hq i e
    have hD : ‖(if e < i then (1:ℂ) else 0)-(crossoverArcAmplitudeCutFraction q i e:ℂ)‖≤1 := by
      by_cases h : e < i
      · simp only [ite_eq_left h,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real]
        exact abs_le.mpr ⟨by linarith [hf.2],by linarith [hf.1]⟩
      · simp only [ite_eq_right h,zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg hf.1]
        exact hf.2
    change |‖A i e‖|≤_
    rw [abs_of_nonneg (norm_nonneg _)]
    unfold A
    rw [crossoverArcAmplitudeStaircaseResidual_apply,norm_mul,norm_mul,norm_mul]
    calc
      _ ≤ (‖ε‖*B*R)*1 := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hB i) (norm_nonneg ε)) (hR i e)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB₀)) hD (norm_nonneg _) (by positivity)
      _ = (B*R)*‖ε‖ := by ring
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa [Nat.cast_succ] using hε) (mul_nonneg hB₀ hR₀)
  have h := crossoverSourceExceptionalCuts_sq_sum_le (L:=l+1) (C:=B*R) (by omega) hW u hZ
    (fun p _ ↦ hBound p)
  rw [Fintype.sum_prod_type] at h
  unfold ginibreComplexFrobeniusSq
  rw [Finset.sum_comm]
  exact h

end NHBandPoisson
