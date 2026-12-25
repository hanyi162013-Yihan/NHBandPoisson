module

public import NHBandPoisson.GinibreComplexIntervalSketch

/-! Choosing the most demanding column of the interval shear
normalizes its entire entrywise norm by one Gaussian readout. -/

@[expose] public noncomputable section

open Matrix
open scoped InnerProductSpace ComplexConjugate NNReal

namespace NHBandPoisson

variable {L k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin L
local notation "M" => Matrix I I ℂ
local notation "V" => I → ℂ

def ginibreComplexIntervalScore (A : J → M) (s : Finset J) (y : J → V) (v : V) : ℝ :=
  ‖ginibreComplexIntervalReadout A s y v‖ /
    (ginibreIntervalMaximumWeight (ginibreComplexIntervalWeights A) s
      (ginibreComplexVectorRealification v):ℝ)

theorem ginibreComplexIntervalScore_nonneg (A : J → M) (s : Finset J) (y : J → V) (v : V) :
    0≤ginibreComplexIntervalScore A s y v :=
  div_nonneg (norm_nonneg _) (NNReal.coe_nonneg _)

theorem ginibreComplexIntervalReadout_column (A : J → M) (R : M) (s : Finset J) (η : J → V) (j : I) :
    ginibreComplexIntervalReadout A s (fun i ↦ star (η i)) (fun a ↦ R a j) =
      ((∑ i∈s, η i ᵥ* A i) ᵥ* R) j := by
  rw [sum_vecMul]
  simp only [ginibreComplexIntervalReadout,Finset.sum_apply,vecMul_vecMul,Pi.star_apply,
    ← Complex.star_def,star_star]
  rfl

private theorem ginibreComplexIntervalReadout_eq_zero_of_weight_eq_zero
    (A : J → M) (s : Finset J) (y : J → V) (v : V)
    (h : ginibreIntervalMaximumWeight (ginibreComplexIntervalWeights A) s
      (ginibreComplexVectorRealification v)=0) :
    ginibreComplexIntervalReadout A s y v=0 := by
  unfold ginibreComplexIntervalReadout
  apply Finset.sum_eq_zero
  intro i hi
  have hNorm : ‖ginibreComplexIntervalWeights A i (ginibreComplexVectorRealification v)‖₊≤0 := by
    rw [← h]
    exact Finset.le_sup (f:=fun a ↦ ‖ginibreComplexIntervalWeights A a (ginibreComplexVectorRealification v)‖₊) hi
  have hA : ginibreComplexVectorRealification (A i *ᵥ v)=0 := by
    have h' := le_antisymm hNorm bot_le
    have he : ginibreComplexIntervalWeights A i (ginibreComplexVectorRealification v)=0 :=
      nnnorm_eq_zero.mp h'
    exact (gaussianMatrixReadout_realification_eq _ _).symm.trans he
  have hV : A i *ᵥ v=0 := by
    apply (ginibreComplexColumnRealificationEquiv I).injective
    simp only [ginibreComplexColumnRealificationEquiv_apply,hA]
    symm
    apply WithLp.ofLp_injective
    funext p
    simp [ginibreComplexVectorRealification]
  simp [hV]

theorem ginibreComplexIntervalReadout_column_norm_le
    (A : J → M) (R : M) (s : Finset J) (η : J → V) (j : I)
    {C : ℝ} (hC : 0≤C)
    (hA : ∀ i∈s, ‖ginibreComplexVectorRealification (fun a ↦ (A i*R) a j)‖≤C) :
    ‖((∑ i∈s, η i ᵥ* A i) ᵥ* R) j‖ ≤
      C*ginibreComplexIntervalScore A s (fun i ↦ star (η i)) (fun a ↦ R a j) := by
  let v : V := fun a ↦ R a j
  let y (i : J) := star (η i)
  let d := ginibreIntervalMaximumWeight (ginibreComplexIntervalWeights A) s
    (ginibreComplexVectorRealification v)
  have hD : (d:ℝ)≤C := by
    rw [← Real.coe_toNNReal C hC]
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro i hi
    apply NNReal.coe_le_coe.mp
    change ‖ginibreComplexIntervalWeights A i (ginibreComplexVectorRealification v)‖≤_
    rw [Real.coe_toNNReal _ hC,show ginibreComplexIntervalWeights A i (ginibreComplexVectorRealification v)=
      ginibreComplexVectorRealification (A i *ᵥ v) from gaussianMatrixReadout_realification_eq _ _]
    exact hA i hi
  rw [← ginibreComplexIntervalReadout_column A R s η j]
  change ‖ginibreComplexIntervalReadout A s y v‖≤C*(‖ginibreComplexIntervalReadout A s y v‖/(d:ℝ))
  by_cases hd : d=0
  · rw [ginibreComplexIntervalReadout_eq_zero_of_weight_eq_zero A s y v hd]
    simp
  · have hp : 0<(d:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hd)
    have hRatio : 1≤C/(d:ℝ) := (one_le_div₀ hp).mpr hD
    calc
      _ = 1*‖ginibreComplexIntervalReadout A s y v‖ := (one_mul _).symm
      _ ≤ (C/(d:ℝ))*‖ginibreComplexIntervalReadout A s y v‖ :=
        mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)
      _ = _ := by ring

theorem exists_ginibreComplexIntervalShear_norm_le (hk : 0<k)
    (A : J → M) (R : M) (s : Finset J) (η : J → V)
    {C : ℝ} (hC : 0≤C)
    (hA : ∀ i∈s, ∀ j, ‖ginibreComplexVectorRealification (fun a ↦ (A i*R) a j)‖≤C) :
    ∃ j : I, ‖(∑ i∈s, η i ᵥ* A i) ᵥ* R‖≤
      C*ginibreComplexIntervalScore A s (fun i ↦ star (η i)) (fun a ↦ R a j) := by
  let x := (∑ i∈s, η i ᵥ* A i) ᵥ* R
  have hu : (Finset.univ : Finset I).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' hu (fun b ↦ ‖x b‖)
  refine ⟨j,?_⟩
  have h : ‖x‖≤‖x j‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro b
    exact (Finset.le_sup' (f:=fun b ↦ ‖x b‖) (Finset.mem_univ b)).trans_eq hj
  exact h.trans (ginibreComplexIntervalReadout_column_norm_le A R s η j hC (fun i hi ↦ hA i hi j))

end NHBandPoisson
