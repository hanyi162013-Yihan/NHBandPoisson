module

public import NHBandPoisson.CrossoverAdjacentWickRows

/-! The variance on a cyclic Gaussian field is the sum of the
crossing covariances at all lags for any fixed adjacent Wick cubic. -/

@[expose] public noncomputable section

open Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
variable (c : B→ℝ) (a : B→Fin 3→Fin 2) (u : B→Fin 3→I)

def crossoverAdjacentWickLocal {L : ℕ} (w : ℕ→ℝ) (m : ℕ) (i : Fin L) (x : Fin L×I→ℝ) : ℝ :=
  ∑ b,c b*crossoverFilteredWickTriple (fun d ↦ crossoverAdjacentWickRow w m i (a b d) (u b d)) x

def crossoverAdjacentWickScore {L : ℕ} (w : ℕ→ℝ) (m : ℕ) (x : Fin L×I→ℝ) : ℝ :=
  (Real.sqrt L)⁻¹*∑ i,crossoverAdjacentWickLocal c a u w m i x

def crossoverAdjacentWickCrossing {L : ℕ} [NeZero L] (w : ℕ→ℝ) (h : Fin L) : ℝ :=
  ∑ b,∑ b',c b*c b'*(∑ e : Equiv.Perm (Fin 3),∏ i,
    if u b i=u b' (e i) then crossoverScalarFilterLagCovariance L w
      (h+Fin.ofNat L (a b i).val-Fin.ofNat L (a b' (e i)).val).val else 0)

set_option maxHeartbeats 6000000 in
theorem integrable_and_integral_crossoverAdjacentWickLocal_mul {L : ℕ} [NeZero L]
    (w : ℕ→ℝ) (i j : Fin L) :
    let μ := Measure.pi (fun _ : Fin L×I ↦ gaussianReal 0 1)
    Integrable (fun x ↦ crossoverAdjacentWickLocal c a u w L i x*
      crossoverAdjacentWickLocal c a u w L j x) μ ∧
    (∫ x,crossoverAdjacentWickLocal c a u w L i x*crossoverAdjacentWickLocal c a u w L j x ∂μ)=
      crossoverAdjacentWickCrossing c a u w (j-i) := by
  intro μ
  let A (i : Fin L) (b : B) (d : Fin 3) := crossoverAdjacentWickRow w L i (a b d) (u b d)
  let P (b b' : B) (x : Fin L×I→ℝ) := (c b*c b')*
    (crossoverFilteredWickTriple (A i b) x*crossoverFilteredWickTriple (A j b') x)
  have hP (b b' : B) : Integrable (P b b') μ :=
    (integrable_crossoverFilteredWickTriple_mul (A i b) (A j b')).const_mul _
  have h : (fun x ↦ crossoverAdjacentWickLocal c a u w L i x*crossoverAdjacentWickLocal c a u w L j x)=
      fun x ↦ ∑ b,∑ b',P b b' x := by
    funext x
    unfold crossoverAdjacentWickLocal
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ by unfold P A; ring
  let S : Finset B := Finset.univ
  rw [h]
  refine ⟨integrable_finsetSum S fun b _ ↦ integrable_finsetSum S fun b' _ ↦ hP b b',?_⟩
  change (∫ x,(∑ b,∑ b',P b b' x) ∂μ)=_
  rw [integral_finsetSum S fun b _ ↦ integrable_finsetSum S fun b' _ ↦ hP b b']
  simp_rw [integral_finsetSum S fun b' _ ↦ hP _ b']
  unfold crossoverAdjacentWickCrossing
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  unfold P
  rw [integral_const_mul,integral_crossoverFilteredWickTriple_mul]
  simp only [A,sum_crossoverAdjacentWickRow_mul]

set_option maxHeartbeats 7000000 in
theorem integral_sq_crossoverAdjacentWickScore {L : ℕ} [NeZero L] (w : ℕ→ℝ) :
    let μ := Measure.pi (fun _ : Fin L×I ↦ gaussianReal 0 1)
    (∫ x,(crossoverAdjacentWickScore c a u w L x)^2 ∂μ)=∑ h : Fin L,crossoverAdjacentWickCrossing c a u w h := by
  intro μ
  let X (i : Fin L) := crossoverAdjacentWickLocal c a u w L i
  let F (j : Fin L) := crossoverAdjacentWickCrossing c a u w j
  have hI (i j : Fin L) : Integrable (fun x ↦ X i x*X j x) μ :=
    (integrable_and_integral_crossoverAdjacentWickLocal_mul c a u w i j).1
  have hM (i j : Fin L) : (∫ x,X i x*X j x ∂μ)=F (j-i) :=
    (integrable_and_integral_crossoverAdjacentWickLocal_mul c a u w i j).2
  have hSq (x : Fin L×I→ℝ) : (crossoverAdjacentWickScore c a u w L x)^2=
      (L:ℝ)⁻¹*(∑ i,∑ j,X i x*X j x) := by
    unfold crossoverAdjacentWickScore
    rw [mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg L)]
    change (L:ℝ)⁻¹*(∑ i,X i x)^2=_
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hSum (i : Fin L) : (∑ j,F (j-i))=∑ j,F j := by
    let e : Equiv.Perm (Fin L) := Equiv.addRight (-i)
    have he (j : Fin L) : e j=j-i := by simp [e,sub_eq_add_neg]
    simp only [← he]
    exact Equiv.sum_comp e F
  simp_rw [hSq,integral_const_mul]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j),hM,hSum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L)),one_mul]

end NHBandPoisson
