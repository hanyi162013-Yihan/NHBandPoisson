module

public import NHBandPoisson.CrossoverBulkCompactTraceStencils
public import NHBandPoisson.CrossoverCenterAngularConjugationError

/-! Right and left trivializations have the same fixed-lag averages
when the conjugating unitary path changes slowly on the cyclic mesh. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "G" => ComplexUnitary (Fin (k+1))

theorem norm_sub_crossoverBulkCompactTraceLag_siteConjugate_le (u : J→G) (Y : J→M)
    {e : ℝ} (he : 0≤e) (hu : ∀ i,‖(u (finRotate (l+1) i)).val-(u i).val‖≤e) (j : J) :
    ‖crossoverBulkCompactTraceLag (fun i ↦ (u i).val*Y i*(u i).valᴴ) j-
      crossoverBulkCompactTraceLag Y j‖≤
      2*(k+1:ℝ)*e*(cyclicBlockDistance j 0:ℝ)*(∑ i,‖Y i‖^2) := by
  let Z (i : J) := (u i).val*Y i*(u i).valᴴ
  let C : ℝ := 2*(k+1:ℝ)*e*(cyclicBlockDistance j 0:ℝ)
  have hC : 0≤C := by unfold C; positivity
  have hD (i : J) : cyclicBlockDistance i (i+j)=cyclicBlockDistance j 0 := by
    rw [cyclicBlockDistance_comm j 0]
    simp only [cyclicBlockDistance,sub_zero,show i+j-i=j by abel]
  have hSite (i : J) : ‖(u i).val-(u (i+j)).val‖≤e*(cyclicBlockDistance j 0:ℝ) := by
    rw [← hD i]
    exact norm_sub_le_cyclicBlockDistance_mul_of_neighbor (fun j ↦ (u j).val) e hu i (i+j)
  have hLag (i : J) : ‖(Z i*Z (i+j)).trace-(Y i*Y (i+j)).trace‖≤
      C*((‖Y i‖^2+‖Y (i+j)‖^2)/2) := by
    refine (norm_trace_unitary_conjugate_pair_sub_le (u i) (u (i+j)) (Y i) (Y (i+j))).trans ?_
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hSite i) (by norm_num : (0:ℝ)≤2)) (norm_nonneg (Y (i+j))))
        (by positivity : 0≤((k+1:ℕ):ℝ)*‖Y i‖)
    have hEq : ((k+1:ℕ):ℝ)*‖Y i‖*(2*(e*(cyclicBlockDistance j 0:ℝ))*‖Y (i+j)‖)=
        C*(‖Y i‖*‖Y (i+j)‖) := by unfold C; push_cast; ring
    rw [hEq] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    nlinarith only [sq_nonneg (‖Y i‖-‖Y (i+j)‖)]
  change ‖crossoverBulkCompactTraceLag Z j-crossoverBulkCompactTraceLag Y j‖≤C*_
  unfold crossoverBulkCompactTraceLag
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hLag i).trans_eq ?_)
  have hShift : (∑ i,‖Y (i+j)‖^2)=∑ i,‖Y i‖^2 :=
    Equiv.sum_comp (Equiv.addRight j) (fun i ↦ ‖Y i‖^2)
  rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,hShift]
  ring

theorem norm_sub_crossoverBulkCompactTraceLag_siteConjugate_int_le (u : J→G) (Y : J→M)
    {e : ℝ} (he : 0≤e) (hu : ∀ i,‖(u (finRotate (l+1) i)).val-(u i).val‖≤e) (j : ℤ) :
    ‖crossoverBulkCompactTraceLag (fun i ↦ (u i).val*Y i*(u i).valᴴ) (Int.cast j)-
      crossoverBulkCompactTraceLag Y (Int.cast j)‖≤2*(k+1:ℝ)*e*(j.natAbs:ℝ)*(∑ i,‖Y i‖^2) := by
  apply (norm_sub_crossoverBulkCompactTraceLag_siteConjugate_le u Y he hu (Int.cast j)).trans
  have h := cyclicBlockDistance_le_natAbs_of_shift (0:J) (Int.cast j) j (zero_add _)
  rw [cyclicBlockDistance_comm] at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)) (by positivity)

end NHBandPoisson
