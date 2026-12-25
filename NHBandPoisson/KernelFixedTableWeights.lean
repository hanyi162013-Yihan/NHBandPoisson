module

public import NHBandPoisson.KernelReferenceTableEnvelope
public import NHBandPoisson.OpenKernelD2Prefactor
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Separate the independent reference table weights from their finite
orientation sums, as used in the normalized table law of Appendix D. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W k n : ℕ}

abbrev KernelFullTable (n : ℕ) := Σ _ : Fin (n+1) → ℕ, Fin (n+1) → Fin (n+1) → ℕ

noncomputable def kernelFeasibleTables (W n : ℕ) : Finset (KernelFullTable n) :=
  (kernelAllForcedProfiles W n).sigma (fun l ↦
    canonicalSupportedTables (kernelFullRowCapacity W l) (kernelFullRowCapacity W l) OpenAdjacent)

noncomputable def kernelFeasibleTableReferenceWeight (W : ℕ) (q : ℝ) (x : KernelFullTable n) : ℝ :=
  kernelReferenceTableProduct ((W : ℝ)*q) x.1 (kernelFullRowCapacity W x.1) x.2

noncomputable def kernelReferenceSignSum (a d : Fin W) (z : ℂ) (y : Fin n → ℝ) (x : KernelFullTable n) : ℝ :=
  kernelForcedEndpointFactor a d x.1 * ∑ κ : OpenPathEdgeAssignment n,
    if ∀ i j, pathMarkedCells κ i j ≤ x.2 i j then
      kernelNormalizedMarkProduct W κ x.2 * kernelReferenceLocalProduct a d z (kernelFullRowCapacity W x.1) y κ
    else 0

noncomputable def kernelReferenceTableAngleWeight (k : ℕ) (hk : 0 < k) (z : ℂ) (y : Fin n → ℝ)
    (θ : ℝ) (x : KernelFullTable n) : ℝ :=
  θ * kernelReferenceSignSum (0 : Fin (k+1)) 0 z y x +
    (1-θ) * kernelReferenceSignSum 0 (kernelReferenceTransverseIndex k hk) z y x

theorem kernelReferenceProfileSum_eq_signSum (a d : Fin W) (z : ℂ) (y : Fin n → ℝ)
    (l : Fin (n+1) → ℕ) : kernelReferenceProfileSum a d z y l =
      ∑ B ∈ canonicalSupportedTables (kernelFullRowCapacity W l) (kernelFullRowCapacity W l) OpenAdjacent,
        kernelFeasibleTableReferenceWeight W (‖z‖^2) ⟨l,B⟩ * kernelReferenceSignSum a d z y ⟨l,B⟩ := by
  unfold kernelReferenceProfileSum kernelReferenceSignSum kernelFeasibleTableReferenceWeight
  simp_rw [kernelMarkedFullTables,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  split_ifs <;> ring

theorem kernelReferenceBranchSum_eq_feasibleTableSum (a d : Fin W) (z : ℂ) (y : Fin n → ℝ) :
    kernelReferenceBranchSum a d z y = ∑ x ∈ kernelFeasibleTables W n,
      kernelFeasibleTableReferenceWeight W (‖z‖^2) x * kernelReferenceSignSum a d z y x := by
  unfold kernelReferenceBranchSum kernelFeasibleTables
  rw [Finset.sum_sigma]
  exact Finset.sum_congr rfl fun l _ ↦ kernelReferenceProfileSum_eq_signSum a d z y l

theorem kernelReferenceTerminalMixture_eq_feasibleTableSum (hk : 0 < k) (z : ℂ) (y : Fin n → ℝ) (θ : ℝ) :
    kernelReferenceTerminalMixture k hk z y θ = ∑ x ∈ kernelFeasibleTables (k+1) n,
      kernelFeasibleTableReferenceWeight (k+1) (‖z‖^2) x * kernelReferenceTableAngleWeight k hk z y θ x := by
  unfold kernelReferenceTerminalMixture
  simp_rw [kernelReferenceBranchSum_eq_feasibleTableSum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold kernelReferenceTableAngleWeight
  ring

theorem kernelReferenceSignSum_nonneg (a d : Fin W) (z : ℂ) (y : Fin n → ℝ) (x : KernelFullTable n) :
    0 ≤ kernelReferenceSignSum a d z y x := by
  unfold kernelReferenceSignSum
  apply mul_nonneg (kernelForcedEndpointFactor_nonneg a d x.1)
  apply Finset.sum_nonneg
  intro κ _
  split
  · exact mul_nonneg (kernelNormalizedMarkProduct_nonneg W κ x.2) (kernelReferenceLocalProduct_pos a d z _ y κ).le
  · exact le_rfl

theorem kernelReferenceSignSum_upper (hW : 2 ≤ W) (a d : Fin W) (z : ℂ) (hz : ‖z‖^2≤1) (y : Fin n → ℝ)
    (D : ℝ) (hD : 0 ≤ D) (hy : ∀ i, |y i|≤D) (x : KernelFullTable n) (hx : x ∈ kernelFeasibleTables W n) :
    kernelReferenceSignSum a d z y x ≤ (2 : ℝ)^n * (Real.exp (2*D)*(1+3*(W : ℝ)))^(n+1) := by
  let U := (Real.exp (2*D)*(1+3*(W : ℝ)))^(n+1)
  unfold kernelReferenceSignSum
  have hT := (Finset.mem_sigma.mp hx).2
  have hu : 0 ≤ U := by unfold U; positivity
  have hsum : (∑ κ : OpenPathEdgeAssignment n,
      if ∀ i j, pathMarkedCells κ i j ≤ x.2 i j then
        kernelNormalizedMarkProduct W κ x.2 * kernelReferenceLocalProduct a d z (kernelFullRowCapacity W x.1) y κ else 0)
      ≤ ∑ _κ : OpenPathEdgeAssignment n, U := by
    apply Finset.sum_le_sum
    intro κ _
    split
    · have hMark := kernelNormalizedMarkProduct_le_one (by omega : 0 < W) x.1 κ x.2 hT
      exact (mul_le_of_le_one_left (kernelReferenceLocalProduct_pos a d z _ y κ).le hMark).trans
        (kernelReferenceLocalProduct_envelope a d z hz _ y κ D hD hy).2
    · exact hu
  calc
    _ ≤ kernelForcedEndpointFactor a d x.1 * ∑ _κ : OpenPathEdgeAssignment n, U :=
      mul_le_mul_of_nonneg_left hsum (kernelForcedEndpointFactor_nonneg a d x.1)
    _ ≤ ∑ _κ : OpenPathEdgeAssignment n, U :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ hu) (kernelForcedEndpointFactor_le_one hW a d x.1)
    _ = _ := by simp [nsmul_eq_mul,card_openPathEdgeAssignment,U]

theorem kernelReferenceTableAngleWeight_upper (hk : 0 < k) (z : ℂ) (hz : ‖z‖^2≤1) (y : Fin n → ℝ)
    (D : ℝ) (hD : 0 ≤ D) (hy : ∀ i, |y i|≤D) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (x : KernelFullTable n) (hx : x ∈ kernelFeasibleTables (k+1) n) :
    kernelReferenceTableAngleWeight k hk z y θ x ≤ (2 : ℝ)^n * (Real.exp (2*D)*(1+3*((k+1 : ℕ) : ℝ)))^(n+1) := by
  let U := (2 : ℝ)^n * (Real.exp (2*D)*(1+3*((k+1 : ℕ) : ℝ)))^(n+1)
  unfold kernelReferenceTableAngleWeight
  calc
    _ ≤ θ*U+(1-θ)*U := add_le_add
      (mul_le_mul_of_nonneg_left (kernelReferenceSignSum_upper (by omega) 0 0 z hz y D hD hy x hx) hθ)
      (mul_le_mul_of_nonneg_left (kernelReferenceSignSum_upper (by omega) 0 _ z hz y D hD hy x hx) (sub_nonneg.mpr hθ'))
    _ = _ := by change θ*U+(1-θ)*U=U; ring

end NHBandPoisson
