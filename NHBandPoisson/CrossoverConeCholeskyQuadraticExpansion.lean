module

public import NHBandPoisson.CrossoverConeActualMarkovJoint
public import NHBandPoisson.CrossoverConeWeylGeneratorComparison
public import NHBandPoisson.CrossoverCholeskyTangentIsometry

/-! A factor near the identity is determined to second order by the
lower-triangular projection of its Gram displacement. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k

theorem norm_crossoverCholeskyTangentFromHermitian_le {k : ℕ} (X : M[k]) :
    ‖crossoverCholeskyTangentFromHermitian k X‖ ≤ ‖X‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg X)).mpr
  intro i j
  unfold crossoverCholeskyTangentFromHermitian
  split_ifs with h hi
  · exact Matrix.norm_entry_le_entrywise_sup_norm X
  · rw [norm_div,Complex.norm_ofNat]
    calc
      ‖X i i‖/2 ≤ ‖X i i‖ := by nlinarith [norm_nonneg (X i i)]
      _ ≤ _ := Matrix.norm_entry_le_entrywise_sup_norm X
  · simp [norm_nonneg]

theorem crossoverCholeskyTangentFromHermitian_sub {k : ℕ} (X Y : M[k]) :
    crossoverCholeskyTangentFromHermitian k (X-Y) =
      crossoverCholeskyTangentFromHermitian k X - crossoverCholeskyTangentFromHermitian k Y := by
  ext i j
  simp only [crossoverCholeskyTangentFromHermitian,Matrix.sub_apply]
  split_ifs <;> ring

theorem crossoverCholeskyTangentFromHermitian_add {k : ℕ} (X Y : M[k]) :
    crossoverCholeskyTangentFromHermitian k (X+Y) =
      crossoverCholeskyTangentFromHermitian k X + crossoverCholeskyTangentFromHermitian k Y := by
  ext i j
  simp only [crossoverCholeskyTangentFromHermitian,Matrix.add_apply]
  split_ifs <;> ring

theorem crossoverCholeskyTangentFromHermitian_smul {k : ℕ} (s : ℝ) (X : M[k]) :
    crossoverCholeskyTangentFromHermitian k (s • X) =
      s • crossoverCholeskyTangentFromHermitian k X := by
  ext i j
  simp only [crossoverCholeskyTangentFromHermitian,Matrix.smul_apply,Complex.real_smul]
  split_ifs <;> ring

theorem crossoverCholeskyTangentFromHermitian_lower_symm {k : ℕ} (D : M[k])
    (hL : D.IsLowerTriangular) (hD : ∀ i, star (D i i) = D i i) :
    crossoverCholeskyTangentFromHermitian k (D+Dᴴ) = D := by
  ext i j
  simp only [crossoverCholeskyTangentFromHermitian,Matrix.add_apply,Matrix.conjTranspose_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [ite_eq_right hij.not_gt,ite_eq_right hij.ne,hL hij]
  · simp only [lt_irrefl,ite_false,ite_true,hD]
    ring
  · simp only [ite_eq_left hji,hL hji,star_zero,add_zero]

theorem norm_crossoverConeMatrix_mul_le_rank_mul {k : ℕ} (X Y : M[k]) :
    ‖X*Y‖ ≤ (k:ℝ)*‖X‖*‖Y‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l : Fin k, ‖X‖*‖Y‖ := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm X)
        (Matrix.norm_entry_le_entrywise_sup_norm Y) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

set_option maxHeartbeats 2300000 in
theorem norm_crossoverCholeskyLowerFactor_sub_quadratic_le {k : ℕ} (A : M[k+1])
    (hA : A.IsLowerTriangular) (hD : ∀ i, star (A i i)=A i i)
    (hNear : ‖A-1‖ ≤ 1/(2*((k+1:ℕ):ℝ))) :
    let Δ := A*Aᴴ-1
    let V := crossoverCholeskyTangentFromHermitian (k+1) Δ
    ‖A-1-(V-crossoverCholeskyTangentFromHermitian (k+1) (V*Vᴴ))‖ ≤
      12*((k+1:ℕ):ℝ)^2*‖Δ‖^3 := by
  intro Δ V
  let n : ℝ := ((k+1:ℕ):ℝ)
  let T := crossoverCholeskyTangentFromHermitian (k+1)
  let D := A-1
  have hn : 0 < n := by unfold n; positivity
  have hDL : D.IsLowerTriangular := by
    intro i j hij
    have h : i < j := hij
    change A i j-(1:M[k+1]) i j=0
    rw [hA hij,Matrix.one_apply_ne h.ne,sub_zero]
  have hDD (i : Fin (k+1)) : star (D i i)=D i i := by
    simp only [D,Matrix.sub_apply,Matrix.one_apply_eq,star_sub,hD,star_one]
  have hExp : Δ = D+Dᴴ+D*Dᴴ := by
    have hAA : A=1+D := by unfold D; abel
    unfold Δ
    conv_lhs => rw [hAA]
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one]
    noncomm_ring
  have hEq : D = V - T (D*Dᴴ) := by
    change D = T Δ - T (D*Dᴴ)
    rw [← crossoverCholeskyTangentFromHermitian_sub,hExp,add_sub_cancel_right,
      crossoverCholeskyTangentFromHermitian_lower_symm D hDL hDD]
  have hV : ‖V‖ ≤ ‖Δ‖ := norm_crossoverCholeskyTangentFromHermitian_le Δ
  have hQuad : ‖T (D*Dᴴ)‖ ≤ n*‖D‖^2 := by
    apply (norm_crossoverCholeskyTangentFromHermitian_le (D*Dᴴ)).trans
    have h := norm_crossoverConeMatrix_mul_le_rank_mul D Dᴴ
    rw [Matrix.norm_conjTranspose] at h
    exact h.trans_eq (by unfold n; ring)
  have hHalf : n*‖D‖ ≤ (1/2:ℝ) := by
    have h := (le_div_iff₀ (by positivity : 0<2*n)).mp hNear
    nlinarith only [h]
  have hDΔ : ‖D‖ ≤ 2*‖Δ‖ := by
    have h := (congrArg norm hEq).trans_le (norm_sub_le _ _)
    have hL := mul_le_mul_of_nonneg_right hHalf (norm_nonneg D)
    nlinarith only [h,hL,hV,hQuad]
  have hDV : ‖D-V‖ ≤ 4*n*‖Δ‖^2 := by
    have he : D-V= -T (D*Dᴴ) := by
      conv_lhs => rw [hEq]
      abel
    rw [he,norm_neg]
    have h := pow_le_pow_left₀ (norm_nonneg D) hDΔ 2
    exact hQuad.trans ((mul_le_mul_of_nonneg_left h hn.le).trans_eq (by ring))
  change ‖D-(V-T (V*Vᴴ))‖ ≤ _
  have he : D-(V-T (V*Vᴴ)) = T (V*Vᴴ-D*Dᴴ) := by
    have h := crossoverCholeskyTangentFromHermitian_sub (V*Vᴴ) (D*Dᴴ)
    change T (V*Vᴴ-D*Dᴴ) = T (V*Vᴴ)-T (D*Dᴴ) at h
    rw [h]
    nth_rw 1 [hEq]
    abel
  rw [he]
  apply (norm_crossoverCholeskyTangentFromHermitian_le _).trans
  rw [← norm_neg (V*Vᴴ-D*Dᴴ),neg_sub]
  have hSplit : D*Dᴴ-V*Vᴴ=(D-V)*Dᴴ+V*(D-V)ᴴ := by
    rw [Matrix.conjTranspose_sub D V]
    noncomm_ring
  rw [hSplit]
  apply (norm_add_le _ _).trans
  have h1 := norm_crossoverConeMatrix_mul_le_rank_mul (D-V) Dᴴ
  have h2 := norm_crossoverConeMatrix_mul_le_rank_mul V (D-V)ᴴ
  rw [Matrix.norm_conjTranspose] at h1 h2
  calc
    _ ≤ n*(‖D‖+‖V‖)*‖D-V‖ := by
      have h := add_le_add h1 h2
      exact h.trans_eq (by unfold n; ring)
    _ ≤ n*(3*‖Δ‖)*(4*n*‖Δ‖^2) := by
      have h : ‖D‖+‖V‖ ≤ 3*‖Δ‖ := by linarith only [hDΔ,hV]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h hn.le) hDV (norm_nonneg _) (by positivity)
    _ = _ := by unfold n; ring

theorem eventually_norm_crossoverPositiveConeCholeskyFactor_sub_quadratic_le (k : ℕ) :
    ∀ᶠ P : P[k+1] in 𝓝 (crossoverConeDiagonalState (0 : Fin (k+1) → ℝ)),
      let Δ := P.val-1
      let V := crossoverCholeskyTangentFromHermitian (k+1) Δ
      ‖crossoverPositiveConeCholeskyFactor k P-1-
        (V-crossoverCholeskyTangentFromHermitian (k+1) (V*Vᴴ))‖ ≤
        12*((k+1:ℕ):ℝ)^2*‖Δ‖^3 := by
  let A := crossoverPositiveConeCholeskyFactor k
  let P₀ := crossoverConeDiagonalState (0 : Fin (k+1) → ℝ)
  have hA₀ : A P₀=1 := by
    unfold A P₀
    rw [crossoverPositiveConeCholeskyFactor_diagonalState]
    simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  have hCont : Continuous (fun P : P[k+1] ↦ ‖A P-1‖) :=
    ((continuous_crossoverPositiveConeCholeskyFactor k).sub continuous_const).norm
  have hT : Tendsto (fun P : P[k+1] ↦ ‖A P-1‖) (𝓝 P₀) (𝓝 0) := by
    simpa only [hA₀,sub_self,norm_zero] using (hCont.continuousAt (x := P₀)).tendsto
  have hNear := hT.eventually_lt_const (show (0:ℝ) < 1/(2*((k+1:ℕ):ℝ)) by positivity)
  filter_upwards [hNear] with P hP
  let p := (crossoverPositiveConeCholeskyChart k).symm P
  obtain ⟨hL,hD⟩ := crossoverCholeskyStateFromEndpoints_lower_and_diag k p
  have hD' (i : Fin (k+1)) : star (A P i i) = A P i i := by
    change star ((crossoverCholeskyStateFromEndpoints k p).2 i i) =
      (crossoverCholeskyStateFromEndpoints k p).2 i i
    rw [hD i,Complex.star_def,Complex.conj_ofReal]
  have h := norm_crossoverCholeskyLowerFactor_sub_quadratic_le (A P) hL hD' hP.le
  have hG : A P*(A P)ᴴ=P.val := crossoverPositiveConeCholeskyFactor_gram k P
  dsimp only at h
  rw [hG] at h
  exact h

end NHBandPoisson
