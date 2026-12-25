module

public import NHBandPoisson.GinibreCyclicIncrementInverse
public import NHBandPoisson.GinibreCyclicAngularErrors
public import NHBandPoisson.GinibreAngularInverseMemory

/-! The uniform nonlinear inverse has the two memory bounds of Lemma 11.22(3). -/

@[expose] public noncomputable section

open Matrix Function Set NormedSpace
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem exists_ginibreCyclicIncrementChart (hk : 0 < k) {qMax : ℝ}
    (hqMax₀ : 0 ≤ qMax) (hqMax₁ : qMax < 1) :
    ∃ r s b C : ℝ, 0<r ∧ 0<s ∧ 0<b ∧ b<1 ∧ 0<C ∧
      ∀ (l : ℕ), ∀ q ∈ Icc (0:ℝ) qMax, ∀ ζ : Fin (l+1) → M,
        (∀ j, (ζ j).IsHermitian ∧ ‖ζ j‖≤s) →
        let prev := ((finRotate (l+1)).symm : Fin (l+1) → Fin (l+1))
        let β₀ := ginibreAngularIncrementWeight q
        let β₁ := 1-β₀
        ∃ ξ : Fin (l+1) → M, ‖ξ‖≤r ∧ (∀ j, (ξ j).IsHermitian) ∧
          ginibreCyclicIncrementTransfer prev β₀ β₁ ξ=ζ ∧
          (∀ j, ξ j=ginibreIncrementRecursionStep β₀ β₁ (ξ (prev j)) (ζ j)) ∧
          (∀ ψ : Fin (l+1) → M, ‖ψ‖≤r → (∀ j, (ψ j).IsHermitian) →
            (∀ j, ψ j=ginibreIncrementRecursionStep β₀ β₁ (ψ (prev j)) (ζ j)) → ψ=ξ) ∧
          (∀ j, ‖ξ j‖ ≤ C*ginibreGeometricMemory prev b (fun i ↦ ‖ζ i‖) j) ∧
          (∀ j, ‖ξ j-ginibreCyclicLinearFilterInverse prev β₀ β₁ (l+1) ζ j‖ ≤
            C*ginibreGeometricMemory prev b (fun i ↦ ‖ζ i‖^2) j) := by
  obtain ⟨r,s₀,η,hr,hs₀,hη,hInverse⟩ := exists_ginibreCyclicIncrementInverse (k:=k) hqMax₀ hqMax₁
  obtain ⟨D,d,ρ,hD,hd,hρ₀,hρ₁,hErr⟩ :=
    exists_norm_ginibreCyclicIncrement_sub_linearInverse_le (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨δ,hδ,_,_,hId⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  let a := max (η:ℝ) ρ
  let b := (1+a)/2
  have ha₀ : 0≤a := η.coe_nonneg.trans (le_max_left _ _)
  have ha₁ : a<1 := max_lt (show (η:ℝ)<1 from hη) hρ₁
  have hab : a<b := by dsimp [b]; linarith
  have hb₁ : b<1 := by dsimp [b]; linarith
  have hb₀ : 0<b := ha₀.trans_lt hab
  let K := 2/(1-a)
  have hK : 0<K := div_pos (by norm_num) (sub_pos.mpr ha₁)
  let s := min s₀ (min (δ/2) (d*(1-a)/K))
  have hs : 0<s := lt_min hs₀ (lt_min (by positivity) (by positivity))
  let D' := D*(K^2*(1-a)⁻¹)*(1-a/b)⁻¹*(1+b⁻¹)
  let C := max K D'
  have hC : 0<C := hK.trans_le (le_max_left _ _)
  refine ⟨r,s,b,C,hr,hs,hb₀,hb₁,hC,fun l q hq ζ hζ ↦ ?_⟩
  obtain ⟨ξ,hξ,hξH,hRec,hUnique,hGroup,hDecay⟩ := hInverse l q hq.1 hq.2 ζ
    (fun j ↦ ⟨(hζ j).1,(hζ j).2.trans (min_le_left _ _)⟩)
  let prev : Fin (l+1) → Fin (l+1) := (finRotate (l+1)).symm
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let Ψ := ginibreCyclicLinearFilterInverse (E:=M) prev β₀ β₁ (l+1)
  let v (j : Fin (l+1)) := ‖ζ j‖
  let u (j : Fin (l+1)) := ‖ξ j‖
  let e (j : Fin (l+1)) := ‖ξ j-Ψ ζ j‖
  have hForward : ginibreCyclicIncrementTransfer prev β₀ β₁ ξ=ζ := by
    funext j
    have hzδ : ‖ζ j‖<δ := ((hζ j).2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (by linarith)
    have h := hId (ζ j) hzδ
    have hOne : ginibreMatrixExponential (Complex.I • (0:M))=1 := by
      rw [smul_zero,ginibreMatrixExponential,exp_zero]
    rw [ginibreHermitianLogProduct,hOne,one_mul] at h
    unfold ginibreCyclicIncrementTransfer ginibreHermitianLogProduct
    rw [hGroup j,h]
  have hDen : 1-a≤1-(η:ℝ)^(l+1) := by
    have hPow : (η:ℝ)^(l+1)≤(η:ℝ) := by
      rw [pow_succ]
      exact mul_le_of_le_one_left η.coe_nonneg (pow_le_one₀ η.coe_nonneg (show (η:ℝ)≤1 from hη.le))
    exact sub_le_sub_left (hPow.trans (le_max_left _ _)) 1
  have hU (j : Fin (l+1)) : u j ≤ K*∑ m ∈ Finset.range (l+1), a^m*v (prev^[m] j) := by
    have hNum : (∑ m ∈ Finset.range (l+1), (η:ℝ)^m*(2*v (prev^[m] j))) ≤
        2*∑ m ∈ Finset.range (l+1), a^m*v (prev^[m] j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ η.coe_nonneg (le_max_left _ _) _) (norm_nonneg _))
        (by norm_num)
    calc
      _ ≤ (∑ m ∈ Finset.range (l+1), (η:ℝ)^m*(2*v (prev^[m] j)))/(1-(η:ℝ)^(l+1)) := hDecay j
      _ ≤ (2*∑ m ∈ Finset.range (l+1), a^m*v (prev^[m] j))/(1-(η:ℝ)^(l+1)) :=
        div_le_div_of_nonneg_right hNum ((sub_pos.mpr ha₁).le.trans hDen)
      _ ≤ (2*∑ m ∈ Finset.range (l+1), a^m*v (prev^[m] j))/(1-a) :=
        div_le_div_of_nonneg_left (by dsimp [v]; positivity) (sub_pos.mpr ha₁) hDen
      _ = _ := by unfold K; ring
  have hUsmall (j : Fin (l+1)) : ‖ξ j‖≤d := by
    have hGeom : (∑ m ∈ Finset.range (l+1), a^m)≤(1-a)⁻¹ := by
      rw [← tsum_geometric_of_lt_one ha₀ ha₁]
      exact (summable_geometric_of_lt_one ha₀ ha₁).sum_le_tsum _ (fun n _ ↦ pow_nonneg ha₀ n)
    calc
      _ ≤ K*∑ m ∈ Finset.range (l+1), a^m*v (prev^[m] j) := hU j
      _ ≤ K*((∑ m ∈ Finset.range (l+1), a^m)*s) := by
        rw [Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hζ _).2 (pow_nonneg ha₀ _)) hK.le
      _ ≤ K*((1-a)⁻¹*s) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGeom hs.le) hK.le
      _ = (K*s)/(1-a) := by rw [div_eq_mul_inv]; ring
      _ ≤ d := (div_le_iff₀ (sub_pos.mpr ha₁)).mpr (by
        rw [mul_comm K]
        exact (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _)))
  have hE (j : Fin (l+1)) : e j≤D*∑ m ∈ Finset.range (l+1), a^m*
      ((u (prev (prev^[m] j)))^2+(u (prev^[m] j))^2) := by
    have h := hErr l q hq ξ hUsmall j
    change ‖ξ j-Ψ (ginibreCyclicIncrementTransfer prev β₀ β₁ ξ) j‖ ≤ _ at h
    rw [hForward] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hD.le)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hρ₀ (le_max_right _ _) _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hBoth (j : Fin (l+1)) := ginibreAngularInverseMemory_le prev ha₀ hab hb₁ hK.le hD.le
    (l+1) u v e (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hU hE j
  exact ⟨ξ,hξ,hξH,hForward,hRec,hUnique,
    fun j ↦ (hBoth j).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (ginibreGeometricMemory_nonneg prev hb₀.le _ (fun _ ↦ norm_nonneg _) j)),
    fun j ↦ (hBoth j).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (ginibreGeometricMemory_nonneg prev hb₀.le _ (fun _ ↦ sq_nonneg _) j))⟩

end NHBandPoisson
