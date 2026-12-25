module

public import NHBandPoisson.GinibreAngularBCHTrace
public import NHBandPoisson.GinibreAngularFilterUniform

/-! The forward angular transfer and the deviation from its linear inverse. -/

@[expose] public noncomputable section

open Matrix Function Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem exists_norm_ginibreHermitianLogProduct_sub_add_le (hk : 0 < k) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ X Y : M, ∀ r : ℝ, ‖X‖≤r → ‖Y‖≤r → r≤δ →
      ‖ginibreHermitianLogProduct X Y-(X+Y)‖ ≤ C*r^2 := by
  obtain ⟨A,d,hA,hd,hBch⟩ := exists_norm_ginibreHermitianLogProduct_sub_BCH_le (k:=k) hk
  refine ⟨A+1,min 1 d,by positivity,lt_min zero_lt_one hd,fun X Y r hX hY hr ↦ ?_⟩
  have h := hBch X Y r hX hY (hr.trans (min_le_right _ _))
  rw [ginibreHermitianBCHQuadratic_eq] at h
  have hForm : ginibreHermitianLogProduct X Y-(X+Y) =
      (ginibreHermitianLogProduct X Y-(X+Y+ginibreAngularBCHCommutator X Y))+
      ginibreAngularBCHCommutator X Y := by abel
  rw [hForm]
  calc
    _ ≤ ‖_‖+‖ginibreAngularBCHCommutator X Y‖ := norm_add_le _ _
    _ ≤ A*r^3+r^2 := add_le_add h (norm_ginibreAngularBCHCommutator_le X Y hX hY)
    _ ≤ (A+1)*r^2 := by
      rw [pow_succ]
      nlinarith [mul_nonneg (mul_nonneg hA.le (sq_nonneg r))
        (sub_nonneg.mpr (hr.trans (min_le_left _ _)))]

theorem norm_sub_ginibreCyclicLinearFilterInverse_le {J E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (prev : J → J) (β₀ β₁ : ℝ) (N : ℕ) (hN : 0 < N) (hCycle : ∀ j, prev^[N] j=j)
    {ρ : ℝ} (hρ : ρ < 1) (hβ : 1/2 ≤ β₁) (hRatio : |(-β₀/β₁)|≤ρ)
    (ξ ζ : J → E) (j : J) :
    ‖ξ j-ginibreCyclicLinearFilterInverse prev β₀ β₁ N ζ j‖ ≤
      (2/(1-ρ))*∑ m ∈ Finset.range N, ρ^m *
        ‖ginibreCyclicLinearFilter prev β₀ β₁ ξ (prev^[m] j)-ζ (prev^[m] j)‖ := by
  let Φ := ginibreCyclicLinearFilter (E:=E) prev β₀ β₁
  let Ψ := ginibreCyclicLinearFilterInverse (E:=E) prev β₀ β₁ N
  obtain ⟨hLeft,hRight⟩ := ginibreCyclicLinearFilter_leftRightInverse (E:=E) prev β₀ β₁ N
    hN hCycle (by linarith) (hRatio.trans_lt hρ)
  have hSub : Φ (ξ-Ψ ζ)=Φ ξ-ζ := by
    funext i
    have h := congrFun (hRight ζ) i
    change Φ (Ψ ζ) i = ζ i at h
    change Φ (ξ-Ψ ζ) i = Φ ξ i-ζ i
    rw [← h]
    change β₀ • (ξ (prev i)-Ψ ζ (prev i))+β₁ • (ξ i-Ψ ζ i) =
      (β₀ • ξ (prev i)+β₁ • ξ i)-(β₀ • Ψ ζ (prev i)+β₁ • Ψ ζ i)
    simp only [smul_sub]
    abel
  have hInv : Ψ (Φ ξ-ζ)=ξ-Ψ ζ := by rw [← hSub]; exact hLeft _
  have hi := congrFun hInv j
  change ‖(ξ-Ψ ζ) j‖ ≤ _
  rw [← hi]
  exact norm_ginibreCyclicLinearFilterInverse_uniform_le prev β₀ β₁ N hN hρ hβ hRatio (Φ ξ-ζ) j

def ginibreCyclicIncrementTransfer {J : Type*} (prev : J → J) (β₀ β₁ : ℝ)
    (ξ : J → M) (j : J) : M :=
  ginibreHermitianLogProduct (β₀ • ξ (prev j)) (β₁ • ξ j)

theorem exists_ginibreAngularIncrementWeight_abs_bound {qMax : ℝ}
    (hqMax₀ : 0 ≤ qMax) (hqMax₁ : qMax < 1) :
    ∃ B ≥ 1, ∀ q ∈ Icc (0:ℝ) qMax,
      |ginibreAngularIncrementWeight q|≤B ∧ |1-ginibreAngularIncrementWeight q|≤B := by
  obtain ⟨ρ,⟨hρ₀,hρ₁⟩,hρ⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  let B := 1/(1-ρ)
  have hB : 0 < B := div_pos zero_lt_one (sub_pos.mpr hρ₁)
  refine ⟨B,(le_div_iff₀ (sub_pos.mpr hρ₁)).mpr (by linarith),fun q hq ↦ ?_⟩
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  have hβ₁ : 0 < β₁ := by
    have h := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1
    linarith only [h,show β₁=1-ginibreAngularIncrementWeight q from rfl]
  have hRatio : |-β₀/β₁|≤ρ := hρ q hq
  rw [abs_div,abs_neg,abs_of_pos hβ₁,div_le_iff₀ hβ₁] at hRatio
  have hβB : β₁≤B := by
    apply (le_div_iff₀ (sub_pos.mpr hρ₁)).mpr
    dsimp only [β₁] at *
    linarith only [hRatio,neg_le_abs β₀]
  exact ⟨(hRatio.trans (mul_le_mul_of_nonneg_left hβB hρ₀)).trans
      (mul_le_of_le_one_left hB.le hρ₁.le), (abs_of_pos hβ₁).le.trans hβB⟩

theorem exists_norm_ginibreCyclicIncrementTransfer_sub_linear_le (hk : 0 < k) {qMax : ℝ}
    (hqMax₀ : 0 ≤ qMax) (hqMax₁ : qMax < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ q ∈ Icc (0:ℝ) qMax,
      ∀ x y : M, ‖x‖≤δ → ‖y‖≤δ →
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ‖ginibreHermitianLogProduct (β₀ • x) (β₁ • y)-(β₀ • x+β₁ • y)‖ ≤
        C*(‖x‖^2+‖y‖^2) := by
  obtain ⟨K,d,hK,hd,hLocal⟩ := exists_norm_ginibreHermitianLogProduct_sub_add_le (k:=k) hk
  obtain ⟨B,hB,hBound⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  have hB₀ : 0 < B := by linarith
  refine ⟨K*B^2,d/B,by positivity,div_pos hd hB₀,fun q hq x y hx hy ↦ ?_⟩
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let r := max ‖x‖ ‖y‖
  have hδr : r≤d/B := max_le hx hy
  have hBr : B*r≤d := by
    rw [mul_comm]
    exact (le_div_iff₀ hB₀).mp hδr
  obtain ⟨hb,hc⟩ := hBound q hq
  have hX : ‖β₀ • x‖≤B*r := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hb (le_max_left _ _) (norm_nonneg _) hB₀.le
  have hY : ‖β₁ • y‖≤B*r := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hc (le_max_right _ _) (norm_nonneg _) hB₀.le
  have hR : r^2 ≤ ‖x‖^2+‖y‖^2 := by
    rcases le_total ‖x‖ ‖y‖ with h|h
    · unfold r; rw [max_eq_right h]; nlinarith [sq_nonneg ‖x‖]
    · unfold r; rw [max_eq_left h]; nlinarith [sq_nonneg ‖y‖]
  dsimp only
  calc
    _ ≤ K*(B*r)^2 := hLocal _ _ _ hX hY hBr
    _ = K*B^2*r^2 := by ring
    _ ≤ K*B^2*(‖x‖^2+‖y‖^2) := mul_le_mul_of_nonneg_left hR (by positivity)

end NHBandPoisson
