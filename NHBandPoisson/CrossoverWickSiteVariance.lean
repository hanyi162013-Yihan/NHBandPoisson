module

public import NHBandPoisson.CrossoverGaussianWickTriples

/-! Wick covariance bounds need only injectivity of the three site
readouts. In particular, different innovation labels are permitted. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {J I : Type*} [Fintype I] [DecidableEq I]
local notation "μ" => Measure.pi (fun _ : I ↦ gaussianReal 0 1)

theorem sum_crossoverWickTriple_covariance_le_of_injective
    (u : Fin 3 → I) (v : Fin 3 → J ↪ I) (S : Finset J) :
    (∑ j ∈ S, ∫ x : I → ℝ, crossoverWickTriple u x * crossoverWickTriple (fun r ↦ v r j) x ∂μ) ≤ 18 := by
  classical
  let M (j : J) := ∫ x : I → ℝ, crossoverWickTriple u x * crossoverWickTriple (fun r ↦ v r j) x ∂μ
  let A : Finset J := S.filter fun j ↦ ∃ r, v r j = u 0
  have hOut (j : J) (hj : j ∈ S) (h : j ∉ A) : M j = 0 := by
    apply integral_crossoverWickTriple_mul_eq_zero_of_missing u _ 0
    intro r hr
    exact h (Finset.mem_filter.mpr ⟨hj, r, hr⟩)
  have hCard : A.card ≤ 3 := by
    have hNE (j : A) : ∃ r, v r j = u 0 := (Finset.mem_filter.mp j.property).2
    let f (j : A) : Fin 3 := (hNE j).choose
    have hf : Function.Injective f := by
      intro j k h
      apply Subtype.ext
      apply (v (f j)).injective
      have hj : v (f j) j = u 0 := (hNE j).choose_spec
      have hk : v (f k) k = u 0 := (hNE k).choose_spec
      exact hj.trans (h ▸ hk).symm
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  change (∑ j ∈ S, M j) ≤ 18
  rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun j hj h ↦ hOut j hj h)]
  calc
    _ ≤ ∑ _ ∈ A, (6 : ℝ) := Finset.sum_le_sum fun j _ ↦ (integral_crossoverWickTriple_mul_nonneg_le u _).2
    _ = (A.card : ℝ) * 6 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 18 := by
      have h : (A.card : ℝ) ≤ 3 := by exact_mod_cast hCard
      linarith only [h]

theorem integral_crossoverWickSiteSums_mul_nonneg_le (u v : Fin 3 → J ↪ I) (S T : Finset J) :
    let A (x : I → ℝ) := ∑ i ∈ S, crossoverWickTriple (fun r ↦ u r i) x
    let B (x : I → ℝ) := ∑ j ∈ T, crossoverWickTriple (fun r ↦ v r j) x
    let p := ∫ x, A x * B x ∂μ
    0 ≤ p ∧ p ≤ (S.card : ℝ) * 18 := by
  intro A B p
  have hI (i j : J) : Integrable (fun x : I → ℝ ↦
      crossoverWickTriple (fun r ↦ u r i) x * crossoverWickTriple (fun r ↦ v r j) x) μ :=
    integrable_crossoverWickTriple_mul _ _
  have hE (x : I → ℝ) : A x * B x = ∑ i ∈ S, ∑ j ∈ T,
      crossoverWickTriple (fun r ↦ u r i) x * crossoverWickTriple (fun r ↦ v r j) x := by
    unfold A B
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  unfold p
  simp_rw [hE]
  rw [integral_finsetSum S (fun i _ ↦ integrable_finsetSum T (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum T (fun j _ ↦ hI _ j)]
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (integral_crossoverWickTriple_mul_nonneg_le _ _).1
  · calc
      _ ≤ ∑ _ ∈ S, (18 : ℝ) := Finset.sum_le_sum fun i _ ↦
        sum_crossoverWickTriple_covariance_le_of_injective (fun r ↦ u r i) v T
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem integral_sq_crossoverWeightedWickSiteSum_le {K : Type*}
    (B : Finset K) (u : K → Fin 3 → J ↪ I) (c : K → ℝ) (S : Finset J) :
    (∫ x : I → ℝ, (∑ b ∈ B, c b * ∑ i ∈ S, crossoverWickTriple (fun r ↦ u b r i) x)^2 ∂μ) ≤
      (S.card : ℝ) * 18 * (∑ b ∈ B, |c b|)^2 := by
  let f (b : K) (x : I → ℝ) := ∑ i ∈ S, crossoverWickTriple (fun r ↦ u b r i) x
  have hI (a b : K) : Integrable (fun x ↦ (c a * f a x) * (c b * f b x)) μ := by
    simp only [mul_mul_mul_comm (c a) _ (c b) _, f]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact integrable_finsetSum S fun i _ ↦ integrable_finsetSum S fun j _ ↦
      (integrable_crossoverWickTriple_mul (fun r ↦ u a r i) (fun r ↦ u b r j)).const_mul _
  let C := (S.card : ℝ) * 18
  have hM (a b : K) : c a * c b * (∫ x, f a x * f b x ∂μ) ≤ C * (|c a| * |c b|) := by
    obtain ⟨h₀, h⟩ := integral_crossoverWickSiteSums_mul_nonneg_le (u a) (u b) S S
    change 0 ≤ (∫ x, f a x * f b x ∂μ) at h₀
    change (∫ x, f a x * f b x ∂μ) ≤ C at h
    calc
      _ ≤ |c a * c b * (∫ x, f a x * f b x ∂μ)| := le_abs_self _
      _ = (|c a| * |c b|) * (∫ x, f a x * f b x ∂μ) := by rw [abs_mul, abs_mul, abs_of_nonneg h₀]
      _ ≤ C * (|c a| * |c b|) := by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  change (∫ x, (∑ b ∈ B, c b * f b x)^2 ∂μ) ≤ C * (∑ b ∈ B, |c b|)^2
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hI a b))]
  simp_rw [integral_finsetSum _ (fun b _ ↦ hI _ b), mul_mul_mul_comm (c _) _ (c _) _, integral_const_mul]
  exact Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun b _ ↦ hM a b))

end NHBandPoisson
