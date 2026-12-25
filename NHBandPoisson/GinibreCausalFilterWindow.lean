module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A causal window restricts the geometric filter to the inputs
available in a cut interval. Starting at lag K costs a factor r^K. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ}

def ginibreCausalLag (z : Fin m → E) (i : Fin m) (d : ℕ) : E :=
  if d ≤ i.val then z ⟨i.val-d,(Nat.sub_le _ _).trans_lt i.isLt⟩ else 0

def ginibreCausalFilterWindow (a : ℝ) (K N : ℕ) (z : Fin m → E) (i : Fin m) : E :=
  ∑ d ∈ Finset.Ico K N, a^d • ginibreCausalLag z i d

theorem ginibreCausalFilterWindow_split (a : ℝ) {K P N : ℕ} (hK : K≤P) (hN : P≤N)
    (z : Fin m → E) (i : Fin m) :
    ginibreCausalFilterWindow a K N z i=
      ginibreCausalFilterWindow a K P z i+ginibreCausalFilterWindow a P N z i := by
  unfold ginibreCausalFilterWindow
  exact (Finset.sum_Ico_consecutive _ hK hN).symm

theorem ginibreCausalFilterWindow_neg (a : ℝ) (K N : ℕ) (z : Fin m → E) (i : Fin m) :
    ginibreCausalFilterWindow a K N (fun j ↦ -z j) i =
      -ginibreCausalFilterWindow a K N z i := by
  unfold ginibreCausalFilterWindow
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold ginibreCausalLag
  split <;> simp [smul_neg]

theorem sum_pow_ginibreCausalTail_le {r : ℝ} (hr₀ : 0≤r) (hr : r<1) (K N : ℕ) :
    (∑ d ∈ Finset.Ico K N, r^d)≤r^K*(1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr₀ hr,← tsum_mul_left]
  have hEq : (∑ d ∈ Finset.Ico K N, r^d)=
      ∑ d ∈ Finset.range (N-K), r^K*r^d := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro d _
    rw [pow_add]
  rw [hEq]
  exact ((summable_geometric_of_lt_one hr₀ hr).mul_left _).sum_le_tsum _
    (fun _ _ ↦ mul_nonneg (pow_nonneg hr₀ _) (pow_nonneg hr₀ _))

theorem memLp_ginibreCausalFilterWindow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (z : Fin m → Ω → E) (hz : ∀ j, MemLp (z j) p μ)
    (a : ℝ) (K N : ℕ) (i : Fin m) :
    MemLp (fun x ↦ ginibreCausalFilterWindow a K N (fun j ↦ z j x) i) p μ := by
  unfold ginibreCausalFilterWindow
  apply memLp_finsetSum
  intro d _
  unfold ginibreCausalLag
  by_cases h : d ≤ i.val
  · simp only [ite_eq_left h]
    exact (hz _).const_smul _
  · simp only [ite_eq_right h,smul_zero]
    exact MemLp.zero

theorem eLpNorm_ginibreCausalFilterWindow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p B : ℝ≥0∞} (hp : 1≤p) (z : Fin m → Ω → E) (hz : ∀ j, eLpNorm (z j) p μ≤B)
    {a r : ℝ} (ha : |a|≤r) (hr : r<1) (K N : ℕ) (i : Fin m) :
    eLpNorm (fun x ↦ ginibreCausalFilterWindow a K N (fun j ↦ z j x) i) p μ≤
      ENNReal.ofReal (r^K*(1-r)⁻¹)*B := by
  let f (d : ℕ) (x : Ω) := a^d • ginibreCausalLag (fun j ↦ z j x) i d
  have hr₀ : 0≤r := (abs_nonneg _).trans ha
  have heq : (fun x ↦ ginibreCausalFilterWindow a K N (fun j ↦ z j x) i) =
      ∑ d ∈ Finset.Ico K N, f d := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [heq]
  refine (eLpNorm_sum_le hp).trans ?_
  calc
    _ ≤ ∑ d∈Finset.Ico K N, ENNReal.ofReal (r^d)*B := by
      apply Finset.sum_le_sum
      intro d _
      unfold f ginibreCausalLag
      by_cases h : d ≤ i.val
      · simp only [ite_eq_left h]
        rw [show (fun x ↦ a^d • z _ x) = a^d • z _ by rfl,eLpNorm_const_smul]
        apply mul_le_mul' _ (hz _)
        rw [← ofReal_norm,Real.norm_eq_abs,abs_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ha _)
      · simp [ite_eq_right h]
    _ = ENNReal.ofReal (∑ d∈Finset.Ico K N, r^d)*B := by
      rw [← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
      exact fun _ _ ↦ pow_nonneg hr₀ _
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (sum_pow_ginibreCausalTail_le hr₀ hr K N)) le_rfl

theorem eLpNorm_ginibreCausalFilterWindow_sub_take_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p B : ℝ≥0∞} (hp : 1≤p) (z : Fin m → Ω → E) (hz : ∀ j, eLpNorm (z j) p μ≤B)
    {a r : ℝ} (ha : |a|≤r) (hr : r<1) (K N : ℕ) (i : Fin m) :
    eLpNorm (fun x ↦ ginibreCausalFilterWindow a 0 N (fun j ↦ z j x) i -
      ginibreCausalFilterWindow a 0 (min K N) (fun j ↦ z j x) i) p μ≤
        ENNReal.ofReal (r^K*(1-r)⁻¹)*B := by
  by_cases h : K≤N
  · simp only [min_eq_left h]
    have he (x : Ω) : ginibreCausalFilterWindow a 0 N (fun j ↦ z j x) i -
        ginibreCausalFilterWindow a 0 K (fun j ↦ z j x) i=
          ginibreCausalFilterWindow a K N (fun j ↦ z j x) i := by
      rw [ginibreCausalFilterWindow_split a (Nat.zero_le K) h,add_sub_cancel_left]
    simp only [he]
    exact eLpNorm_ginibreCausalFilterWindow_le hp z hz ha hr K N i
  · simp [min_eq_right (le_of_not_ge h),sub_self]

theorem ginibreCausalFilterWindow_eq_of_agree (a : ℝ) (K N : ℕ) {z w : Fin m → E} (i : Fin m)
    (h : ∀ j : Fin m, j ≤ i → i.val+1-N ≤ j.val → z j=w j) :
    ginibreCausalFilterWindow a K N z i=ginibreCausalFilterWindow a K N w i := by
  unfold ginibreCausalFilterWindow
  apply Finset.sum_congr rfl
  intro d hd
  unfold ginibreCausalLag
  by_cases hD : d ≤ i.val
  · simp only [ite_eq_left hD]
    congr 1
    have hN := (Finset.mem_Ico.mp hd).2
    apply h
    · exact Nat.sub_le _ _
    · change i.val+1-N ≤ i.val-d
      omega
  · simp only [ite_eq_right hD]

theorem measurable_ginibreCausalFilterWindow {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]
    (z : Fin m → Ω → E) (hz : ∀ j, Measurable (z j)) (a : ℝ) (K N : ℕ) (i : Fin m) :
    Measurable (fun x ↦ ginibreCausalFilterWindow a K N (fun j ↦ z j x) i) := by
  unfold ginibreCausalFilterWindow
  apply Finset.measurable_fun_sum
  intro d _
  unfold ginibreCausalLag
  by_cases h : d ≤ i.val
  · simp only [ite_eq_left h]
    exact (hz _).const_smul _
  · simp only [ite_eq_right h,smul_zero]
    exact measurable_const

end NHBandPoisson
