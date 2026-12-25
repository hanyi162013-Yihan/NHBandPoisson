module

public import NHBandPoisson.ConditionalLowerTailDeficitStability
public import NHBandPoisson.WeightedUniformErrorDiagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A single slow cutoff transfers conditional deficit probabilities
uniformly, with error smaller than the cutoff itself. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 4700000 in
theorem exists_diagonal_lowerTailDeficitLaw_all_scaled_approximations
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (hAtom : ∀ t : ℝ, (Q : Measure ℝ) {t} = 0)
    (hQPos : ∀ t > 0, 0 < (Q : Measure ℝ).real (Iic t)) {β C : ℝ} (hC : 0 < C)
    (hTail : Tendsto (fun t : ℝ ↦ Real.exp (β/t)*(Q : Measure ℝ).real (Iic t))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ t : ℝ,
      |(P n i : Measure ℝ).real (Iic t)-(Q : Measure ℝ).real (Iic t)| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ m k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let x := ((N n:ℝ)+1)⁻¹
        0 < (P n i : Measure ℝ).real (Iic x) ∧
          ∀ t : ℝ, |(lowerTailDeficitLaw (P n i) x : Measure ℝ).real (Ioi t)-
            (lowerTailDeficitLaw Q x : Measure ℝ).real (Ioi t)|/x^m < ε := by
  let T (j : ℕ) := ((j:ℝ)+1)⁻¹
  let W (j : ℕ) := Real.exp (β/(T j))
  obtain ⟨N,hMono,hN,hApp⟩ := exists_monotone_atTop_diagonal_all_weighted_uniform_errors hS
    (W:=W) (fun _ ↦ Real.exp_pos _) hModel
  let x (n : ℕ) := T (N n)
  have hX : Tendsto x atTop (𝓝[>] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  have hQ := (hTail.comp hX).eventually (Ioi_mem_nhds (show 3*C/4 < C by linarith))
  refine ⟨N,hMono,hN,?_⟩
  intro m k ε hε
  let δ := ε*C/8
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hApp 0 k (C/4) (by positivity), hApp m k δ hδ, hQ] with n h₀ h₁ hQn i hi
  let a := (N n:ℝ)+1
  let w := W (N n)
  let p := (P n i : Measure ℝ).real (Iic (x n))
  let q := (Q : Measure ℝ).real (Iic (x n))
  have ha : 0 < a := by unfold a; positivity
  have hw : 0 < w := Real.exp_pos _
  have hx : 0 < x n := inv_pos.mpr ha
  have hq : 0 < q := hQPos _ hx
  have hwq : 3*C/4 < w*q := hQn
  have he₀ := h₀ i hi (x n)
  change |(w*a^0)*(p-q)| < C/4 at he₀
  rw [pow_zero,mul_one] at he₀
  have hwp : C/2 < w*p := by
    have hL := (abs_lt.mp he₀).1
    nlinarith only [hL,hwq]
  have hp : 0 < p := pos_of_mul_pos_right ((half_pos hC).trans hwp) hw.le
  have hE (t : ℝ) : |(P n i : Measure ℝ).real (Iic t)-(Q : Measure ℝ).real (Iic t)| ≤ δ*(x n)^m/w := by
    have he := h₁ i hi t
    change |(w*a^m)*((P n i : Measure ℝ).real (Iic t)-(Q : Measure ℝ).real (Iic t))| < δ at he
    rw [abs_mul,abs_of_pos (mul_pos hw (pow_pos ha m)),mul_comm] at he
    have h := (lt_div_iff₀ (mul_pos hw (pow_pos ha m))).mpr he
    refine h.le.trans_eq ?_
    change δ/(w*a^m) = δ*(a⁻¹)^m/w
    rw [inv_pow]
    field_simp [hw.ne',ha.ne']
  refine ⟨hp,fun t ↦ ?_⟩
  have h := abs_lowerTailDeficitLaw_Ioi_sub_le_of_uniform_cdf hAtom
    (div_nonneg (mul_nonneg hδ.le (pow_nonneg hx.le m)) hw.le) hE hx hp hq t
  have hBound := div_le_div_of_nonneg_right h (pow_nonneg hx.le m)
  refine hBound.trans_lt ?_
  change (2*(δ*(x n)^m/w)/p)/(x n)^m < ε
  have he : (2*(δ*(x n)^m/w)/p)/(x n)^m = 2*δ/(w*p) := by field_simp [hw.ne',hp.ne',hx.ne']
  rw [he]
  apply (div_lt_iff₀ (mul_pos hw hp)).mpr
  have hSmall := mul_lt_mul_of_pos_left hwp hε
  unfold δ
  nlinarith only [hSmall,mul_pos hε hC]

theorem exists_diagonal_lowerTailDeficitLaw_approximation
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (hAtom : ∀ t : ℝ, (Q : Measure ℝ) {t} = 0)
    (hQPos : ∀ t > 0, 0 < (Q : Measure ℝ).real (Iic t)) {β C : ℝ} (hC : 0 < C)
    (hTail : Tendsto (fun t : ℝ ↦ Real.exp (β/t)*(Q : Measure ℝ).real (Iic t))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ t : ℝ,
      |(P n i : Measure ℝ).real (Iic t)-(Q : Measure ℝ).real (Iic t)| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let x := ((N n:ℝ)+1)⁻¹
        0 < (P n i : Measure ℝ).real (Iic x) ∧
          ∀ t : ℝ, |(lowerTailDeficitLaw (P n i) x : Measure ℝ).real (Ioi t)-
            (lowerTailDeficitLaw Q x : Measure ℝ).real (Ioi t)|/x < ε := by
  obtain ⟨N,hMono,hN,hA⟩ := exists_diagonal_lowerTailDeficitLaw_all_scaled_approximations
    hS hAtom hQPos hC hTail hModel
  refine ⟨N,hMono,hN,?_⟩
  intro k ε hε
  filter_upwards [hA 1 k ε hε] with n hn i hi
  simpa only [pow_one] using hn i hi

end NHBandPoisson
