module

public import NHBandPoisson.SchurFlagUnfoldedDensity
public import NHBandPoisson.GinibreReferenceLaw

/-! The final process-convergence step takes the asymptotic estimate directly on the Schur integral. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem ringGinibreSchurSizeEq {W L : ℕ} (hW : 0 < W) (hL : 0 < L) :
    L*W = L*W-1+1 := by
  have : 0 < L*W := Nat.mul_pos hL hW
  omega

theorem ringGinibreSchurComplementSizeEq {W L k : ℕ} (hW : 0 < W) (hL : 0 < L)
    (hk : k ≤ W) : k+(L*W-k) = L*W-1+1 := by
  have h : k ≤ L*W := hk.trans (Nat.le_mul_of_pos_left W hL)
  rw [Nat.add_sub_of_le h,← ringGinibreSchurSizeEq hW hL]

private theorem ginibreUnfoldingScale_pos {W L : ℕ} (hW : 0 < W) (hL : 0 < L) :
    0 < ginibreUnfoldingScale W L := by
  unfold ginibreUnfoldingScale
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hW hL))

/-- The divided microscopic band density from Proposition 10.2 with the unfolding
normalization used in Section 12. -/
def ringGinibreSchurDividedDensity (W L k : ℕ) (a : ℂ) (x : Fin k → ℂ) : ℝ := by
  classical
  exact if h : 0 < W ∧ 0 < L ∧ k ≤ W then
    let d := schurFlagRingLayout (ringGinibreSchurSizeEq h.1 h.2.1)
      (ringGinibreSchurComplementSizeEq h.1 h.2.1 h.2.2)
    let q := schurFlagRingPivots d h.2.2
    let s := ginibreUnfoldingScale W L
    s⁻¹^(k*(k+1)) * (schurFlagFiniteDividedDensity d q (fun i ↦ a + s⁻¹ • x i)).toReal
  else 0

def ringGinibreSchurDensity (W L k : ℕ) (a : ℂ) (x : Fin k → ℂ) : ℝ :=
  squaredVandermonde x * ringGinibreSchurDividedDensity W L k a x

private theorem ringGinibreSchurDensity_eq_unfolded {W L k : ℕ}
    (hW : 0 < W) (hL : 0 < L) (hk : k ≤ W) (a : ℂ) :
    let d := schurFlagRingLayout (ringGinibreSchurSizeEq hW hL)
      (ringGinibreSchurComplementSizeEq hW hL hk)
    let q := schurFlagRingPivots d hk
    ringGinibreSchurDensity W L k a =
      fun x ↦ (schurFlagUnfoldedFlagDensity d q (ginibreUnfoldingScale W L) a x).toReal := by
  intro d q
  let s := ginibreUnfoldingScale W L
  have hs : 0 < s := ginibreUnfoldingScale_pos hW hL
  funext x
  unfold ringGinibreSchurDensity ringGinibreSchurDividedDensity
  rw [dite_eq_left ⟨hW,hL,hk⟩]
  change squaredVandermonde x * (s⁻¹^(k*(k+1)) *
    (schurFlagFiniteDividedDensity d q (fun i ↦ a + s⁻¹ • x i)).toReal) = _
  unfold schurFlagUnfoldedFlagDensity
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ squaredVandermonde x from sq_nonneg _),mul_left_comm]

theorem ringGinibreSchurDensity_is_factorialDensity {W L k : ℕ}
    (hW : 0 < W) (hL : 0 < L) (hk : k ≤ W) (a : ℂ) :
    Measurable (ringGinibreSchurDensity W L k a) ∧ (∀ x, 0 ≤ ringGinibreSchurDensity W L k a x) ∧
      bandSpectralFactorialIntensity (matrixLaw W L) k (ginibreUnfoldingScale W L) a =
        (windowTupleMeasure volume k).withDensity (fun x ↦ ENNReal.ofReal (ringGinibreSchurDensity W L k a x)) := by
  let h := ringGinibreSchurSizeEq hW hL
  let hkm := ringGinibreSchurComplementSizeEq hW hL hk
  let d := schurFlagRingLayout h hkm
  let q := schurFlagRingPivots d hk
  let s := ginibreUnfoldingScale W L
  have hs : 0 < s := ginibreUnfoldingScale_pos hW hL
  let f := schurFlagUnfoldedFlagDensity d q s a
  have hf : Measurable f := measurable_schurFlagUnfoldedFlagDensity d q hW (hkm.trans h.symm) hs a
  rw [ringGinibreSchurDensity_eq_unfolded hW hL hk a]
  refine ⟨hf.ennreal_toReal,fun x ↦ ENNReal.toReal_nonneg,?_⟩
  exact bandSpectralFactorialIntensity_eq_withDensity_ofReal_unfoldedFlagFormula h hkm hW hk hs a

theorem ginibreFactorialDensity_eq_zero_of_not_injective {k : ℕ} {x : Fin k → ℂ}
    (hx : ¬ Function.Injective x) : ginibreFactorialDensity x = 0 := by
  have hd : (Matrix.vandermonde x).det = 0 := by
    by_contra h
    exact hx (Matrix.det_vandermonde_ne_zero_iff.mp h)
  obtain ⟨i,j,hij,hne⟩ := Matrix.det_vandermonde_eq_zero_iff.mp hd
  have hDet : (ginibreKernelMatrix x).det = 0 :=
    Matrix.det_zero_of_row_eq hne (funext fun h ↦ by unfold ginibreKernelMatrix; simp [hij])
  rw [ginibreFactorialDensity,hDet,Complex.zero_re]

theorem eventually_large_ringGinibreWidth {W L : ℕ → ℕ}
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 0 < L n) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, 0 < W n ∧ 0 < L n ∧ k ≤ W n := by
  filter_upwards [(tendsto_atTop.1 hWide) (k:ℝ),hL] with n hn hnL
  by_cases hW : 0 < W n
  · refine ⟨hW,hnL,?_⟩
    have hS : 0 < ginibreUnfoldingScale (W n) (L n) := ginibreUnfoldingScale_pos hW hnL
    have hS1 : 1 ≤ ginibreUnfoldingScale (W n) (L n) := by
      unfold ginibreUnfoldingScale
      calc
        (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((W n*L n:ℕ):ℝ) := Real.sqrt_le_sqrt (by
          exact_mod_cast Nat.mul_pos hW hnL)
    have hh := (le_div_iff₀ hS).mp hn
    exact_mod_cast (le_mul_of_one_le_right (by positivity : 0 ≤ (k:ℝ)) hS1).trans hh
  · have hw0 : W n = 0 := Nat.eq_zero_of_not_pos hW
    have hh : (k:ℝ) ≤ 0 := by simpa [hw0] using hn
    exact ((Nat.cast_pos.mpr hk : (0:ℝ) < (k:ℝ)).not_ge hh).elim

/-- The uniform estimate remaining in the matrix calculation in Theorem 1.5.
Only distinct arguments are needed for convergence of configurations. -/
def HasRingGinibreDividedSchurEstimate (W L : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ, ∀ x : Fin k → ℂ, (∀ i, ‖x i‖ ≤ R) →
      Function.Injective x →
        |ringGinibreSchurDividedDensity (W n) (L n) k a x -
            ginibreFactorialDensity x / squaredVandermonde x| ≤
          C * ginibreCorrelationErrorScale (W n) (L n)

def ringGinibreCorrelationDataOfDividedSchurEstimate {W L : ℕ → ℕ} {δ : ℝ}
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 0 < L n) (h : HasRingGinibreDividedSchurEstimate W L δ) :
    RingGinibreCorrelationData W L δ where
  density n a k := ringGinibreSchurDensity (W n) (L n) k a
  factorial_density k hk := by
    filter_upwards [eventually_large_ringGinibreWidth hWide hL hk] with n hn a ha
    exact ringGinibreSchurDensity_is_factorialDensity hn.1 hn.2.1 hn.2.2 a
  estimate k hk R hR := by
    obtain ⟨C,hC,hE⟩ := h k hk R hR
    refine ⟨C,hC,?_⟩
    filter_upwards [hE] with n hn a ha x hx
    let V := squaredVandermonde x
    let D := ringGinibreSchurDividedDensity (W n) (L n) k a x
    let g := ginibreFactorialDensity x
    have hV : 0 ≤ V := sq_nonneg _
    change |V*D - g| ≤ C * ginibreCorrelationErrorScale (W n) (L n) * V
    by_cases hi : Function.Injective x
    · have hV₀ : V ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi))
      have hg : g = V * (g/V) := by rw [mul_comm,div_mul_cancel₀ _ hV₀]
      conv_lhs => rw [hg,← mul_sub,abs_mul,abs_of_nonneg hV]
      rw [mul_comm V]
      exact mul_le_mul_of_nonneg_right (hn a ha x hx hi) hV
    · have hg : g = 0 := ginibreFactorialDensity_eq_zero_of_not_injective hi
      have hV₀ : V = 0 := by
        have hd : (Matrix.vandermonde x).det = 0 := by
          by_contra hh
          exact hi (Matrix.det_vandermonde_ne_zero_iff.mp hh)
        simp [V,squaredVandermonde,hd]
      simp [hV₀,hg]

theorem tendsto_ringGinibreReferenceLaw_of_dividedSchurEstimate
    {W L : ℕ → ℕ} {δ : ℝ} (h : HasRingGinibreDividedSchurEstimate W L δ)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 0 < L n) (a : ℕ → ℂ) (ha : ∀ n, a n ∈ bulk δ) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (ginibreUnfoldingScale (W n) (L n)) (a n)) atTop (𝓝 ginibreReferenceLaw) :=
  tendsto_ringGinibreReferenceLaw_of_correlationData
    (ringGinibreCorrelationDataOfDividedSchurEstimate hWide hL h) hWide a ha

theorem eventually_uniform_ringGinibreReferenceVariation_of_dividedSchurEstimate
    {W L : ℕ → ℕ} {δ : ℝ} (h : HasRingGinibreDividedSchurEstimate W L δ)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 0 < L n) {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ, ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
      |((scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
        (ginibreUnfoldingScale (W n) (L n)) a : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real E -
        ((ginibreReferenceLaw : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real E| < ε :=
  eventually_uniform_ringGinibreReferenceVariation_of_correlationData
    (ringGinibreCorrelationDataOfDividedSchurEstimate hWide hL h) hWide hB hBound hε

end NHBandPoisson
