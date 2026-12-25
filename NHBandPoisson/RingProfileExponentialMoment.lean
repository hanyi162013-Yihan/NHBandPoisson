module

public import NHBandPoisson.GibbsTiltedIncrementBound
public import NHBandPoisson.GibbsWidthLimits
public import NHBandPoisson.TheoremOneOne

/-! Uniform exponential moments of the largest log-mass increment
for the Gaussian ring, at every polynomially bounded length. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

private theorem log_matrixSize_le_of_length_le_pow {W ℓ p : ℕ}
    (hW : 0<W) (hℓ : 0<ℓ) (h : ℓ≤W^p) :
    Real.log ((W*ℓ:ℕ):ℝ)≤(p+1:ℝ)*Real.log (W:ℝ) := by
  have hm : 0<((W*ℓ:ℕ):ℝ) := by positivity
  have he : Real.log ((W^(p+1):ℕ):ℝ)=(p+1:ℝ)*Real.log (W:ℝ) := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  rw [← he]
  apply Real.log_le_log hm
  exact_mod_cast (show W*ℓ≤W^(p+1) by rw [pow_succ']; exact Nat.mul_le_mul_left W h)

theorem eventually_gibbsIncrementRadius_small_of_length_le_pow (p : ℕ) {δ L D η : ℝ}
    (hδ : 0<δ) (hL : 0≤L) (hD : 0≤D) (hη : 0<η) :
    ∃ W₀ : ℕ, 4≤W₀ ∧ L<(W₀:ℝ)/2 ∧
      ∀ W ℓ : ℕ, W₀≤W → 0<ℓ → ℓ≤W^p →
        gibbsIncrementRadius δ W L (D*Real.log ((W*ℓ:ℕ):ℝ))≤η := by
  let D' := D*(p+1:ℝ)
  obtain ⟨W₀,hW₀,hGap,hAt⟩ := eventually_gibbsIncrementRadius_small hδ hL
    (show 0≤D' by unfold D'; positivity) hη
  refine ⟨W₀,hW₀,hGap,?_⟩
  intro W ℓ hW hℓ hLen
  have hWpos : 0<W := by omega
  have hLog := log_matrixSize_le_of_length_le_pow hWpos hℓ hLen
  have he : D*Real.log ((W*ℓ:ℕ):ℝ)≤D'*Real.log ((W*1:ℕ):ℝ) := by
    rw [Nat.mul_one]
    unfold D'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hLog hD
  refine le_trans ?_ (hAt W 1 hW (by decide) (by omega))
  unfold gibbsIncrementRadius
  gcongr

set_option maxHeartbeats 1100000 in
theorem exists_lintegral_expNorm_ringProfileWeight_le (p : ℕ) (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1) :
    ∃ (C : ℝ) (W₀ : ℕ), 0<C ∧ 4≤W₀ ∧
      ∀ n k : ℕ, W₀≤n+2 → 4≤k+1 → k+1≤(n+2)^p →
        ∀ z∈bulk δ,
        (∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight n k z y ∂pinnedIncrementMeasure k)≤
          ENNReal.ofReal C*∫⁻ y, ringProfileWeight n k z y ∂pinnedIncrementMeasure k := by
  obtain ⟨η,L,P,W₁,hη,hL,hP,hPref⟩ := polynomialRingPrefactorComparison_allLengths δ hδ hδ'
  obtain ⟨W₂,hW₂,hGap,hRad⟩ := eventually_gibbsIncrementRadius_small_of_length_le_pow p hδ
    (show 0≤L+1 by positivity) (show 0≤2*P+4 by positivity)
    (lt_min hη (by norm_num : (0:ℝ)<1))
  refine ⟨2*Real.exp η,max W₁ W₂,by positivity,hW₂.trans (le_max_right _ _),?_⟩
  intro n k hW hLen hPoly z hz
  have h₁ : W₁≤n+2 := (le_max_left _ _).trans hW
  have h₂ : W₂≤n+2 := (le_max_right _ _).trans hW
  obtain ⟨H,hH,hLip,hFG,hGF⟩ := hPref n k h₁ hLen z hz
  have hw : (W₂:ℝ)≤((n+2:ℕ):ℝ) := by exact_mod_cast h₂
  have hGap' : L+1<((n+2:ℕ):ℝ)/2 := lt_of_lt_of_le hGap (by linarith)
  have hz' : ‖z‖^2≤1-δ := hz
  apply lintegral_expNorm_le_of_gibbsComparison (hW₂.trans h₂) hLen hδ hδ'.le (sq_nonneg _) hz'
    hη.le hL hP hGap' (hRad (n+2) (k+1) h₂ (by omega) hPoly) hH
    (measurable_ringProfileWeight n k z) hLip
  · intro y
    unfold ringProfileWeight gibbsWeight
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (mul_le_mul' le_rfl (hFG y)).trans_eq ?_
    ac_rfl
  · intro y hy
    unfold ringProfileWeight gibbsWeight
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (mul_le_mul' le_rfl (hGF y hy)).trans_eq ?_
    ac_rfl

end NHBandPoisson
