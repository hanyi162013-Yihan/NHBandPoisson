module

public import NHBandPoisson.CrossoverCyclicLagTannery
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Uniform first moments and convergence of each fixed integer-lag
score give convergence in mean of the full summable lag contraction. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

set_option maxHeartbeats 4900000 in
theorem tendsto_integral_norm_crossoverCyclicLagSum_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (c : ∀ n, Fin (l n+1) → ℂ) (c₀ : ℤ → ℂ)
    (X : ∀ n, Fin (l n+1) → Ω n → ℂ) (x₀ : ℤ → ℂ)
    (hI : ∀ᶠ n in atTop, ∀ i, Integrable (X n i) (μ n))
    {C r B : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hB : 0 ≤ B)
    (hBound : ∀ᶠ n in atTop, ∀ i, ‖c n i‖≤C*r^(cyclicBlockDistance i 0))
    (hMean : ∀ᶠ n in atTop, ∀ i, (∫ x, ‖X n i x‖ ∂μ n)≤B)
    (hMean₀ : ∀ h, ‖x₀ h‖≤B)
    (hc : ∀ h : ℤ, Tendsto (fun n ↦ c n (Int.cast h)) atTop (𝓝 (c₀ h)))
    (hX : ∀ h : ℤ, Tendsto (fun n ↦ ∫ x, ‖X n (Int.cast h) x-x₀ h‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖(∑ i, c n i*X n i x)-(∑' h : ℤ, c₀ h*x₀ h)‖ ∂μ n)
      atTop (𝓝 0) := by
  let A (n : ℕ) (i : Fin (l n+1)) := x₀ (crossoverCyclicLagRepresentative i)
  let R (n : ℕ) (i : Fin (l n+1)) : ℝ := ‖c n i‖*(∫ x, ‖X n i x-A n i‖ ∂μ n)
  let S n := ∑ i, c n i*A n i
  let a := ∑' h : ℤ, c₀ h*x₀ h
  have hRep (h : ℤ) : ∀ᶠ n in atTop, A n (Int.cast h)=x₀ h := by
    filter_upwards [hl.eventually_ge_atTop (2*h.natAbs)] with n hn
    have hSmall : 2*h.natAbs<l n+1 := by omega
    simp only [A,crossoverCyclicLagRepresentative_cast_eq_of_small h hSmall]
  have hS : Tendsto S atTop (𝓝 a) := by
    apply tendsto_crossoverCyclicLagSum l hl _ _ (C:=C*B) (mul_nonneg hC hB) hr₀ hr₁
    · filter_upwards [hBound] with n hn i
      rw [norm_mul]
      exact (mul_le_mul (hn i) (hMean₀ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · intro h
      refine ((hc h).mul tendsto_const_nhds).congr' ?_
      filter_upwards [hRep h] with n hn
      rw [hn]
  have hR : Tendsto (fun n ↦ ∑ i, R n i) atTop (𝓝 0) := by
    have h := tendsto_crossoverCyclicLagSum l hl R (fun _ ↦ (0:ℝ))
      (C:=C*(2*B)) (by positivity) hr₀ hr₁
    simp only [tsum_zero] at h
    refine h ?_ ?_
    · filter_upwards [hBound,hMean,hI] with n hn hb hi i
      have hNon : 0 ≤ ∫ x, ‖X n i x-A n i‖ ∂μ n := integral_nonneg (fun _ ↦ norm_nonneg _)
      have hInt : Integrable (fun x ↦ ‖X n i x‖+‖A n i‖) (μ n) :=
        (hi i).norm.add (integrable_const _)
      have hD : (∫ x, ‖X n i x-A n i‖ ∂μ n) ≤ 2*B := by
        refine (integral_mono ((hi i).sub (integrable_const _)).norm hInt
          (fun x ↦ norm_sub_le _ _)).trans ?_
        rw [integral_add (hi i).norm (integrable_const _)]
        simp only [integral_const, probReal_univ, one_smul]
        exact (add_le_add (hb i) (hMean₀ _)).trans_eq (by ring)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hNon)]
      exact (mul_le_mul (hn i) hD hNon (by positivity)).trans_eq (by ring)
    · intro j
      have h := ((hc j).norm.mul (hX j))
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hRep j] with n hn
      simp only [R, hn]
  have hUpper := hR.add ((hS.sub_const a).norm)
  simp only [sub_self,norm_zero,add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)
  · filter_upwards [hI] with n hi
    let Q (x : Ω n) := ∑ i, c n i*X n i x
    have hQI : Integrable Q (μ n) := integrable_finsetSum _ fun i _ ↦ (hi i).const_mul _
    have hJ (i : Fin (l n+1)) : Integrable (fun x ↦ ‖c n i‖*‖X n i x-A n i‖) (μ n) :=
      ((hi i).sub (integrable_const _)).norm.const_mul _
    have hSum : Integrable (fun x ↦ (∑ i, ‖c n i‖*‖X n i x-A n i‖)+‖S n-a‖) (μ n) :=
      (integrable_finsetSum _ fun i _ ↦ hJ i).add (integrable_const _)
    have hPt (x : Ω n) : ‖Q x-a‖ ≤ (∑ i, ‖c n i‖*‖X n i x-A n i‖)+‖S n-a‖ := by
      rw [show Q x-a=(Q x-S n)+(S n-a) by abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      unfold Q S
      simp only [← Finset.sum_sub_distrib, ← mul_sub, ← norm_mul]
      exact norm_sum_le _ _
    refine (integral_mono (hQI.sub (integrable_const a)).norm hSum hPt).trans_eq ?_
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ hJ i) (integrable_const _),
      integral_finsetSum _ (fun i _ ↦ hJ i)]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul, R]

end NHBandPoisson
