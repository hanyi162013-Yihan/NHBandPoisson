module

public import NHBandPoisson.FiniteAverageSecondMoment
public import NHBandPoisson.CyclicAverageSecondMoment
public import NHBandPoisson.BoundedJointResampling

/-! A cyclic average has vanishing second moment when the region of
nearby starting sites is a vanishing fraction of the ring and the
remaining pair expectations vanish uniformly. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem tendsto_integral_sq_cyclicAverage_of_sparse_near_pair_integrals
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (L R : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (hFrac : Tendsto (fun n ↦ (R n:ℝ)/(L n:ℝ)) atTop (𝓝 0))
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F : ∀ n, Fin (L n) → Ω n → ℝ) (hF : ∀ n i, Measurable (F n i))
    {B : ℝ} (hB : 0 ≤ B) (hFB : ∀ n i x, |F n i x| ≤ B)
    (hSeq : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop →
      ∀ (i j : ∀ n, Fin (L (ψ n))),
        (∀ᶠ n in atTop, R (ψ n) ≤ (j n).val ∧ R (ψ n) ≤ L (ψ n)-(j n).val) →
        Tendsto (fun n ↦ ∫ x, F (ψ n) (i n) x*F (ψ n) (i n+j n) x ∂P (ψ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ((((L n:ℝ)⁻¹)*(∑ i, F n i x)))^2 ∂P n) atTop (𝓝 0) := by
  let C (n : ℕ) (i j : Fin (L n)) := ∫ x, F n i x*F n (i+j) x ∂P n
  have hMax (n : ℕ) (j : Fin (L n)) : ∃ i : Fin (L n), ∀ a : Fin (L n), |C n a j| ≤ |C n i j| := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun a ↦ |C n a j|) ⟨j,Finset.mem_univ _⟩
    exact ⟨i,fun a ↦ hi a (Finset.mem_univ _)⟩
  choose a ha using hMax
  let V (n : ℕ) (j : Fin (L n)) := |C n (a n j) j|
  have hV (n : ℕ) (j : Fin (L n)) : V n j ≤ B^2 := by
    apply abs_integral_le_bound_of_forall_abs_le (P n)
    intro x
    rw [abs_mul,pow_two]
    exact mul_le_mul (hFB _ _ _) (hFB _ _ _) (abs_nonneg _) hB
  have hUnif {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ j : Fin (L n), R n ≤ j.val → R n ≤ L n-j.val → V n j < ε := by
    by_contra h
    have hBad : ∃ᶠ n in atTop, ∃ j : Fin (L n), R n ≤ j.val ∧ R n ≤ L n-j.val ∧ ε ≤ V n j := by
      rw [not_eventually] at h
      exact h.mono fun n hn ↦ by push Not at hn; exact hn
    obtain ⟨ψ,hψ,hPts⟩ := exists_seq_forall_of_frequently hBad
    choose j hj₁ hj₂ hJ using hPts
    have hLim := (hSeq ψ hψ (fun n ↦ a (ψ n) (j n)) j
      (Eventually.of_forall fun n ↦ ⟨hj₁ n,hj₂ n⟩)).abs
    rw [abs_zero] at hLim
    obtain ⟨n,hn⟩ := (hLim.eventually (Iio_mem_nhds hε)).exists
    exact (not_lt_of_ge (hJ n)) hn
  have hLim : Tendsto (fun n ↦ ((L n:ℝ)⁻¹)*(∑ j, V n j)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact Eventually.of_forall fun n ↦ hb.trans_le (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · intro ε hε
      have hErr : Tendsto (fun n ↦ B^2*((2*R n:ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
        have h := hFrac.const_mul (2*B^2)
        rw [mul_zero] at h
        refine h.congr fun n ↦ ?_
        rw [Nat.cast_mul,Nat.cast_ofNat]
        ring
      filter_upwards [hUnif (half_pos hε),hErr.eventually (Iio_mem_nhds (half_pos hε))] with n hn hN
      have h := finAverage_le_of_separated_bound (hL n) (R n) (V n) (sq_nonneg B) (half_pos hε).le
        (hV n) (fun j hj hj' ↦ (hn j hj hj').le)
      change B^2*((2*R n:ℕ):ℝ)/(L n:ℝ) < ε/2 at hN
      exact h.trans_lt (by linarith only [hN])
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hLim
  let _ : NeZero (L n) := ⟨(hL n).ne'⟩
  rw [integral_finAverage_sq (P n) (F n) (hF n) hB (hFB n)]
  have hRow (i : Fin (L n)) : (∑ j : Fin (L n), ∫ x, F n i x*F n j x ∂P n) ≤ ∑ j, V n j := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j ↦ ∫ x, F n i x*F n j x ∂P n)]
    exact Finset.sum_le_sum fun j _ ↦ (le_abs_self (C n i j)).trans (ha n j i)
  calc
    _ ≤ ((L n:ℝ)⁻¹)^2*(∑ _ : Fin (L n), ∑ j, V n j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hRow i) (sq_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [show (L n:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (hL n).ne']

end NHBandPoisson
