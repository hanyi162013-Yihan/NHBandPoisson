module

public import NHBandPoisson.PoissonDirectionRingMargin
public import NHBandPoisson.CumulativeIncrements

/-! Uniform positivity of the margins on a ring follows by propagating
backwards. The constants depend only on the bulk gap and the argument
works with any number of exceptional vertex coefficients. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


theorem drop {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {q y : Fin ℓ → ℝ} {i : Fin ℓ}
    (hq : q i ≤ 1-δ) (hm : margin q y i < δ/2) :
    y i ≤ y ((finRotate ℓ).symm i) - δ := by
  have hp : 0 < ratio y i := neighborhoodRatio_pos _ _
  have hd : ratio y i < 3-δ := by
    by_contra! hn
    have he : 3*q i ≤ (1-δ/2) * ratio y i := by
      nlinarith [mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 1-δ/2)]
    unfold margin at hm
    linarith [(div_le_iff₀ hp).mpr he]
  unfold ratio neighborhoodRatio at hd
  linarith [Real.add_one_le_exp (-y ((finRotate ℓ).symm i)),Real.add_one_le_exp (y i)]

theorem long_drop {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {q y : Fin ℓ → ℝ}
    (hq : ∀ j,q j ≤ 1-δ) (hy : ∀ j,|y j| ≤ Real.log 20) (d : ℕ)
    (hs : ∀ j, |periodicScore q y j| ≤ δ/2 * (1/2400:ℝ)^d)
    (i : Fin ℓ) (hi : margin q y i < δ/2 * (1/2400:ℝ)^d) :
    y i ≤ Real.log 20 - (d:ℝ)*δ := by
  induction d generalizing i with
  | zero => simpa using (le_abs_self _).trans (hy i)
  | succ d ih =>
    let j := (finRotate ℓ).symm i
    let c := δ/2 * (1/2400:ℝ)^d
    have he : δ/2 * (1/2400:ℝ)^(d+1) = c/2400 := by unfold c; rw [pow_succ]; ring
    have hc : 0 < c := by unfold c; positivity
    have hc' : c ≤ δ/2 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have hj : margin q y j < c := by
      apply propagate hc hy j ((hs j).trans_eq he)
      rw [show finRotate ℓ j = i from Equiv.apply_symm_apply _ _,← he]
      exact hi
    have hp := ih (fun k ↦ (hs k).trans (he.le.trans (by linarith : c/2400 ≤ c))) j hj
    have hdrop : y i ≤ y j - δ := drop hδ hδ' (hq i)
      (hi.trans_le (he.le.trans (by linarith)))
    push_cast
    linarith

theorem uniform_margin {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ ε > 0, ∀ {n : ℕ}, ∀ q : Fin n → ℝ,
      (∀ i,q i ∈ Icc 0 (1-δ)) → ∀ y : RingIncrements n,
      (∀ i, |centeredPeriodicScore q y i| ≤ ε) → ∀ i,c ≤ margin q y.val i := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2*Real.log 20 / δ)
  let c := δ/2 * (1/2400:ℝ)^d
  have hc : 0 < c := by unfold c; positivity
  have hu : c ≤ δ/2 := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨c,⟨hc,by linarith⟩,min (c/2) (1/8),by positivity,?_⟩
  intro n q hq y hs i
  have hp : ∀ j, |periodicScore q y.val j| ≤ 2 * min (c/2) (1/8) := by
    obtain ⟨x,hx⟩ := logMassIncrements_surjective_on_ring y
    rw [← hx]
    exact periodicScore_abs_le_twice_centered q x (c:=(∑ k,periodicScore q y.val k)/(n:ℝ))
      (fun j ↦ by rw [hx]; exact hs j)
  have h1 := min_le_left (c/2) (1/8)
  have h2 := min_le_right (c/2) (1/8)
  have hy := coarse (q:=q) (y:=y.val) (fun j ↦ ⟨(hq j).1,(hq j).2.trans (by linarith)⟩)
    (fun j ↦ by linarith [hp j])
  by_contra! hn
  have hk := long_drop hδ hδ' (fun j ↦ (hq j).2) hy d
    (fun j ↦ (hp j).trans (by linarith : 2 * min (c/2) (1/8) ≤ c)) i hn
  linarith [(abs_le.mp (hy i)).1,(div_lt_iff₀ hδ).mp hd]

end NHBandPoisson.DirectionRing

