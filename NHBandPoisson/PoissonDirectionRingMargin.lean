module

public import NHBandPoisson.PoissonDirectionRingScore

/-! A deterministic margin argument for arbitrary vertex energies in the
bulk. A vertex with small margin forces a drop in the adjacent log increments.
The small score propagates the small margin backwards, so a long chain of
such drops would contradict the coarse increment bound. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


def ratio (y : Fin ℓ → ℝ) (i : Fin ℓ) :=
  neighborhoodRatio (y ((finRotate ℓ).symm i)) (y i)

def margin (q y : Fin ℓ → ℝ) (i : Fin ℓ) := 1-3*q i / ratio y i

theorem score_margin (q y : Fin ℓ → ℝ) (i : Fin ℓ) :
    periodicScore q y i =
      Real.exp (y i) / ratio y i * margin q y i -
      Real.exp (-y i) / ratio y (finRotate ℓ i) * margin q y (finRotate ℓ i) := by
  simp only [periodicScore,bondResponse,margin,ratio,neighborhoodRatio,Equiv.symm_apply_apply]
  rw [add_right_comm (1:ℝ) (Real.exp (y i))]

private theorem log_upper {q p u v w : ℝ} (hq : q ≤ 1) (hp : 0 ≤ p)
    (hu : |u| ≤ v) (h :
      bondResponse q (Real.exp v) (Real.exp (-u)) -
        bondResponse p (Real.exp (-v)) (Real.exp w) ≤ 1/4) :
    v ≤ Real.log 20 := by
  by_contra! hn
  have hv : 20 ≤ Real.exp v := ((Real.log_lt_iff_lt_exp (by norm_num)).mp hn).le
  have he : Real.exp (-u) ≤ Real.exp v := Real.exp_le_exp.mpr ((neg_le_abs u).trans hu)
  rw [Real.exp_neg v] at h
  exact (not_lt_of_ge h) (large_ratio_bondResponse_sub_lower hp hq hv
    (Real.exp_nonneg _) he (Real.exp_nonneg _))

theorem coarse {q y : Fin ℓ → ℝ} (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (hs : ∀ i, |periodicScore q y i| ≤ 1/4) (j : Fin ℓ) :
    |y j| ≤ Real.log 20 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun t ↦ |y t|) ⟨j,Finset.mem_univ _⟩
  have hd (k : Fin ℓ) : |y k| ≤ |y i| := hi k (Finset.mem_univ _)
  refine (hd j).trans ?_
  by_cases hy : 0 ≤ y i
  · rw [abs_of_nonneg hy] at hd ⊢
    exact log_upper (hq i).2 (hq _).1 (hd ((finRotate ℓ).symm i)) (w:=y (finRotate ℓ i))
      ((le_abs_self _).trans (hs i))
  · have hy' := le_of_not_ge hy
    rw [abs_of_nonpos hy'] at hd ⊢
    refine log_upper (hq (finRotate ℓ i)).2 (hq i).1 (u := -y (finRotate ℓ i))
      (w := -y ((finRotate ℓ).symm i)) (by rw [abs_neg]; exact hd _) ?_
    rw [neg_neg,neg_neg,← neg_sub]
    exact (neg_le_abs (periodicScore q y i)).trans (hs i)

theorem ratio_bounds {y : Fin ℓ → ℝ} (hy : ∀ i, |y i| ≤ Real.log 20) (i : Fin ℓ) :
    1/1200 ≤ Real.exp (y i) / ratio y i ∧
      Real.exp (-y i) / ratio y (finRotate ℓ i) ∈ Icc (0:ℝ) 1 := by
  have hd : 0 < ratio y i := neighborhoodRatio_pos _ _
  have h (j : Fin ℓ) : Real.exp (y j) ≤ 20 ∧ Real.exp (-y j) ≤ 20 := by
    have hh : Real.exp |y j| ≤ 20 := (Real.exp_le_exp.mpr (hy j)).trans_eq (Real.exp_log (by norm_num))
    exact ⟨(Real.exp_le_exp.mpr (le_abs_self _)).trans hh,
      (Real.exp_le_exp.mpr (neg_le_abs _)).trans hh⟩
  have he : 1/20 ≤ Real.exp (y i) := by
    rw [one_div,← Real.exp_log (by norm_num : (0:ℝ)<20),← Real.exp_neg]
    exact Real.exp_le_exp.mpr (abs_le.mp (hy i)).1
  refine ⟨(le_div_iff₀ hd).mpr ?_,div_nonneg (Real.exp_nonneg _) (neighborhoodRatio_pos _ _).le,
    (div_le_one (neighborhoodRatio_pos _ _)).mpr ?_⟩
  · unfold ratio neighborhoodRatio
    linarith [(h i).1,(h ((finRotate ℓ).symm i)).2]
  · simp only [neighborhoodRatio,Equiv.symm_apply_apply]
    linarith [Real.exp_nonneg (y (finRotate ℓ i))]

theorem propagate {q y : Fin ℓ → ℝ} {c : ℝ} (hc : 0 < c)
    (hy : ∀ i, |y i| ≤ Real.log 20) (i : Fin ℓ)
    (hs : |periodicScore q y i| ≤ c/2400)
    (hm : margin q y (finRotate ℓ i) < c/2400) : margin q y i < c := by
  by_contra! hn
  obtain ⟨hu,hv⟩ := ratio_bounds hy i
  have h1 := mul_le_mul hu hn hc.le (by positivity)
  have h3 := mul_le_of_le_one_left (by positivity : 0 ≤ c/2400) hv.2
  have hs' := (le_abs_self _).trans hs
  rw [score_margin] at hs'
  have ht : Real.exp (-y i) / ratio y (finRotate ℓ i) * margin q y (finRotate ℓ i) < c/2400 := by
    rcases hv.1.eq_or_lt with he|he
    · rw [← he,zero_mul]; positivity
    · exact (mul_lt_mul_of_pos_left hm he).trans_le h3
  linarith

end NHBandPoisson.DirectionRing

