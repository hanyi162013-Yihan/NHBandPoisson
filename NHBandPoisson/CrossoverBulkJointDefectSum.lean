module

public import NHBandPoisson.CrossoverDefectSetSum

/-! Independent positive, angular, and radial defect sets can be summed
with one width-dependent reserve once their sector bounds are in the
same units. -/

@[expose] public noncomputable section

open Filter
open scoped Topology BigOperators

namespace NHBandPoisson

theorem crossoverJointDefectSum_eq (P A R : ℕ) (x y z : ℝ) :
    (∑ d : Finset (Fin P), ∑ a : Finset (Fin A), ∑ r : Finset (Fin R),
      if d=∅ ∧ a=∅ ∧ r=∅ then 0 else x^d.card*y^a.card*z^r.card) =
        (1+x)^P*(1+y)^A*(1+z)^R-1 := by
  classical
  have hTotal (L : ℕ) (w : ℝ) : (∑ d : Finset (Fin L),w^d.card)=(1+w)^L := by
    have hSet : (Finset.univ : Finset (Finset (Fin L))) =
        (Finset.univ : Finset (Fin L)).powerset := by
      ext d
      simp
    rw [hSet]
    have h := Finset.sum_erase_add ((Finset.univ : Finset (Fin L)).powerset)
      (fun d ↦ w^d.card) (Finset.empty_mem_powerset _)
    change crossoverDefectSetSum L w+w^(∅ : Finset (Fin L)).card=_ at h
    rw [crossoverDefectSetSum_eq,Finset.card_empty,pow_zero] at h
    linarith only [h]
  have h (d : Finset (Fin P)) (a : Finset (Fin A)) (r : Finset (Fin R)) :
      (if d=∅ ∧ a=∅ ∧ r=∅ then 0 else x^d.card*y^a.card*z^r.card) =
        x^d.card*y^a.card*z^r.card - (if d=∅ ∧ a=∅ ∧ r=∅ then 1 else 0) := by
    split_ifs with h
    · obtain ⟨rfl,rfl,rfl⟩ := h
      simp
    · rw [sub_zero]
  simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hTotal R z]
  have hProd : (∑ d : Finset (Fin P), ∑ a : Finset (Fin A), x^d.card*y^a.card*(1+z)^R) =
      (1+x)^P*(1+y)^A*(1+z)^R := by
    simp only [← Finset.sum_mul,← Finset.mul_sum,hTotal]
  rw [hProd]
  congr 1
  simp [ite_and]

theorem tendsto_crossoverJointDefectSum_weighted
    (W : ℕ→ℝ) (P A R : ℕ→ℕ) (hW : Tendsto W atTop atTop)
    {H B K c : ℝ} (hH : 0≤H) (hB : 0≤B) (hK : 0≤K) (hc : 0<c)
    (hL : ∀ᶠ j in atTop, ((P j+A j+R j:ℕ):ℝ)≤H*W j)
    (p s : ℕ) (x y z : ℕ→ℝ)
    (hRates : ∀ᶠ j in atTop, let v := (K*W j)^s*Real.exp (-c*W j)
      0≤x j ∧ x j≤v ∧ 0≤y j ∧ y j≤v ∧ 0≤z j ∧ z j≤v) :
    Tendsto (fun j ↦ (W j)^p*Real.exp (B*Real.sqrt (W j))*
      ((1+x j)^P j*(1+y j)^A j*(1+z j)^R j-1)) atTop (𝓝 0) := by
  have h := tendsto_crossoverDefectSetSum_weighted W (fun j ↦ P j+A j+R j)
    hW hH hB hK hc hL p s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hW.eventually_ge_atTop 0,hRates] with j hWj h
    obtain ⟨hx,_,hy,_,hz,_⟩ := h
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith)))
        (one_le_pow₀ (by linarith))))
  · filter_upwards [hW.eventually_ge_atTop 0,hRates] with j hWj h
    obtain ⟨hx,hx',hy,hy',hz,hz'⟩ := h
    rw [crossoverDefectSetSum_eq,pow_add,pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sub_le_sub_right
    exact mul_le_mul_of_nonneg'
      (mul_le_mul_of_nonneg' (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hx') _)
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hy') _)
        (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hz') _)
      (by positivity) (by positivity)

end NHBandPoisson
