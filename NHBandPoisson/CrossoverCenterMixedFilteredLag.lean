module

public import NHBandPoisson.CrossoverCenterMixedComplexGaussian
public import NHBandPoisson.CrossoverScalarWickFilter

/-! The positive cyclic filter can be included in the mixed Gaussian
contraction by composing the lag and filter permutations. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverCenterMixedFilteredLag (a : J→ℂ) (w : J→ℝ) (e : J→Equiv.Perm J)
    (W : ℝ) (x y : J→ℝ) : ℂ :=
  (∑ h, a h*∑ i, (∑ r, (w r:ℂ)*(x (e r i):ℂ))*(y (i+h):ℂ))/(Real.sqrt W:ℂ)

set_option maxHeartbeats 6300000 in
theorem crossoverCenterMixedFilteredLag_eq_mixedComplexGaussianLag
    (a : J→ℂ) (w : J→ℝ) (e : J→Equiv.Perm J) (W : ℝ) (x y : J→ℝ) :
    crossoverCenterMixedFilteredLag a w e W x y =
      crossoverCenterMixedComplexGaussianLag (fun p : J×J ↦ a p.1*(w p.2:ℂ))
        (fun p ↦ (Equiv.addRight (-p.1)).trans (e p.2)) W x y := by
  unfold crossoverCenterMixedFilteredLag crossoverCenterMixedComplexGaussianLag
  congr 1
  have hShift (h : J) : (∑ i : J, (∑ r, (w r:ℂ)*(x (e r i):ℂ))*(y (i+h):ℂ))=
      ∑ j : J, (∑ r, (w r:ℂ)*(x (e r (j+ -h)):ℂ))*(y j:ℂ) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (-h))]
    simp only [Equiv.coe_addRight,add_assoc,neg_add_cancel,add_zero]
  simp only [hShift,Fintype.sum_prod_type,Equiv.trans_apply,Equiv.coe_addRight,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

set_option maxHeartbeats 6500000 in
theorem tendsto_measureReal_crossoverCenterMixedFilteredLag_norm_gt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)] (l : ℕ→ℕ)
    (a : ∀ n, Fin (l n+1)→ℂ) (w : ∀ n, Fin (l n+1)→ℝ)
    (e : ∀ n, Fin (l n+1)→Equiv.Perm (Fin (l n+1)))
    (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (y : ∀ n, Ω n → Fin (l n+1) → ℝ) (hy : ∀ n, Measurable (y n))
    {A C B : ℝ} (hA : 0≤A) (hCoeff : ∀ᶠ n in atTop, (∑ i, ‖a n i‖)≤A)
    (hFilter : ∀ᶠ n in atTop, (∑ i, |w n i|)≤C)
    (hEnergy : ∀ᶠ n in atTop, Integrable (fun ω ↦ ∑ j, (y n ω j)^2) (ν n) ∧
      (∫ ω, ∑ j, (y n ω j)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let γ n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ((ν n).prod (γ n)).real
      {x | ε < ‖crossoverCenterMixedFilteredLag (a n) (w n) (e n) (W n) x.2 (y n x.1)‖})
      atTop (𝓝 0) := by
  let b (n : ℕ) (p : Fin (l n+1)×Fin (l n+1)) := a n p.1*(w n p.2:ℂ)
  let q (n : ℕ) (p : Fin (l n+1)×Fin (l n+1)) := (Equiv.addRight (-p.1)).trans (e n p.2)
  have hB : ∀ᶠ n in atTop, (∑ p, ‖b n p‖)≤A*C := by
    filter_upwards [hCoeff,hFilter] with n hn hN
    simp only [b,Fintype.sum_prod_type,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul hn hN (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hA
  simpa only [crossoverCenterMixedFilteredLag_eq_mixedComplexGaussianLag,b,q] using
    tendsto_measureReal_crossoverCenterMixedComplexGaussianLag_norm_gt ν b q W hW y hy hB hEnergy hε

end NHBandPoisson
