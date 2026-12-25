module

public import NHBandPoisson.GinibreHeatStepExponentialEnergy
public import NHBandPoisson.GinibreIndependentHeatProducts

/-! A cyclic window of the closed heat bridge has the chordal
energy moments of a heat step at the length of that window. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 2500000 in
theorem exists_ginibreSpectralHeatBridge_window_exponentialEnergy_le (k : ℕ) (hk : 0<k) :
    ∃ T a C : ℝ, 0<T ∧ 0<a ∧ 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ m n : ℕ,
      ((m+1+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) → (((m+1+n:ℕ)+1:ℝ)*τ)≤T →
      ∀ s : Fin (m+1+n+1),
      let e := ginibreCyclicWindowIndex (show m+1≤m+1+n+1 by omega) s
      let v (x : Fin (m+1+n+1) → G[k]) := ginibreOrderedFinProduct (x ∘ e)
      (∫⁻ x, ENNReal.ofReal (Real.exp (a*ginibreAngularStepEnergy (v x)/((m+1:ℝ)*τ)))
        ∂ginibreSpectralHeatBridge k τ (m+1+n))≤ENNReal.ofReal C := by
  obtain ⟨T₁,a,C,hT₁,ha,hC,hStep⟩ := exists_ginibreSpectralHeatStep_exponentialEnergy_le k hk
  obtain ⟨T₂,B,hT₂,hB,hWin⟩ := exists_ginibreSpectralHeatBridge_window_bound k
  refine ⟨min T₁ T₂,a,B*C,lt_min hT₁ hT₂,ha,mul_pos hB hC,?_⟩
  intro τ hτ m n hmn hSmall s e v
  let t := (m+1:ℝ)*τ
  let f (u : G[k]) := ENNReal.ofReal (Real.exp (a*ginibreAngularStepEnergy u/t))
  let g (x : Fin (m+1) → G[k]) := f (ginibreOrderedFinProduct x)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((measurable_ginibreAngularStepEnergy.const_mul a).div_const t).exp
  have hg : Measurable g := hf.comp (measurable_ginibreOrderedFinProduct _)
  have ht : 0<t := by unfold t; positivity
  have hLe : t≤(((m+1+n:ℕ)+1:ℝ)*τ) := by
    unfold t
    apply mul_le_mul_of_nonneg_right _ hτ.le
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hStep' : (∫⁻ u, f u ∂(H[k]).withDensity (ginibreSpectralHeatKernel k t))≤ENNReal.ofReal C :=
    hStep t ht (hLe.trans (hSmall.trans (min_le_left _ _)))
  change (∫⁻ x, g (x ∘ e) ∂ginibreSpectralHeatBridge k τ (m+1+n))≤_
  refine (hWin τ hτ (m+1) n hmn (hSmall.trans (min_le_right _ _)) s g hg).trans ?_
  have he := lintegral_ginibreSpectralHeatStep_orderedProduct k m hτ f hf
  change (∫⁻ x, g x ∂Measure.pi (fun _ : Fin (m+1) ↦
    (H[k]).withDensity (ginibreSpectralHeatKernel k τ)))=∫⁻ u, f u ∂(H[k]).withDensity
      (ginibreSpectralHeatKernel k t) at he
  rw [he,ENNReal.ofReal_mul hB.le]
  exact mul_le_mul' le_rfl hStep'

theorem ginibre_energy_pow_le_exp {t a e : ℝ} (ht : 0<t) (ha : 0<a) (he : 0≤e) (j : ℕ) :
    e^j≤((j.factorial:ℝ)*(t/a)^j)*Real.exp (a*e/t) := by
  have h := Real.pow_div_factorial_le_exp (a*e/t) (div_nonneg (mul_nonneg ha.le he) ht.le) j
  have h' := mul_le_mul_of_nonneg_left h (show 0≤(j.factorial:ℝ)*(t/a)^j by positivity)
  refine le_trans (le_of_eq ?_) h'
  simp only [div_pow,mul_pow]
  have ht' : t^j≠0 := pow_ne_zero _ ht.ne'
  have ha' : a^j≠0 := pow_ne_zero _ ha.ne'
  have hj : (j.factorial:ℝ)≠0 := by exact_mod_cast j.factorial_ne_zero
  field_simp

set_option maxHeartbeats 1600000 in
theorem exists_ginibreSpectralHeatBridge_window_energy_moments_le (k : ℕ) (hk : 0<k) :
    ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ m n : ℕ,
      ((m+1+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) → (((m+1+n:ℕ)+1:ℝ)*τ)≤T →
      ∀ s : Fin (m+1+n+1),
      let e := ginibreCyclicWindowIndex (show m+1≤m+1+n+1 by omega) s
      let v (x : Fin (m+1+n+1) → G[k]) := ginibreOrderedFinProduct (x ∘ e)
      (∫⁻ x, ENNReal.ofReal ((ginibreAngularStepEnergy (v x))^j)
        ∂ginibreSpectralHeatBridge k τ (m+1+n))≤ENNReal.ofReal (C*((m+1:ℝ)*τ)^j) := by
  obtain ⟨T,a,B,hT,ha,hB,hWin⟩ := exists_ginibreSpectralHeatBridge_window_exponentialEnergy_le k hk
  refine ⟨T,hT,fun j ↦ ?_⟩
  let C := (j.factorial:ℝ)*B/a^j
  have hj : 0<(j.factorial:ℝ) := by exact_mod_cast j.factorial_pos
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro τ hτ m n hmn hSmall s e v
  let t := (m+1:ℝ)*τ
  let η := ginibreSpectralHeatBridge k τ (m+1+n)
  let L := (j.factorial:ℝ)*(t/a)^j
  have ht : 0<t := by unfold t; positivity
  have hL : 0≤L := by unfold L; positivity
  let f (x : Fin (m+1+n+1) → G[k]) :=
    ENNReal.ofReal (Real.exp (a*ginibreAngularStepEnergy (v x)/t))
  have hP (x : Fin (m+1+n+1) → G[k]) :
      ENNReal.ofReal ((ginibreAngularStepEnergy (v x))^j)≤ENNReal.ofReal L*f x := by
    rw [← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal (ginibre_energy_pow_le_exp ht ha (ginibreAngularStepEnergy_nonneg _) j)
  refine (lintegral_mono hP).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (hWin τ hτ m n hmn hSmall s)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  unfold L C
  rw [div_pow]
  ring

end NHBandPoisson
