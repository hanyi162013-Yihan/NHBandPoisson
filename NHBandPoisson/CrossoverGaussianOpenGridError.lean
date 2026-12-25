module

public import NHBandPoisson.CrossoverGaussianCompleteBlockPrefix
public import NHBandPoisson.DependentRowProduct
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The complete-block approximation is uniform on any fixed
finite grid of labeled Gaussian open paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

theorem measurePreserving_crossoverInnovationChannel_eval (L : ℕ) (a : I) :
    MeasurePreserving (fun x : Fin L × I → ℝ ↦ fun i ↦ x (i,a))
      (Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)) (crossoverGaussianBlockLaw L) := by
  have hG := (measurePreserving_curry_const (I := I) (J := Fin L) (gaussianReal 0 1)).comp
    (measurePreserving_piCongrLeft (fun _ : I × Fin L ↦ gaussianReal 0 1) (Equiv.prodComm (Fin L) I))
  exact (measurePreserving_eval (fun _ : I ↦ crossoverGaussianBlockLaw L) a).comp hG

set_option maxHeartbeats 7000000 in
theorem tendsto_measureReal_crossoverCompleteBlockPrefixEval_grid_error
    {r d : ℕ} (hd : 0<d) (t : Fin (r+1) → unitInterval)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n ↦ (Measure.pi (fun _ : Fin (l n+1) × I ↦ gaussianReal 0 1)).real
      {x | ε < dist (fun j a ↦ crossoverIidGaussianOpenGridEval (l n) (t j) (fun i ↦ x (i,a)))
        (fun j a ↦ crossoverCompleteBlockPrefixEval (l n+1) d (t j) (fun i ↦ x (i,a)))}) atTop (𝓝 0) := by
  let L n := l n+1
  let ν n := Measure.pi (fun _ : Fin (L n) × I ↦ gaussianReal 0 1)
  let F (n : ℕ) (x : Fin (L n) × I → ℝ) (j : Fin (r+1)) (a : I) :=
    crossoverIidGaussianOpenGridEval (l n) (t j) (fun i ↦ x (i,a)) -
      crossoverCompleteBlockPrefixEval (L n) d (t j) (fun i ↦ x (i,a))
  let S (n : ℕ) (p : Fin (r+1) × I) := {x : Fin (L n) × I → ℝ | ε < |F n x p.1 p.2|}
  have hT : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
  let C := ((Fintype.card (Fin (r+1) × I) : ℝ)*(d:ℝ))/ε^2
  have hU := (tendsto_inv_atTop_zero.comp hT).const_mul C
  rw [mul_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards with n
  have hS (p : Fin (r+1) × I) : (ν n).real (S n p) ≤ ((d:ℝ)/(L n:ℝ))/ε^2 := by
    let R (x : Fin (L n) × I → ℝ) (i : Fin (L n)) := x (i,p.2)
    let g (x : Fin (L n) → ℝ) :=
      (crossoverIidGaussianOpenGridEval (l n) (t p.1) x - crossoverCompleteBlockPrefixEval (L n) d (t p.1) x)^2
    have hMP : MeasurePreserving R (ν n) (crossoverGaussianBlockLaw (L n)) :=
      measurePreserving_crossoverInnovationChannel_eval (L n) p.2
    obtain ⟨hI, hE⟩ := integrable_and_integral_sq_crossoverIidGaussianOpenGridEval_sub_completeBlockPrefixEval_le
      (l := l n) hd (t p.1)
    have hIG : Integrable (g ∘ R) (ν n) := hMP.integrable_comp_of_integrable hI
    have hG : (∫ x, (F n x p.1 p.2)^2 ∂ν n) ≤ (d:ℝ)/(L n:ℝ) := by
      have he : (∫ x, g x ∂(ν n).map R) = ∫ x, g (R x) ∂ν n :=
        integral_map hMP.aemeasurable (hMP.map_eq.symm ▸ hI.1)
      rw [hMP.map_eq] at he
      change (∫ x, g (R x) ∂ν n) ≤ _
      exact he ▸ hE
    have hSub : S n p ⊆ {x | ε^2 ≤ (F n x p.1 p.2)^2} := by
      intro x hx
      exact (le_of_lt ((sq_lt_sq₀ hε.le (abs_nonneg _)).mpr (show ε < |F n x p.1 p.2| from hx))).trans_eq (sq_abs _)
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all (ν n) fun x ↦ sq_nonneg (F n x p.1 p.2))
      (show Integrable (fun x ↦ (F n x p.1 p.2)^2) (ν n) from hIG) (ε^2)
    refine (measureReal_mono hSub).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
    rw [mul_comm]
    exact hM.trans hG
  have hSub : {x : Fin (L n) × I → ℝ | ε < dist
      (fun j a ↦ crossoverIidGaussianOpenGridEval (l n) (t j) (fun i ↦ x (i,a)))
      (fun j a ↦ crossoverCompleteBlockPrefixEval (L n) d (t j) (fun i ↦ x (i,a)))} ⊆ ⋃ p, S n p := by
    intro x hx
    change ε < dist
      (fun j a ↦ crossoverIidGaussianOpenGridEval (l n) (t j) (fun i ↦ x (i,a)))
      (fun j a ↦ crossoverCompleteBlockPrefixEval (L n) d (t j) (fun i ↦ x (i,a))) at hx
    by_contra h
    apply (not_le_of_gt hx)
    apply (dist_pi_le_iff hε.le).mpr
    intro j
    apply (dist_pi_le_iff hε.le).mpr
    intro a
    have hp : x ∉ S n (j,a) := fun h' ↦ h (mem_iUnion.mpr ⟨(j,a),h'⟩)
    rw [Real.dist_eq]
    exact le_of_not_gt hp
  calc
    _ ≤ (ν n).real (⋃ p, S n p) := measureReal_mono hSub
    _ ≤ ∑ p, (ν n).real (S n p) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin (r+1) × I, ((d:ℝ)/(L n:ℝ))/ε^2 := Finset.sum_le_sum fun p _ ↦ hS p
    _ = _ := by
      simp only [C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Function.comp_apply, div_eq_mul_inv]
      ring

end NHBandPoisson
