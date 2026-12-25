module

public import NHBandPoisson.ResidueProjector
public import NHBandPoisson.ResolventTrace

/-! The trace of the simple spectral projector. -/

@[expose] public section

open Filter
open scoped Matrix BigOperators Topology

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem eventually_shiftedBandMatrix_det_ne_zero_near_simpleRoot
    (A : BandMatrix W ℓ) {w : ℂ} (hA : A.charpoly.Separable) (hw : A.charpoly.IsRoot w) :
    ∀ᶠ z in 𝓝[≠] w, (shiftedBandMatrix A z).det ≠ 0 := by
  let q := deflatedCharpoly A w
  have hq : q.eval w ≠ 0 := by
    rw [show q.eval w = A.charpoly.derivative.eval w from eval_deflatedCharpoly_at_root A hw]
    exact eval_derivative_ne_zero_of_root_separable hA hw
  have hqn : ∀ᶠ z in 𝓝 w, q.eval z ≠ 0 := q.continuous.continuousAt.eventually_ne hq
  filter_upwards [hqn.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ({w}ᶜ : Set ℂ) ∈ 𝓝[≠] w)] with z hz hn
  have hzne : z ≠ w := hn
  have hr : A.charpoly.eval z = (z-w) * q.eval z := by
    rw [charpoly_eq_mul_deflatedCharpoly A hw]
    simp [q]
  have hf : A.charpoly.eval z ≠ 0 := by rw [hr]; exact mul_ne_zero (sub_ne_zero.mpr hzne) hz
  rw [eval_charpoly_eq_det_neg_shifted, Matrix.det_neg] at hf
  exact (mul_ne_zero_iff.mp hf).2

/-- Each simple spectral projector has trace one. -/
theorem spectralResidueProjector_trace (A : BandMatrix W ℓ) {w : ℂ}
    (hA : A.charpoly.Separable) (hw : A.charpoly.IsRoot w) :
    (spectralResidueProjector A w).trace = 1 := by
  let I := Fin (Fintype.card (Site W ℓ))
  let E (j : I) := orderedEigenvalues A j
  obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A w).mp
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hw)
  let r (k : I) (z : ℂ) := (w-z) * (E k-z)⁻¹
  let v (k : I) : ℂ := if k = j then 1 else 0
  have hR (k : I) : Tendsto (r k) (𝓝[≠] w) (𝓝 (v k)) := by
    by_cases hk : k = j
    · subst k
      have hEq : (fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[𝓝[≠] w] r j := by
        filter_upwards [(self_mem_nhdsWithin : ({w}ᶜ : Set ℂ) ∈ 𝓝[≠] w)] with z hz
        have hzne : z ≠ w := hz
        have hshift : w - z ≠ 0 := sub_ne_zero.mpr hzne.symm
        dsimp only [r, E]
        rw [hj, mul_inv_cancel₀ hshift]
      simpa only [v, ite_eq_left rfl] using tendsto_const_nhds.congr' hEq
    · have hn : E k - w ≠ 0 := by
        intro hh
        exact hk (orderedEigenvalues_injective_of_separable hA ((sub_eq_zero.mp hh).trans hj.symm))
      have hCont : ContinuousAt (r k) w :=
        (continuous_const.sub continuous_id).continuousAt.mul
          ((continuous_const.sub continuous_id).continuousAt.inv₀ hn)
      have h0 : r k w = v k := by simp [r, v, hk]
      rw [← h0]
      exact hCont.continuousWithinAt
  have hsum : Tendsto (fun z ↦ ∑ k, r k z) (𝓝[≠] w) (𝓝 (∑ k, v k)) :=
    tendsto_finsetSum _ fun k _ ↦ hR k
  have hT : Continuous (fun B : BandMatrix W ℓ ↦ B.trace) := continuous_id.matrix_trace
  let G (z : ℂ) := ((w-z) • (shiftedBandMatrix A z)⁻¹).trace
  have hLim : Tendsto G (𝓝[≠] w) (𝓝 (spectralResidueProjector A w).trace) :=
    hT.continuousAt.tendsto.comp (tendsto_resolvent_simple_projector A hA hw)
  have hEq : G =ᶠ[𝓝[≠] w] (fun z ↦ ∑ k, r k z) := by
    filter_upwards [eventually_shiftedBandMatrix_det_ne_zero_near_simpleRoot A hA hw] with z hz
    dsimp only [G, r, E]
    rw [Matrix.trace_smul, smul_eq_mul, trace_shiftedBandMatrix_inverse_eq_sum A z hz, Finset.mul_sum]
  exact (tendsto_nhds_unique_of_eventuallyEq hLim hsum hEq).trans (by simp [v])

end NHBandPoisson
