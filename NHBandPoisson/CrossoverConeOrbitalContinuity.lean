module

public import NHBandPoisson.GinibreOrbitalRealIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The orbital factor extends continuously when either logarithmic
spectrum has repeated coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 6600000 in
theorem continuous_ginibreOrbitalRealIntegral_joint (k : ℕ) :
    Continuous (fun p : (Fin k→ℝ)×(Fin k→ℝ) ↦ ginibreOrbitalRealIntegral p.1 p.2) := by
  let V := Fin k→ℝ
  let U := ComplexUnitary (Fin k)
  let H (p : (V×V)×U) := ginibreOrbitalRealWeight p.1.1 p.1.2 p.2
  have hD : Continuous (fun a : V ↦ Matrix.diagonal (fun i ↦ (a i:ℂ))) := by
    apply continuous_matrix
    intro i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp (continuous_apply i)
    · simpa only [Matrix.diagonal_apply_ne _ h] using
        (continuous_const : Continuous (fun _ : V ↦ (0:ℂ)))
  have hU : Continuous (fun p : (V×V)×U ↦ p.2.val) := continuous_subtype_val.comp continuous_snd
  have hA := hD.comp (continuous_fst.fst : Continuous (fun p : (V×V)×U ↦ p.1.1))
  have hX := hD.comp (continuous_fst.snd : Continuous (fun p : (V×V)×U ↦ p.1.2))
  have hH : Continuous H := Real.continuous_exp.comp (Complex.continuous_re.comp
    ((((hU.matrix_conjTranspose.mul hA).mul hU).mul hX).matrix_trace))
  apply continuous_iff_seqContinuous.mpr
  intro p p₀ hp
  let C := insert p₀ (range p) ×ˢ (univ:Set U)
  have hC : IsCompact C := hp.isCompact_insert_range.prod isCompact_univ
  have hN : C.Nonempty := ⟨(p₀,1),mem_insert _ _,mem_univ _⟩
  obtain ⟨q,_,hq⟩ := hC.exists_isMaxOn hN (continuous_norm.comp hH).continuousOn
  let ν := complexUnitaryHaar (Fin k)
  have hM (n : ℕ) : AEStronglyMeasurable (fun u : U ↦ H (p n,u)) ν :=
    (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hDom (n : ℕ) : ∀ᵐ u : U ∂ν,‖H (p n,u)‖≤‖H q‖ :=
    ae_of_all _ fun u ↦ hq ⟨mem_insert_of_mem _ (mem_range_self n),mem_univ _⟩
  have hPt : ∀ᵐ u : U ∂ν,Tendsto (fun n ↦ H (p n,u)) atTop (𝓝 (H (p₀,u))) :=
    ae_of_all _ fun u ↦ (hH.tendsto (p₀,u)).comp (hp.prodMk_nhds tendsto_const_nhds)
  exact tendsto_integral_of_dominated_convergence _ hM (integrable_const _) hDom hPt

@[simp] theorem ginibreOrbitalRealIntegral_zero_right {k : ℕ} (x : Fin k→ℝ) :
    ginibreOrbitalRealIntegral x 0=1 := by
  unfold ginibreOrbitalRealIntegral
  have h (u : ComplexUnitary (Fin k)) : ginibreOrbitalRealWeight x 0 u=1 := by
    simp [ginibreOrbitalRealWeight,ginibrePairedOrbitalExponent,Matrix.diagonal_zero]
  simp only [h,integral_const,probReal_univ,one_smul]

end NHBandPoisson
