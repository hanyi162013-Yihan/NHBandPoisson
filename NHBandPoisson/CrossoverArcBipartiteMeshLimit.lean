module

public import NHBandPoisson.CrossoverArcBipartiteTransfer
public import NHBandPoisson.CrossoverArcEulerConsistency

/-! The sampled bipartite transfer converges to its canonical
continuum endpoint across a countable set of jumps. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem tendsto_crossoverArcBipartiteEulerTransfer (r s : ℂ) (p q : ℝ→ℂ)
    (hp : ∀ t,IntervalIntegrable p volume 0 t) (hq : ∀ t,IntervalIntegrable q volume 0 t)
    (hpm : Measurable p) (hqm : Measurable q) {S : Set ℝ} (hS : S.Countable)
    (hPc : ∀ t∈Ioo (0:ℝ) 1 \ S,ContinuousAt p t)
    (hQc : ∀ t∈Ioo (0:ℝ) 1 \ S,ContinuousAt q t)
    {R : ℝ} (hR : ∀ t∈Icc (0:ℝ) 1,‖crossoverArcBipartiteCoefficient r s p q t‖≤R) :
    Tendsto (fun n : ℕ ↦ crossoverArcEulerTransfer r s ((1/(n+1):ℝ):ℂ)
      (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n) (n+1)) atTop
      (𝓝 (crossoverArcBipartiteTransfer r s p q 1)) := by
  let C := crossoverArcBipartiteCoefficient r s p q
  let Φ := crossoverArcBipartiteTransfer r s p q
  let Ψ (x : ℝ) := Φ (projIcc 0 1 zero_le_one x)
  have hC (t : ℝ) : IntervalIntegrable C volume 0 t :=
    intervalIntegrable_crossoverArcBipartiteCoupling _ _ ((hq t).const_mul r) ((hp t).const_mul s)
  have hCm : Measurable C := continuous_crossoverArcBipartiteCoupling_pair.measurable.comp
    ((measurable_const.mul hqm).prodMk (measurable_const.mul hpm))
  have hCc (t : ℝ) (ht : t∈Ioo (0:ℝ) 1 \ S) : ContinuousAt C t :=
    continuous_crossoverArcBipartiteCoupling_pair.continuousAt.comp
      ((continuousAt_const.mul (hQc t ht)).prodMk (continuousAt_const.mul (hPc t ht)))
  have hR₀ : 0≤R := (norm_nonneg (C 0)).trans (hR 0 ⟨le_rfl,zero_le_one⟩)
  have hΦ : ContinuousOn Φ (Icc 0 1) := continuousOn_crossoverArcVolterraSolution C hC hR₀ hR
  have hΨ : Continuous Ψ := (continuousOn_iff_continuous_domRestrict.mp hΦ).comp continuous_projIcc
  have hEq (x : ℝ) (hx : x∈Icc 0 1) : Ψ x=Φ x := by
    change Φ (projIcc 0 1 zero_le_one x)=Φ x
    rw [projIcc_of_mem zero_le_one hx]
  let G (x : ℝ) := C x*Ψ x
  have hGi (t : ℝ) : IntervalIntegrable G volume 0 t := (hC t).mul_continuousOn hΨ.continuousOn
  have hGm : Measurable G := hCm.mul hΨ.measurable
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hΨ.continuousOn
  have hGB (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖G t‖≤R*B :=
    (norm_mul_le _ _).trans (mul_le_mul (hR t ht) (hB t ht) (norm_nonneg _) hR₀)
  have hGc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt G t := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),
      ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) (1:ℝ)),
      ae_restrict_of_ae (hS.ae_notMem (volume:Measure ℝ))] with t ht ht₁ htS
    exact (hCc t ⟨⟨ht.1,lt_of_le_of_ne ht.2 ht₁⟩,htS⟩).mul hΨ.continuousAt
  have hSolve (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : Ψ t=1+(∫ x in (0:ℝ)..t,G x) := by
    rw [hEq t ht]
    have h := crossoverArcVolterraSolution_eq_integral C hC hR₀ hR ht
    change Φ t=1+(∫ x in (0:ℝ)..t,C x*Φ x) at h
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    change C x*Φ x=C x*Ψ x
    rw [hEq x (Icc_subset_Icc_right ht.2 hx)]
  let U (n : ℕ) := crossoverArcEulerTransfer r s ((1/(n+1):ℝ):ℂ)
    (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n)
  have hU (n j : ℕ) (_ : j<n+1) :
      U n (j+1)=(1+(1/(n+1):ℝ) • C (crossoverArcMeshTime n j))*U n j := by
    change (1+((1/(n+1):ℝ):ℂ) •
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal
        ![p (crossoverArcMeshTime n j),q (crossoverArcMeshTime n j)]))*U n j=_
    have hS (A : M) : ((1/(n+1):ℝ):ℂ) • A=(1/(n+1):ℝ) • A := by
      ext i j
      simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    have hCeq : C (crossoverArcMeshTime n j)=crossoverArcBipartiteCoupling r s*
        Matrix.diagonal ![p (crossoverArcMeshTime n j),q (crossoverArcMeshTime n j)] :=
      crossoverArcBipartiteCoefficient_eq_mul r s p q _
    rw [hCeq,hS]
  have h := tendsto_crossoverArcEuler_mesh_of_integral C Ψ U hR₀ hR
    (fun t _ ↦ hGi t) hGm hGB hGc hSolve (fun _ ↦ rfl) hU
  rwa [hEq 1 ⟨zero_le_one,le_rfl⟩] at h

end NHBandPoisson
