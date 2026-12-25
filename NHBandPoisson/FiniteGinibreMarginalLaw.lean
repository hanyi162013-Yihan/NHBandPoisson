module

public import NHBandPoisson.FiniteGinibreLaw

/-! Point marginals of the finite Ginibre tuple density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

def finiteGinibreRawMeasure (N k : ℕ) : Measure (Fin k → ℂ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (finiteGinibreDensity N x))

theorem finiteGinibreDensity_reindex (N : ℕ) {k : ℕ}
    (e : Equiv.Perm (Fin k)) (x : Fin k → ℂ) :
    finiteGinibreDensity N (x ∘ e) = finiteGinibreDensity N x := by
  unfold finiteGinibreDensity finiteGinibreDet
  let M : Matrix (Fin k) (Fin k) ℂ := .of fun i j ↦ finiteGinibreKernel N (x i) (x j)
  change (M.submatrix e e).det.re = M.det.re
  rw [Matrix.det_submatrix_equiv_self]

theorem measurePreserving_perm_finiteGinibreRawMeasure (N : ℕ) {k : ℕ}
    (p : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun x : Fin k → ℂ ↦ x ∘ p)
      (finiteGinibreRawMeasure N k) (finiteGinibreRawMeasure N k) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℂ) p.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℂ) p.symm
  have hF : (E : (Fin k → ℂ) → Fin k → ℂ) = fun x ↦ x ∘ p :=
    funext (fun x ↦ funext (piCongrLeft_complex_apply p x))
  rw [← hF]
  refine ⟨E.measurable,?_⟩
  let d (x : Fin k → ℂ) := ENNReal.ofReal (finiteGinibreDensity N x)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp (continuous_finiteGinibreDensity N k).measurable
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ x, f x ∂(volume.withDensity d).map E) = ∫⁻ x, f x ∂volume.withDensity d
  rw [lintegral_map hf E.measurable]
  let g := f ∘ E
  have hg : Measurable g := hf.comp E.measurable
  change (∫⁻ x, g x ∂volume.withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hg,lintegral_withDensity_eq_lintegral_mul _ hd hf]
  calc
    _ = ∫⁻ x, (d*f) (E x) := by
      apply lintegral_congr
      intro x
      have h : d (E x) = d x := by
        rw [show E x = x ∘ p from congrFun hF x]
        exact congrArg ENNReal.ofReal (finiteGinibreDensity_reindex N p x)
      change d x * f (E x) = d (E x) * f (E x)
      rw [h]
    _ = _ := hE.lintegral_comp (hd.mul hf)

private theorem finiteGinibreTail_integrand (N k : ℕ) (hk : k ≤ N)
    (x : Fin k → ℂ) (a : ℝ≥0∞) :
    (∫⁻ z, ENNReal.ofReal (finiteGinibreDensity N (Fin.cons z x)) * a) =
      ((N-k : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (finiteGinibreDensity N x) * a) := by
  let F (z : ℂ) : ℂ × (Fin k → ℂ) := (z,x)
  have hF : Measurable F := measurable_id.prodMk measurable_const
  let D (p : ℂ × (Fin k → ℂ)) :=
    ENNReal.ofReal (finiteGinibreDensity N (Fin.cons p.1 p.2))
  have hD : Measurable D :=
    (ENNReal.measurable_ofReal.comp (continuous_finiteGinibreDensity N (k+1)).measurable).comp
      (volume_preserving_finCons k).measurable
  have hm : Measurable (D ∘ F) := hD.comp hF
  change (∫⁻ z, (D ∘ F) z * a) = _
  rw [lintegral_mul_const _ hm]
  change (∫⁻ z, ENNReal.ofReal (finiteGinibreDensity N (Fin.cons z x))) * a = _
  rw [lintegral_finiteGinibreDensity_cons N k hk,mul_assoc]

set_option maxHeartbeats 800000 in
theorem map_finiteGinibreRawMeasure_tail (N k : ℕ) (hk : k ≤ N) :
    (finiteGinibreRawMeasure N (k+1)).map (fun x : Fin (k+1) → ℂ ↦ x ∘ Fin.succ) =
      ((N-k : ℕ) : ℝ≥0∞) • finiteGinibreRawMeasure N k := by
  let g (x : Fin (k+1) → ℂ) := x ∘ Fin.succ
  have hg : Measurable g := Measurable.of_eval (fun i ↦ measurable_pi_apply i.succ)
  let d (x : Fin (k+1) → ℂ) := ENNReal.ofReal (finiteGinibreDensity N x)
  let e (x : Fin k → ℂ) := ENNReal.ofReal (finiteGinibreDensity N x)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp (continuous_finiteGinibreDensity N (k+1)).measurable
  have he : Measurable e := ENNReal.measurable_ofReal.comp (continuous_finiteGinibreDensity N k).measurable
  let c := ((N-k : ℕ) : ℝ≥0∞)
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ x, f x ∂(volume.withDensity d).map g) = ∫⁻ x, f x ∂c • volume.withDensity e
  rw [lintegral_map hf hg,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ he hf]
  let h := f ∘ g
  have hh : Measurable h := hf.comp hg
  change (∫⁻ x, h x ∂volume.withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hh,
    ← (volume_preserving_finCons k).lintegral_comp (hd.mul hh)]
  let L (p : ℂ × (Fin k → ℂ)) := d (Fin.cons p.1 p.2) * f p.2
  have hL : Measurable L := (hd.comp (volume_preserving_finCons k).measurable).mul (hf.comp measurable_snd)
  have hEq (p : ℂ × (Fin k → ℂ)) : (d*h) (Fin.cons p.1 p.2) = L p := by
    have hh : g (Fin.cons p.1 p.2) = p.2 := by funext j; rfl
    change d (Fin.cons p.1 p.2) * f (g (Fin.cons p.1 p.2)) = _
    rw [hh]
  simp_rw [hEq]
  change (∫⁻ p, L p ∂(volume : Measure ℂ).prod volume) = _
  rw [lintegral_prod_symm _ hL.aemeasurable, ← lintegral_const_mul' c _ (ENNReal.natCast_ne_top _)]
  apply lintegral_congr
  intro x
  exact finiteGinibreTail_integrand N k hk x (f x)

end NHBandPoisson
