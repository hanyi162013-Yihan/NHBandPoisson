module

public import NHBandPoisson.GrowingDensityCoordinateIBP
public import NHBandPoisson.PathGibbsScore

/-! The open-path energy contributes the exact edge score to the
coordinate integration-by-parts identity. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem hasDerivAt_growingDensity_openPathPotential_slice {n : ℕ} (q : Fin (n+2) → ℝ)
    (j : Fin (n+1)) (y : Fin n→ℝ) (t : ℝ) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
    HasDerivAt (fun u ↦ openPathPotential q (e.symm (u,y))) (openPathEdgeScore q (e.symm (t,y)) j) t := by
  intro e
  have hEq (u : ℝ) : openPathCoordinateShift (e.symm (0,y)) j u=e.symm (u,y) := by
    ext k
    by_cases h : k=j
    · subst k
      simp only [openPathCoordinateShift_at,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_apply_same,zero_add]
    · obtain ⟨k',hk'⟩ := Fin.exists_succAbove_eq h
      rw [openPathCoordinateShift_off _ _ h,← hk']
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_apply_succAbove]
  have h := hasDerivAt_openPathPotential_coordinate q (e.symm (0,y)) j t
  simp_rw [hEq] at h
  exact h

theorem growingDensityPartialDeriv_openPathPotential_eq_score {n : ℕ} (q : Fin (n+2) → ℝ)
    (j : Fin (n+1)) (x : Fin (n+1)→ℝ) :
    growingDensityPartialDeriv j (openPathPotential q) x=openPathEdgeScore q x j := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
  have h := (hasDerivAt_growingDensity_openPathPotential_slice q j (e x).2 (e x).1).deriv
  change deriv (fun u ↦ openPathPotential q (e.symm (u,(e x).2))) (e x).1 = _
  rw [h,Prod.mk.eta,e.symm_apply_apply]

theorem abs_growingDensity_openPathEdgeScore_le {n : ℕ} {q : Fin (n+2) → ℝ}
    (hq : ∀ b, 0≤q b ∧ q b≤1) (j : Fin (n+1)) (x : Fin (n+1)→ℝ) :
    |openPathEdgeScore q x j|≤4 := by
  have hBond {p a b : ℝ} (hp : 0≤p ∧ p≤1) (ha : 0≤a) (hb : 0≤b) :
      |bondResponse p a b|≤2 := by
    let d := 1+a+b
    have hd : 0<d := by unfold d; linarith
    have hShare : a/d≤1 := (div_le_one hd).mpr (by unfold d; linarith)
    have hP : 3*p/d≤3 := (div_le_iff₀ hd).mpr (by unfold d; linarith [hp.2,ha,hb])
    have hP₀ : 0≤3*p/d := div_nonneg (mul_nonneg (by norm_num) hp.1) hd.le
    have hT : |1-3*p/d|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
    change |a/d*(1-3*p/d)|≤2
    rw [abs_mul,abs_of_nonneg (div_nonneg ha hd.le)]
    exact (mul_le_mul hShare hT (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hL : 0≤openPathLeftNeighborRatio x j := by unfold openPathLeftNeighborRatio; split <;> positivity
  have hR : 0≤openPathRightNeighborRatio x j := by unfold openPathRightNeighborRatio; split <;> positivity
  unfold openPathEdgeScore
  exact (abs_sub _ _).trans ((add_le_add
    (hBond (hq _) (Real.exp_nonneg _) hL) (hBond (hq _) (Real.exp_nonneg _) hR)).trans_eq (by norm_num))

/-- The clipped identity for the actual open-path energy. The hypotheses
concerning the remaining log prefactor are kept explicit. -/
theorem growingDensityOpenPath_clipped_coordinate_ibp
    {n : ℕ} (j k : Fin (n+1)) (W : ℝ) (q : Fin (n+2)→ℝ) (hq : ∀ b, 0≤q b ∧ q b≤1)
    (L : (Fin (n+1)→ℝ)→ℝ)
    {c : ℝ→ℝ} (hc : ContDiff ℝ 1 c) (hMeasL : Measurable L)
    (hDiffL : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ L (e.symm (u,y))) t)
    (hMeasDL : Measurable (growingDensityPartialDeriv j L))
    (hMass : Integrable (fun x ↦ Real.exp (L x-W*openPathPotential q x)))
    {B C A : ℝ} (hB : ∀ t, |c t|≤B) (hC : ∀ t, |deriv c t|≤C)
    (hA : ∀ x, |growingDensityPartialDeriv j L x|≤A) :
    let μ := growingDensityGibbsMeasure W (openPathPotential q) L
    W*(∫ x,c (x k)*openPathEdgeScore q x j ∂μ)=
      (if j=k then ∫ x,deriv c (x k) ∂μ else 0)+(∫ x,c (x k)*growingDensityPartialDeriv j L x ∂μ) := by
  classical
  have hMeasV : Measurable (growingDensityPartialDeriv j (openPathPotential q)) := by
    rw [show growingDensityPartialDeriv j (openPathPotential q)=(fun x ↦ openPathEdgeScore q x j) from
      funext (growingDensityPartialDeriv_openPathPotential_eq_score q j)]
    exact measurable_openPathEdgeScore q j
  have hBounds (x : Fin (n+1)→ℝ) : |growingDensityPartialDeriv j (openPathPotential q) x|≤max 4 A ∧
      |growingDensityPartialDeriv j L x|≤max 4 A := by
    rw [growingDensityPartialDeriv_openPathPotential_eq_score]
    exact ⟨(abs_growingDensity_openPathEdgeScore_le hq j x).trans (le_max_left _ _),
      (hA x).trans (le_max_right _ _)⟩
  have h := growingDensityGibbs_clipped_coordinate_ibp j k W (openPathPotential q) L hc
    (measurable_openPathPotential q) hMeasL
    (fun y t ↦ (hasDerivAt_growingDensity_openPathPotential_slice q j y t).differentiableAt)
    hDiffL hMeasV hMeasDL hMass hB hC hBounds
  simpa only [growingDensityPartialDeriv_openPathPotential_eq_score] using h

end NHBandPoisson
