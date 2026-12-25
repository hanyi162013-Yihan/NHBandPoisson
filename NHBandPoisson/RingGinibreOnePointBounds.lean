module

public import NHBandPoisson.RingGinibreMicroscopicLimit

/-! The one-point estimate gives a uniform positive denominator for
the wide-band rank-one Palm law. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem exists_ringGinibreOnePoint_bounds {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ (η : ℝ) (W₀ : ℕ),0<η ∧ ∀ {W L : ℕ},3≤L → W₀≤W → 0<W → (L:ℝ)/W≤η →
      ∀ a∈bulk δ, Real.pi⁻¹/2≤ringGinibreSchurDensity W L 1 a 0 ∧
        ringGinibreSchurDensity W L 1 a 0≤3*Real.pi⁻¹/2 := by
  obtain ⟨C,η,W₀,hC,hη,H⟩ := exists_ringGinibreOnePoint_error_le hδ hδ'
  let t := Real.pi⁻¹/(2*C)
  have hπ : 0<Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  have ht : 0<t := by unfold t; positivity
  refine ⟨min η (t^2),W₀,lt_min hη (by positivity),?_⟩
  intro W L hL hWide hW hRatio a ha
  have h₁ := H hL hWide (hRatio.trans (min_le_left _ _)) a ha
  rw [ginibreCorrelationErrorScale_eq_sqrt_ratio hW] at h₁
  have h₂ : Real.sqrt ((L:ℝ)/W)≤t := by
    exact (Real.sqrt_le_sqrt (hRatio.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq ht.le)
  have h₃ : C*t=Real.pi⁻¹/2 := by
    unfold t
    field_simp
  have h := le_trans h₁ ((mul_le_mul_of_nonneg_left h₂ hC.le).trans_eq h₃)
  rw [abs_le] at h
  constructor <;> linarith only [h.1,h.2]

end NHBandPoisson
