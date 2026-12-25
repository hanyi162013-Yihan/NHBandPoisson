module

public import NHBandPoisson.GinibreRetainedMicroscopicParameters

/-! The absolute exclusion estimates can use a common bulk radius for
the entire microscopic spectral window. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem exists_ginibreMicroscopicBulkRadius {δ V : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) :
    ∃ W₀ : ℕ, ∀ {L W : ℕ},1≤L → W₀≤W → 0<W →
    ∀ a : ℂ,δ≤1-‖a‖^2 → ∀ u : Fin k→ℂ,‖u‖≤V →
      let ρ := V/Real.sqrt ((W:ℝ)*L)
      let e := ‖a‖+ρ
      let z (i : Fin k) := crossoverMicroscopicTestPoint L W a (u i)
      ‖a‖≤1 ∧ 0≤e ∧ e^2≤1-δ/2 ∧ (∀ i,‖z i‖≤e) ∧ ∀ i,‖z i-a‖≤ρ := by
  let d := Real.sqrt (1-δ/2)-Real.sqrt (1-δ)
  have hd : 0<d := sub_pos.mpr (Real.sqrt_lt_sqrt (sub_nonneg.mpr hδ') (by linarith only [hδ]))
  obtain ⟨W₀,H⟩ := exists_ginibreRetainedMicroscopicParameters hδ hd hV k
  refine ⟨W₀,?_⟩
  intro L W hL hWide hW a ha u hu ρ e z
  obtain ⟨hρ,hρd,_,hOff,_,_,_,_,_⟩ := H hL hWide hW a ha u hu
  have hρ' : ρ=(Real.sqrt ((L:ℝ)*W))⁻¹*V := by unfold ρ; rw [mul_comm (W:ℝ),div_eq_inv_mul]
  rw [← hρ'] at hρ hρd hOff
  have ha' : ‖a‖≤Real.sqrt (1-δ) := Real.le_sqrt_of_sq_le (by linarith only [ha])
  have ha₁ : ‖a‖≤1 := ha'.trans ((Real.sqrt_le_sqrt (by linarith only [hδ])).trans_eq Real.sqrt_one)
  have he : 0≤e := add_nonneg (norm_nonneg _) hρ
  refine ⟨ha₁,he,?_,?_,hOff⟩
  · have h : e≤Real.sqrt (1-δ/2) := (add_le_add ha' hρd).trans_eq (by unfold d; ring)
    exact (pow_le_pow_left₀ he h 2).trans_eq (Real.sq_sqrt (by linarith only [hδ']))
  · intro i
    calc
      ‖z i‖ = ‖a+(z i-a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖+‖z i-a‖ := norm_add_le _ _
      _ ≤ e := add_le_add le_rfl (hOff i)

end NHBandPoisson
