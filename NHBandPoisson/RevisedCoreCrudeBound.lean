module

public import NHBandPoisson.RevisedCoreCrudeColumn

/-! A polynomial bound for the response map in §6.2. All probabilistic
input here is confined to support and nonsingularity of the two systems.
The bounds on entries and on the ordinary resolvent are deterministic. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCoreHS_entry_bound (hW : 1 ≤ W) (hn : n ≤ W^2) (k : Fin n)
    (A : Matrix (RevisedCoreIndex W k) (Site W 2) ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i j, ‖A i j‖ ≤ a) :
    revisedCoreHS W A ≤ 2*(W:ℝ)^2*a := by
  have hC : (Fintype.card (RevisedCoreIndex W k) : ℝ) ≤ (W:ℝ)^3 := by
    have h : Fintype.card (RevisedCoreIndex W k) ≤ Fintype.card (Site W n) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h' : Fintype.card (Site W n) ≤ W^3 := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,show W^3=W^2*W by ring]
      exact Nat.mul_le_mul_right _ hn
    exact_mod_cast h.trans h'
  have hS : matrixSquareMass A ≤ (2*(W:ℝ)^2*a)^2 := by
    calc
      _ ≤ ∑ _j : Site W 2, ∑ _i : RevisedCoreIndex W k, a^2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hA i j) _
      _ = 2*(W:ℝ)*((Fintype.card (RevisedCoreIndex W k):ℝ)*a^2) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
          Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
      _ ≤ 2*(W:ℝ)*((W:ℝ)^3*a^2) := by gcongr
      _ ≤ _ := by nlinarith only [show 0≤(W:ℝ)^4*a^2 by positivity]
  have hw : 1 ≤ Real.sqrt W := Real.one_le_sqrt.mpr (by exact_mod_cast hW)
  exact (div_le_self (Real.sqrt_nonneg _) hw).trans (Real.sqrt_le_iff.mpr ⟨by positivity,hS⟩)

/-- Deterministic form, before discarding the singular matrices. -/
theorem revisedCoreEndMap_crude (hW : 4 ≤ W) (hn : 2 ≤ n) (hn' : n ≤ W^2)
    (k : Fin n) (w : ℂ) (hw : ‖w‖^2 ≤ 1) (b : Fin 2) (X : BandMatrix W n)
    (hSup : openPathSupportedMatrix X) (hX : (shiftedBandMatrix X w).det ≠ 0)
    (hD : (revisedCoreDirichlet w X).det ≠ 0)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 0 ≤ s) (hBound : ∀ i j : Site W n, ‖X i j‖ ≤ t)
    (hR : ∀ i : Site W n, revisedCoreEnd i.1 → ∀ j : RevisedCoreIndex W k,
      ‖(shiftedBandMatrix X w)⁻¹ j.val i‖ ≤ s) :
    revisedCoreHS W (revisedCoreEndMap hn k w b X) ≤ (W:ℝ)^9*t*s := by
  have hw₄ : (4:ℝ) ≤ W := by exact_mod_cast hW
  have hP : (16:ℝ) ≤ (W:ℝ)^5 := by
    have h : (16:ℝ) ≤ (W:ℝ)^2 := by nlinarith only [hw₄,sq_nonneg ((W:ℝ)-4)]
    exact h.trans (pow_le_pow_right₀ (by linarith : (1:ℝ)≤W) (by norm_num))
  have ht₀ := zero_le_one.trans ht
  refine (revisedCoreHS_entry_bound (by omega) hn' k _ (by positivity)
    (revisedCoreEndMap_entry_crude hn k w hw b X hSup hX hD ht hs hBound hR)).trans ?_
  calc
    _ = 16*(W:ℝ)^4*t*s := by ring
    _ ≤ (W:ℝ)^5*(W:ℝ)^4*t*s := by gcongr
    _ = _ := by ring

/-- One full-measure set works simultaneously for all cutoffs t and s. -/
theorem ae_revisedCoreEndMap_crude (hW : 4 ≤ W) (hn : 2 ≤ n) (hn' : n ≤ W^2)
    (k : Fin n) (w : ℂ) (hw : ‖w‖^2 ≤ 1) (b : Fin 2) :
    ∀ᵐ X ∂openMatrixLaw W n, ∀ t s : ℝ, 1 ≤ t → 0 ≤ s →
      (∀ i j : Site W n, ‖X i j‖ ≤ t) →
      (∀ i : Site W n, revisedCoreEnd i.1 → ∀ j : RevisedCoreIndex W k,
        ‖(shiftedBandMatrix X w)⁻¹ j.val i‖ ≤ s) →
      revisedCoreHS W (revisedCoreEndMap hn k w b X) ≤ (W:ℝ)^9*t*s := by
  have hW₀ : 0<W := by omega
  filter_upwards [ae_openMatrixLaw_supported W n,ae_open_shiftedBandMatrix_det_ne_zero hW₀ w,
    ae_revisedCoreDirichlet_det hW₀ w] with X hSup hX hD t s ht hs hBound hR
  exact revisedCoreEndMap_crude hW hn hn' k w hw b X hSup hX hD ht hs hBound hR

end NHBandPoisson
