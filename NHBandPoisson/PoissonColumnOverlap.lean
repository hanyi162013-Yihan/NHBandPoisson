module

public import NHBandPoisson.PoissonColumnOverlapPointwise

/-! Proposition 6.1. The total inverse mark is integrated against the
actual row-averaged spectral slice at every prescribed point of the bulk.
We state both minimum lengths in sites, with n blocks and m = W n. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem poissonColumn_ring_length (hW : 0<W) {B C : ℝ}
    (hB : 0≤B) (hBC : B≤C) (hC : 6/Real.log 2 ≤ C)
    (hl : C*(W:ℝ)^2 * Real.log (2*W) ≤ ((W*n:ℕ):ℝ)) :
    6≤n ∧ B*(W:ℝ)*Real.log (2*W) ≤ (n:ℝ) := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hw' : (0:ℝ)<W := zero_lt_one.trans_le hw
  have hL : Real.log 2 ≤ Real.log (2*W) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hL₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀ : 0 ≤ C := hB.trans hBC
  have h : C*(W:ℝ)*Real.log (2*W) ≤ (n:ℝ) := by
    rw [← mul_le_mul_iff_right₀ hw']
    push_cast at hl
    exact le_trans (by ring_nf; exact le_rfl) hl
  constructor
  · have h6 : (6:ℝ) ≤ C*Real.log 2 := (div_le_iff₀ hL₀).mp hC
    have h6' := h6.trans ((mul_le_mul (le_mul_of_one_le_right hC₀ hw) hL hL₀.le
      (by positivity)).trans h)
    exact_mod_cast h6'
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hw'.le)
      (hL₀.le.trans hL)).trans h

/-- The inverse-mark estimate also holds for the reference rings. -/
theorem poisson_column_overlap_bounds {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∃ R : ℕ, 0<R ∧
      (∀ W n : ℕ, 0<W → R*W ≤ W*n → ∀ z∈bulk (δ/2),
        (∫⁻ X, ((boxTotalSpectralMark OpenAdjacent X z)⁻¹)^2
          ∂boxSigma (probeOpenSupport W n) z) ≤ ENNReal.ofReal C ∧
        finiteOpenDensity W n z ≤ ENNReal.ofReal C) ∧
      (∀ W n : ℕ, 0<W → C*(W:ℝ)^2 * Real.log (2*W) ≤ ((W*n:ℕ):ℝ) →
        ∀ z∈bulk (δ/2),
        (∫⁻ X : BandMatrix W n, ((boxTotalSpectralMark Adjacent X z)⁻¹)^2
          ∂boxSigma (fun p ↦ Adjacent p.1.1 p.2.1) z) ≤ ENNReal.ofReal C ∧
        finiteRingDensity W n z ≤ ENNReal.ofReal C) := by
  obtain ⟨D,hD,B,hB,R,hR,ho,hr⟩ := exists_secondInverseMarkBounds
    (by positivity : 0<δ/4) (by linarith)
  let C := max (max D (Real.sqrt (D/Real.pi))) (max B (6/Real.log 2))
  have hD' : D ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hS : Real.sqrt (D/Real.pi) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hB' : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h6 : 6/Real.log 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hδ₁ : δ/4<δ/2 := by linarith
  refine ⟨C,(div_pos (by norm_num : (0:ℝ)<6)
    (Real.log_pos (by norm_num : (1:ℝ)<2))).trans_le h6,R,hR,?_,?_⟩
  · intro W n hw hn z hz
    have hrn : R≤n := (Nat.mul_le_mul_left_iff hw).mp (by rwa [mul_comm W R])
    have h := ho W n hw hrn
    have hn' := hR.trans_le hrn
    exact ⟨(boxSigma_inverse_power_le_of_ae OpenAdjacent hw hn' (fun _ ↦ Or.inl rfl)
      2 hδ₁ h z hz).trans (ENNReal.ofReal_le_ofReal hD'),
      (finiteOpenDensity_le_of_inverseMoment hδ₁ hD hw hn' h z hz).trans
        (ENNReal.ofReal_le_ofReal hS)⟩
  · intro W n hw hl z hz
    obtain ⟨hn,hscale⟩ := poissonColumn_ring_length hw hB hB' h6 hl
    have h := hr W n hw hn hscale
    exact ⟨(boxSigma_inverse_power_le_of_ae Adjacent hw (by omega) (fun _ ↦ Or.inl rfl)
      2 hδ₁ h z hz).trans (ENNReal.ofReal_le_ofReal hD'),
      (finiteRingDensity_le_of_inverseMoment hδ₁ hD hw (by omega) h z hz).trans
        (ENNReal.ofReal_le_ofReal hS)⟩

/-- Proposition 6.1, including the density on rings with at least C W² log(2W) sites. -/
theorem poisson_proposition_6_1 {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∃ R : ℕ, 0<R ∧
      (∀ W n : ℕ, 0<W → R*W ≤ W*n → ∀ z∈bulk (δ/2),
        (∫⁻ X, ((boxTotalSpectralMark OpenAdjacent X z)⁻¹)^2
          ∂boxSigma (probeOpenSupport W n) z) ≤ ENNReal.ofReal C ∧
        finiteOpenDensity W n z ≤ ENNReal.ofReal C) ∧
      (∀ W n : ℕ, 0<W → C*(W:ℝ)^2 * Real.log (2*W) ≤ ((W*n:ℕ):ℝ) →
        ∀ z∈bulk (δ/2), finiteRingDensity W n z ≤ ENNReal.ofReal C) := by
  obtain ⟨C,hC,R,hR,ho,hr⟩ := poisson_column_overlap_bounds hδ hδ'
  exact ⟨C,hC,R,hR,ho,fun W n hw hn z hz ↦ (hr W n hw hn z hz).2⟩

end NHBandPoisson
