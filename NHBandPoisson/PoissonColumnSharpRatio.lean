module

public import NHBandPoisson.PoissonRatioSharpLimit
public import NHBandPoisson.RevisedCoreBlockMean

/-! Sharp moments for the ratio of two norms in the actual inverse
column. The numerator is the target block and the denominator is the
source block. Their common deleted-row factor cancels almost surely. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped Topology

variable {W n : ℕ} {δ : ℝ}


theorem ae_poisson_inverse_column_ratio (z : ℂ) (i : Site W n) (j : Fin n) :
    ∀ᵐ X ∂openMatrixLaw W n, ∀ p : ℝ,
      revisedCoreBlockQuot i j (shiftedBandMatrix X z) ^ (2*p) =
        Real.exp (-p * openColumnLogRatio i j z X) := by
  have hW : 0 < W := Nat.zero_lt_of_lt i.2.isLt
  filter_upwards [ae_revisedCoreBlockQuot_ordinary hW z i j,
    ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero hW z i] with X he hX p
  rw [he]
  let v := pinnedRowCandidate X z i
  have hm (b : Fin n) : 0 < blockMass v b := blockMass_pos_of_coords_ne_zero hW _ hX b
  have hd := div_pos (hm j) (hm i.1)
  change Real.sqrt (blockMass v j / blockMass v i.1) ^ (2*p) =
    Real.exp (-p * Real.log (blockMass v i.1 / blockMass v j))
  rw [Real.rpow_mul (Real.sqrt_nonneg _),Real.rpow_two,Real.sq_sqrt hd.le,
    Real.rpow_def_of_pos hd,← inv_div,Real.log_inv]
  congr 1
  ring

/-- The two-sided bound includes negative powers, with positive
denominators almost surely. -/
theorem poisson_inverse_column_ratio_moments (hδ : 0 < δ) (hδ' : δ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ p : ℝ, |p| ≤ 1 →
    let τ := poissonColumnTime i j z
    let F := fun X ↦ revisedCoreBlockQuot i j (shiftedBandMatrix X z) ^ (2*p)
    let μ := openMatrixLaw W n
    Integrable F μ ∧
    Real.exp (τ * ((p^2-p)/2 - ε) - D) / 2 ≤ (∫ X, F X ∂μ) ∧
    (∫ X, F X ∂μ) ≤ 2 * Real.exp (τ * ((p^2-p)/2 + ε) + D) := by
  obtain ⟨D,hD,h⟩ := poisson_ratio_sharp_mgf hδ hδ' ε hε
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with W hW n hn hn' z hz i j p hp
  intro τ F μ
  have he : F =ᵐ[μ] fun X ↦ Real.exp (-p * openColumnLogRatio i j z X) :=
    (ae_poisson_inverse_column_ratio z i j).mono fun _ hx ↦ hx p
  have ha := hW n hn hn' z hz i j p hp
  rw [integral_congr_ae he]
  exact ⟨ha.1.congr he.symm,ha.2⟩

variable {α : Type*} {l : Filter α} {w m : α → ℕ}

/-- Uniform asymptotics for the moment curve of source-normalized
column norms. Put p=1/2 to obtain the ordinary first moment. -/
theorem poisson_inverse_column_ratio_uniform (hδ : 0 < δ) (hδ' : δ < 1)
    (i : ∀ k, Site (w k) (m k)) (j : ∀ k, Fin (m k))
    (hw : Tendsto w l atTop) (hm : ∀ᶠ k in l, 2 ≤ m k ∧ m k ≤ (w k)^2)
    (hd : Tendsto (fun k ↦ (openBlockDistance (i k).1 (j k):ℝ)/(w k)) l atTop) :
    TendstoUniformlyOn (fun k (v : ℂ × ℝ) ↦
      Real.log (∫ X, revisedCoreBlockQuot (i k) (j k) (shiftedBandMatrix X v.1) ^ (2*v.2)
        ∂openMatrixLaw (w k) (m k)) / poissonColumnTime (i k) (j k) v.1)
      (fun v ↦ (v.2^2-v.2)/2) l (bulk δ ×ˢ Icc (-1:ℝ) 1) := by
  have he k z p : Real.log (∫ X,
      revisedCoreBlockQuot (i k) (j k) (shiftedBandMatrix X z) ^ (2*p)
        ∂openMatrixLaw (w k) (m k)) = poissonColumnLogMGF (i k) (j k) z p := by
    exact congrArg Real.log (integral_congr_ae
      ((ae_poisson_inverse_column_ratio z (i k) (j k)).mono fun X hX ↦ hX p))
  simp_rw [he]
  exact poisson_ratio_log_mgf_uniform hδ hδ' i j hw hm hd

theorem poisson_inverse_column_ratio_mean (hδ : 0 < δ) (hδ' : δ < 1)
    (i : ∀ k, Site (w k) (m k)) (j : ∀ k, Fin (m k))
    (hw : Tendsto w l atTop) (hm : ∀ᶠ k in l, 2 ≤ m k ∧ m k ≤ (w k)^2)
    (hd : Tendsto (fun k ↦ (openBlockDistance (i k).1 (j k):ℝ)/(w k)) l atTop) :
    TendstoUniformlyOn (fun k z ↦
      Real.log (∫ X, revisedCoreBlockQuot (i k) (j k) (shiftedBandMatrix X z)
        ∂openMatrixLaw (w k) (m k)) / poissonColumnTime (i k) (j k) z)
      (fun _ ↦ -1/8) l (bulk δ) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (poisson_inverse_column_ratio_uniform hδ hδ' i j hw hm hd) ε hε] with k hk z hz
  have ht := hk (z,1/2) ⟨hz,by norm_num⟩
  simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,
    show (((1/2:ℝ)^2-1/2)/2) = -1/8 by norm_num,Real.rpow_one] using ht

end NHBandPoisson

