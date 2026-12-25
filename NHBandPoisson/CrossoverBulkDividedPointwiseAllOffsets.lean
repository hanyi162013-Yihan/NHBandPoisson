module

public import NHBandPoisson.CrossoverBulkDividedLimit
public import NHBandPoisson.CrossoverBulkMovingOffsetRecentering
public import NHBandPoisson.CrossoverCenterCanonicalInvariance

/-! Absorbing the mean of a fixed microscopic configuration into the
moving pin gives the pointwise limit at arbitrary offsets. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "S" => FlagLowerEntry (k+1)→ℂ
local notation "CompactPath" => C(unitInterval,EuclideanSpace ℂ (F×F))
local notation "PositivePath" => (C(unitInterval,F→ℝ)×C(unitInterval,F→F→ℂ))
local notation "P[" l "]" => G×((J[l]→M)×(Y[l]×(Fin l→HermitianMatrixCoordinates (k+1))))

set_option maxHeartbeats 7200000 in
theorem exists_tendsto_crossoverBulkDivided_pointwise_all_offsets
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (d : F→ℂ) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    ∃ v : ℂ,v≠0 ∧ ∀ (m : ℕ→ℕ)
      (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
      (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
      let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d i)
      Tendsto (fun n ↦ ((schurFlagFiniteDividedDensity (e n) (i₀ n) (z n)).toReal:ℂ)/
        (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop
        (𝓝 (v*crossoverCenterCanonicalLimit k hτ₀ d)) := by
  intro l W p q τ₀ hτ₀
  let x (i : F) := d i-crossoverMicroscopicOffsetMean d
  let B (n : ℕ) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (crossoverMicroscopicOffsetMean d)
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr)
  obtain ⟨hB,hBbulk,_,_,hX,hEq⟩ := tendsto_crossoverBulkMovingOffset_recenter k hδ
    (fun n ↦ (l n+1:ℝ)) (fun n ↦ (W n:ℝ))
    (fun n ↦ le_add_of_nonneg_left (Nat.cast_nonneg (l n))) hWide a a₀ ha hA
    (fun _ ↦ d) d tendsto_const_nhds
  let b n := if δ/2≤1-‖B n‖^2 then B n else 0
  have hb : b=ᶠ[atTop] B := hBbulk.mono fun n hn ↦ by
    change δ/2≤1-‖B n‖^2 at hn
    simp only [b,ite_eq_left hn]
  have hb₀ : Tendsto b atTop (𝓝 a₀) := hB.congr' hb.symm
  have hbBulk : ∀ n,δ/2≤1-‖b n‖^2 := by
    intro n
    unfold b
    split_ifs with h
    · exact h
    · simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
      linarith only [hδ₁]
  obtain ⟨v,hv,H⟩ := exists_tendsto_crossoverBulkDivided_canonical_pointwise
    (half_pos hδ) (by linarith only [hδ₁]) hτ b a₀ hb₀ (by linarith only [hδ,hA]) hbBulk
    r L hr hL hSize hRank hRatio x hX
  refine ⟨v,hv,?_⟩
  intro m e i₀ z
  have hInv : crossoverCenterCanonicalLimit k hτ₀ x=crossoverCenterCanonicalLimit k hτ₀ d := by
    obtain ⟨L₀,hL₀,hRatio₀⟩ := crossoverCenterCanonicalLimit_aspectSchedule k hτ₀
    have hReal := (crossoverCenterCanonicalLimit_convergence k L₀ id hL₀ tendsto_id hτ₀ hRatio₀).2.1
    rw [← hReal x,← hReal d]
    exact congrArg Complex.ofReal (by simpa only [x,sub_eq_add_neg] using
      crossoverCenterCanonicalLimit_translate k hτ₀ d (-crossoverMicroscopicOffsetMean d))
  have hT := H m e i₀
  dsimp only at hT
  rw [show crossoverCenterCanonicalLimit k _ x=crossoverCenterCanonicalLimit k hτ₀ d from hInv] at hT
  refine hT.congr' (hb.mono fun n hn ↦ ?_)
  have hz : (fun i ↦ crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (b n) (x i))=z n := by
    funext i
    rw [hn]
    exact (hEq n i).symm
  change ((schurFlagFiniteDividedDensity (e n) (i₀ n) _).toReal:ℂ)/_ = _
  rw [hz]

end NHBandPoisson
