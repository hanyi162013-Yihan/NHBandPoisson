module

public import NHBandPoisson.CrossoverRankOneMixedPhysicalFreeIntegral
public import NHBandPoisson.CrossoverRankOneMixedRegularWindingBound
public import NHBandPoisson.CrossoverRankOneAdmissibleWindings
public import NHBandPoisson.CrossoverGaussianWindingSum

/-! The summable winding bound controls the full regular integral in
the physical coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace NHBandPoisson

/-- The absolute flat factor and the two tangent Gaussian volumes in
the pin and test integral. The common radial factor uses the test energy. -/
def crossoverRankOneMixedPhysicalScale (l k : ℕ) (a z : ℂ) : ℝ :=
  let W := (k+1:ℝ)
  ((l+1:ℕ):ℝ)^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*
    (crossoverRadialGammaConstant k W (‖z‖^2))^(l+1)*
    (ginibreScalarTangentPartition l (‖a‖^2) W).toReal*
    (ginibreScalarTangentPartition l (‖z‖^2) W).toReal

set_option maxHeartbeats 2500000 in
theorem exists_sum_norm_integral_crossoverRankOnePhysicalMixedRegular_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ ρ₀ d₀ r A B C : ℝ, 0<ρ₀ ∧ 0<d₀ ∧ 0<r ∧ r<1 ∧ 0<A ∧ 0<B ∧ 0<C ∧
      ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ((l+1:ℕ):ℝ)/((k+1:ℕ):ℝ)≤T →
      ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 → |‖z‖^2-‖a‖^2|≤d₀ →
      ∀ ρ : ℝ, 0<ρ → ρ≤ρ₀ →
      let V := (Fin l→ℝ) × (Fin l→ℝ)
      let X := Fin 1 × Fin 1
      let K := X × Fin l
      ∀ Q : ℤ→V→Matrix (K⊕X) K ℂ,
      (∀ m v, Matrix.fromCols (Q m v) (ginibreCycleFrameAdjoint l
        (crossoverRankOnePhysicalFrame (crossoverRankOneFreeArray v.1))*
          ginibreCycleNormalColumns l)∈Matrix.unitaryGroup (K⊕X) ℂ) →
      (∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
        ‖∫ v : V,crossoverRankOnePhysicalMixedFreeDeterminant ρ k a z m (Q m v) v
          ∂(volume : Measure (Fin l→ℝ)).prod (volume : Measure (Fin l→ℝ))‖)≤
        crossoverRankOneMixedPhysicalScale l k a z*
          (A*Real.exp (C*((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+r^(k+1))+B*((l+1:ℕ):ℝ)*‖z-a‖)) := by
  obtain ⟨ρ₀,d₀,r,A,B,C,hρ₀,hd₀,hr,hr',hA,hB,hC,N,H⟩ :=
    exists_integral_norm_crossoverRankOneMixedRegular_winding_le hδ hδ₁ hT
  let g := crossoverGaussianWindingWeight (3*T/δ)
  have hSum : Summable g := summable_crossoverGaussianWindingWeight (by positivity)
  have hg (m : ℤ) : 0≤g m := by unfold g crossoverGaussianWindingWeight; positivity
  have hG : 0<(∑' m,g m) := hSum.tsum_pos hg (0:ℤ) (by unfold g crossoverGaussianWindingWeight; positivity)
  refine ⟨ρ₀,d₀,r,A*(∑' m,g m),B,C,hρ₀,hd₀,hr,hr',mul_pos hA hG,hB,hC,N,?_⟩
  intro k hk l hl hTlk a z ha hz hGap ρ hρ hCut V X K Q hQ
  let L := ((l+1:ℕ):ℝ)
  let W := ((k+1:ℕ):ℝ)
  let μ := (volume : Measure (Fin l→ℝ)).prod (volume : Measure (Fin l→ℝ))
  let ν := crossoverGaussianBlockLaw (l+1)
  let E := C*L*(|‖z‖^2-‖a‖^2|+r^(k+1))+B*L*‖z-a‖
  let a₀ := crossoverRankOneMixedPhysicalScale l k a z
  have ha₀ : 0≤a₀ := by unfold a₀ crossoverRankOneMixedPhysicalScale crossoverRadialGammaConstant; positivity
  let F (m : ℤ) (v : (Fin (l+1)→ℝ)×(Fin (l+1)→ℝ)) :=
    (crossoverRankOneMixedReferencePolynomial ρ k a z m v).eval 1*
      crossoverRankOneRegularRadialRatio k (‖z‖^2) (crossoverRankOneMixedReferenceAngular k z m v)
  let h (m : ℤ) := crossoverRankOneReferenceWindingWeight (‖z‖^2) W (l+1) m
  have hPoint (m : ℤ) : ‖∫ v : V,crossoverRankOnePhysicalMixedFreeDeterminant ρ k a z m (Q m v) v ∂μ‖≤
      a₀*((A*Real.exp E)*g m) := by
    obtain ⟨_,hBd⟩ := H k hk l hl hTlk a z ha hz hGap m ρ hρ hCut
    have hExact := integral_crossoverRankOnePhysicalMixedFreeDeterminant_eq_reference
      hδ hδ₁ hl ρ k a z ha hz m (Q m) (hQ m)
    dsimp only at hExact
    rw [hExact]
    have hh : 0≤h m := Real.exp_nonneg _
    have hγ : 0≤crossoverRadialGammaConstant k (k+1:ℝ) (‖z‖^2) := by
      unfold crossoverRadialGammaConstant
      positivity
    simp only [crossoverRankOneRadialCommonFactor_eq_gamma,norm_mul,norm_pow,
      Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hγ,
      Real.norm_of_nonneg ENNReal.toReal_nonneg,
      norm_crossoverNormalBorderSign,mul_one]
    change _≤a₀*((A*Real.exp E)*g m)
    calc
      _ = a₀*(h m*‖∫ v,F m v ∂ν.prod ν‖) := by
        unfold a₀ crossoverRankOneMixedPhysicalScale h W F ν
        rw [show ((k+1:ℕ):ℝ)=(k+1:ℝ) by push_cast; rfl]
        simp only [crossoverRankOneReferenceWindingWeight,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
        ring
      _ ≤ a₀*(h m*(∫ v,‖F m v‖ ∂ν.prod ν)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hh) ha₀
      _ ≤ _ := mul_le_mul_of_nonneg_left hBd ha₀
  calc
    _ ≤ ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),a₀*((A*Real.exp E)*g m) :=
      Finset.sum_le_sum fun m _ ↦ hPoint m
    _ = a₀*((A*Real.exp E)*∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),g m) := by
      rw [Finset.mul_sum,Finset.mul_sum]
    _ ≤ a₀*((A*Real.exp E)*(∑' m,g m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hSum.sum_le_tsum _ fun m _ ↦ hg m) (by positivity)) ha₀
    _ = _ := by ring

end NHBandPoisson
