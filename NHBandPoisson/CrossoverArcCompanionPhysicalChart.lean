module

public import NHBandPoisson.CrossoverArcCompanionMarginalMass
public import NHBandPoisson.CrossoverArcCompanionReferenceBackground

/-! With microscopic area normalization, the actual spatial Schur density
equals the principal angular marginal divided by π. The real positive part
is taken only after summing the winding integrals at each amplitude. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "J" => Fin (l+1)

theorem lintegral_crossoverArcFreeCompanionIntegrand_eq_marginalMass (hl : 3≤l+1)
    (k : ℕ) (a g : J→ℂ) (w gauge : ℂ) {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (hTop : ∀ (D : Finset J) (m : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v) ≠ ⊤) :
    (∫⁻ x,crossoverArcFreeCompanionIntegrand k a g w gauge x) =
      ENNReal.ofReal (((2*Real.pi)⁻¹)^l*crossoverRankOnePhysicalNormalization l k 0*
        crossoverArcCompanionMarginalMass k a g w gauge crossoverPinnedRankOnePrincipalChart) := by
  let τ := ((2*Real.pi)⁻¹)^l
  let C := crossoverRankOnePhysicalNormalization l k 0
  let A := crossoverArcCompanionAngularMarginal k a g w gauge crossoverPinnedRankOnePrincipalChart
  have hI : Integrable (fun x ↦ max (A x).re 0) volume :=
    integrable_crossoverArcCompanionMarginal_positivePart hl k a g w gauge hρ hπ hTop (Or.inl rfl)
  have hτ : 0≤τ := by unfold τ; positivity
  have hX (x) : crossoverArcFreeCompanionIntegrand k a g w gauge x=ENNReal.ofReal (τ*max (A x).re 0) := by
    rw [crossoverArcFreeCompanionIntegrand_eq_angularMarginal (by omega)]
    change ENNReal.ofReal (τ*(A x).re)=_
    rw [ENNReal.ofReal_mul hτ,ENNReal.ofReal_mul hτ,ENNReal.ofReal_max]
    simp
  simp_rw [hX]
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul τ)
    (ae_of_all _ fun _ ↦ mul_nonneg hτ (le_max_right _ _)),integral_const_mul]
  have hC : 0<C := crossoverRankOnePhysicalNormalization_pos (δ:=1) zero_lt_one le_rfl l k 0 (by norm_num)
  congr 1
  change τ*_ = τ*C*(_/C)
  field_simp
  rfl

theorem crossoverRingArcSpatialCompanionDensity_eq_marginalMass (hl : 3≤l+1)
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (A : Finset J) (hA : A.Nonempty)
    (a : J→ℂ) (σ z w : ℂ) (b : ℂ→ℂ) (hσ : (k+1:ℝ)*(l+1:ℝ)*‖σ‖^2=1)
    {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi) :
    let β (i : J) := crossoverRingArcSpatialSite (k:=k) A a σ z (i,0)
    let g (i : J) := if i∈A then (1:ℂ) else 0
    let gauge := -w*conj (b z)
    (∀ (D : Finset J) (j : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k β g (σ*w) gauge j v) ≠ ⊤) →
    crossoverRingArcSpatialCompanionDensity h hm A a σ z w b =
      ENNReal.ofReal (Real.pi⁻¹*crossoverArcCompanionMarginalMass k β g (σ*w) gauge crossoverPinnedRankOnePrincipalChart) := by
  intro β g gauge hTop
  let τ := ((2*Real.pi)⁻¹)^l
  let C := crossoverRankOnePhysicalNormalization l k 0
  let F := schurFlagReferenceVolumeFactor (1+m) 1
  let S := crossoverRankOneSchurConstraintConstant k l 0
  let M := crossoverArcCompanionMarginalMass k β g (σ*w) gauge crossoverPinnedRankOnePrincipalChart
  have hS : S≠⊤ := by
    unfold S crossoverRankOneSchurConstraintConstant
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp [Nat.factorial_ne_zero])) (by simp)) ENNReal.ofReal_ne_top
  have hF : 0≤F := by unfold F schurFlagReferenceVolumeFactor; positivity
  have hmN : 1+m=(k+1)*(l+1) := by rw [hm,← h,Nat.add_comm 1 k,Nat.mul_comm]
  have hPref : ‖σ‖^2*(F*(τ*S.toReal*C))=Real.pi⁻¹ := by
    unfold F
    rw [hmN]
    exact crossoverArcCenteredCompanionPrefactor_eq_pi_inv l k σ hσ
  rw [← crossoverRingArcSpatialCompanionDensity_eq_freePinnedIntegral hl h hm A hA a σ z w b]
  change ENNReal.ofReal (‖σ‖^2)*ENNReal.ofReal F*S*(∫⁻ x,crossoverArcFreeCompanionIntegrand k β g (σ*w) gauge x)=_
  rw [lintegral_crossoverArcFreeCompanionIntegrand_eq_marginalMass hl k β g (σ*w) gauge hρ hπ hTop]
  change ENNReal.ofReal (‖σ‖^2)*ENNReal.ofReal F*S*ENNReal.ofReal (τ*C*M)=_
  calc
    _ = ENNReal.ofReal (‖σ‖^2*F*S.toReal*(τ*C*M)) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hS]
      rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hF),
        ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((‖σ‖^2*(F*(τ*S.toReal*C)))*M) := by congr 1; ring
    _ = _ := by rw [hPref]

theorem abs_pi_mul_crossoverRingArcSpatialCompanionDensity_sub_regular_le (hl : 3≤l+1)
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (A : Finset J) (hA : A.Nonempty)
    (a : J→ℂ) (σ z w : ℂ) (b : ℂ→ℂ) (hσ : (k+1:ℝ)*(l+1:ℝ)*‖σ‖^2=1)
    {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi) :
    let β (i : J) := crossoverRingArcSpatialSite (k:=k) A a σ z (i,0)
    let g (i : J) := if i∈A then (1:ℂ) else 0
    let gauge := -w*conj (b z)
    (∀ (D : Finset J) (j : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k β g (σ*w) gauge j v) ≠ ⊤) →
    |Real.pi*(crossoverRingArcSpatialCompanionDensity h hm A a σ z w b).toReal-
      crossoverArcCompanionMarginalMass k β g (σ*w) gauge (fun j ↦ crossoverPinnedRankOneRegularChart j ρ)| ≤
      (2/3)*crossoverArcCompanionDefectSum l k β g (σ*w) gauge ε := by
  intro β g gauge hTop
  have hEq := crossoverRingArcSpatialCompanionDensity_eq_marginalMass hl h hm A hA a σ z w b hσ hρ hπ hTop
  have hC := crossoverRankOnePhysicalNormalization_pos (δ:=1) zero_lt_one le_rfl l k 0 (by norm_num)
  have hM : 0≤crossoverArcCompanionMarginalMass k β g (σ*w) gauge crossoverPinnedRankOnePrincipalChart :=
    div_nonneg (integral_nonneg fun _ ↦ le_max_right _ _) hC.le
  rw [hEq,ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hM),← mul_assoc,
    mul_inv_cancel₀ Real.pi_ne_zero,one_mul]
  exact abs_crossoverArcCompanionMarginalMass_sub_regular_le hl k β g (σ*w) gauge hρ hπ hTop

end NHBandPoisson
