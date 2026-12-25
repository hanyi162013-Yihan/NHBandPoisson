module

public import NHBandPoisson.BandPairConstraintChart
public import NHBandPoisson.PairGaussianTranslation

/-! Common shifts of the two eigenvalues act by translation of the free
coordinates of each two-line chart. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

theorem bandPairChartMatrix_translate (q : BandPairPivots G W)
    {v w : BandVector W ℓ} (h : (v,w)∈bandPairChartDomain q) (s t ζ : ℂ)
    (b : BandPairFreeRows q) {P : BandMatrix W ℓ}
    (hP : ∀ i j, ¬G.adjacent i.1 j.1 → P i j=0)
    (hv : P *ᵥ v=v) (hw : P *ᵥ w=w) :
    bandPairChartMatrix q v w (s+ζ) (t+ζ) (b+ζ • bandPairChartFreeRows q P)=
      bandPairChartMatrix q v w s t b+ζ • P := by
  let A := bandPairChartMatrix q v w s t b
  let F := bandPairChartFreeRows q
  have hSupp : ∀ i j, ¬G.adjacent i.1 j.1 → (A+ζ • P) i j=0 := by
    intro i j hij
    have hA : A i j=0 := bandPairChartMatrix_supported q v w s t b i j hij
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hP i j hij,hA,mul_zero,add_zero]
  obtain ⟨h₁,h₂⟩ := bandPairChartMatrix_eigenlines q v w s t b h
  have hFree : F (A+ζ • P)=b+ζ • F P := by
    have hAdd : F (A+ζ • P)=F A+ζ • F P := by rfl
    rw [hAdd]
    exact congrArg (fun x ↦ x+ζ • F P) (bandPairChartFreeRows_comp_chartMatrix q v w s t b)
  rw [← hFree]
  exact bandPairChartMatrix_recovers q h hSupp
    (supportedTranslation_moves_eigenvalue A P v s ζ h₁ hv)
    (supportedTranslation_moves_eigenvalue A P w t ζ h₂ hw)

theorem exists_bandPairChartMatrix_translate_gaussianCost (q : BandPairPivots G W)
    {v w : BandVector W ℓ} (h : (v,w)∈bandPairChartDomain q) :
    ∃ P : BandMatrix W ℓ, (∀ i j, ¬G.adjacent i.1 j.1 → P i j=0) ∧
      3*(W:ℝ)*gaussianBandFrobeniusSq P≤6*((W*ℓ:ℕ):ℝ) ∧
      ∀ (s t ζ : ℂ) (b : BandPairFreeRows q),
        bandPairChartMatrix q v w (s+ζ) (t+ζ) (b+ζ • bandPairChartFreeRows q P)=
          bandPairChartMatrix q v w s t b+ζ • P := by
  obtain ⟨P,hP,hv,hw,hNorm⟩ := exists_supportedPairTranslation_gaussianCost
    G.adjacent G.diagonal v w
  exact ⟨P,hP,hNorm,fun s t ζ b ↦ bandPairChartMatrix_translate q h s t ζ b hP hv hw⟩

end NHBandPoisson
