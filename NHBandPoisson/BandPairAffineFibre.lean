module

public import NHBandPoisson.BandPairChartTranslation

/-! With both projective lines fixed, the matrix entries depend
linearly on the two eigenvalues and the free Gaussian coordinates. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

noncomputable def bandPairChartFibreLinear (q : BandPairPivots G W) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) : (ℂ × ℂ) × BandPairFreeRows q →ₗ[ℂ] BandMatrix W ℓ where
  toFun p := bandPairChartMatrix q v w p.1.1 p.1.2 p.2
  map_add' p t := by
    let A := bandPairChartMatrix q v w p.1.1 p.1.2 p.2
    let B := bandPairChartMatrix q v w t.1.1 t.1.2 t.2
    have hA := bandPairChartMatrix_eigenlines q v w p.1.1 p.1.2 p.2 h
    have hB := bandPairChartMatrix_eigenlines q v w t.1.1 t.1.2 t.2 h
    have hSupp (i j : Site W ℓ) (hN : ¬G.adjacent i.1 j.1) : (A+B) i j=0 := by
      have h₁ : A i j=0 := bandPairChartMatrix_supported q v w p.1.1 p.1.2 p.2 i j hN
      have h₂ : B i j=0 := bandPairChartMatrix_supported q v w t.1.1 t.1.2 t.2 i j hN
      simp only [Matrix.add_apply,h₁,h₂,add_zero]
    have hv : (A+B) *ᵥ v=(p.1.1+t.1.1) • v := by
      rw [Matrix.add_mulVec,show A *ᵥ v=p.1.1 • v from hA.1,
        show B *ᵥ v=t.1.1 • v from hB.1,add_smul]
    have hw : (A+B) *ᵥ w=(p.1.2+t.1.2) • w := by
      rw [Matrix.add_mulVec,show A *ᵥ w=p.1.2 • w from hA.2,
        show B *ᵥ w=t.1.2 • w from hB.2,add_smul]
    have hFree : bandPairChartFreeRows q (A+B)=p.2+t.2 := by
      change bandPairChartFreeRows q A+bandPairChartFreeRows q B=_
      exact congrArg₂ (·+·) (bandPairChartFreeRows_comp_chartMatrix q v w p.1.1 p.1.2 p.2)
        (bandPairChartFreeRows_comp_chartMatrix q v w t.1.1 t.1.2 t.2)
    change bandPairChartMatrix q v w (p.1.1+t.1.1) (p.1.2+t.1.2) (p.2+t.2)=A+B
    rw [← hFree]
    exact bandPairChartMatrix_recovers q h hSupp hv hw
  map_smul' c p := by
    let A := bandPairChartMatrix q v w p.1.1 p.1.2 p.2
    have hA := bandPairChartMatrix_eigenlines q v w p.1.1 p.1.2 p.2 h
    have hSupp (i j : Site W ℓ) (hN : ¬G.adjacent i.1 j.1) : (c • A) i j=0 := by
      have h₀ : A i j=0 := bandPairChartMatrix_supported q v w p.1.1 p.1.2 p.2 i j hN
      simp only [Matrix.smul_apply,h₀,smul_zero]
    have hv : (c • A) *ᵥ v=(c*p.1.1) • v := by
      rw [Matrix.smul_mulVec,show A *ᵥ v=p.1.1 • v from hA.1,mul_smul]
    have hw : (c • A) *ᵥ w=(c*p.1.2) • w := by
      rw [Matrix.smul_mulVec,show A *ᵥ w=p.1.2 • w from hA.2,mul_smul]
    have hFree : bandPairChartFreeRows q (c • A)=c • p.2 := by
      change c • bandPairChartFreeRows q A=_
      exact congrArg (c • ·) (bandPairChartFreeRows_comp_chartMatrix q v w p.1.1 p.1.2 p.2)
    change bandPairChartMatrix q v w (c*p.1.1) (c*p.1.2) (c • p.2)=c • A
    rw [← hFree]
    exact bandPairChartMatrix_recovers q h hSupp hv hw

theorem bandPairChartFibreLinear_apply (q : BandPairPivots G W) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (p : (ℂ × ℂ) × BandPairFreeRows q) :
    bandPairChartFibreLinear q v w h p = bandPairChartMatrix q v w p.1.1 p.1.2 p.2 := rfl

theorem bandPairChartMatrix_eq_gap_affine (q : BandPairPivots G W) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (z g : ℂ) (b : BandPairFreeRows q) :
    bandPairChartMatrix q v w z (z+g) b=
      bandPairChartMatrix q v w 0 g 0+bandPairChartMatrix q v w z z b := by
  have he := (bandPairChartFibreLinear q v w h).map_add (((0:ℂ),g),0) ((z,z),b)
  simpa only [bandPairChartFibreLinear_apply,Prod.mk_add_mk,zero_add,add_comm g z] using he

end NHBandPoisson
