module

public import NHBandPoisson.BandPairAffineFibre
public import NHBandPoisson.BandPairSplitLaw
public import NHBandPoisson.SimpleSpectrum

/-! On fixed projective lines and a fixed gap, the matrix and its
spectral regularity tests are polynomials in the center and free entries. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

abbrev BandPairFibreIndex (q : BandPairPivots Spt W) :=
  Unit ⊕ (Σ r : Site W ℓ, BandPairFreeLabel q r)

noncomputable def bandPairFibreDecode (q : BandPairPivots Spt W) :
    (BandPairFibreIndex q → ℂ) ≃ᵐ ℂ × BandPairFreeRows q :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : BandPairFibreIndex q ↦ ℂ)).trans
    ((MeasurableEquiv.funUnique Unit ℂ).prodCongr
      (MeasurableEquiv.piCurry (fun (r : Site W ℓ) (_ : BandPairFreeLabel q r) ↦ ℂ)))

theorem measurePreserving_bandPairFibreDecode (q : BandPairPivots Spt W) :
    MeasurePreserving (bandPairFibreDecode q) volume volume :=
  ((volume_preserving_funUnique Unit ℂ).prod
    (measurePreserving_piCurry (fun (r : Site W ℓ) (_ : BandPairFreeLabel q r) ↦ (volume : Measure ℂ)))).comp
      (volume_measurePreserving_sumPiEquivProdPi _)

noncomputable def bandPairFibreDirection (q : BandPairPivots Spt W) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) : (BandPairFibreIndex q → ℂ) →ₗ[ℂ] BandMatrix W ℓ :=
  let d : (BandPairFibreIndex q → ℂ) →ₗ[ℂ] (ℂ × ℂ) × BandPairFreeRows q :=
    { toFun := fun y ↦ ((y (.inl ()),y (.inl ())),fun r j ↦ y (.inr ⟨r,j⟩))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (bandPairChartFibreLinear q v w h).comp d

theorem bandPairFibreDirection_apply (q : BandPairPivots Spt W) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (y : BandPairFibreIndex q → ℂ) :
    bandPairFibreDirection q v w h y =
      bandPairChartMatrix q v w (bandPairFibreDecode q y).1 (bandPairFibreDecode q y).1 (bandPairFibreDecode q y).2 :=
  rfl

noncomputable def bandPairFibreSymbolicMatrix (q : BandPairPivots Spt W) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (g : ℂ) :
    Matrix (Site W ℓ) (Site W ℓ) (MvPolynomial (BandPairFibreIndex q) ℂ) := by
  classical
  exact fun r c ↦ MvPolynomial.C (bandPairChartMatrix q v w 0 g 0 r c)+
    ∑ j : BandPairFibreIndex q, MvPolynomial.X j*
      MvPolynomial.C (bandPairFibreDirection q v w h (Pi.single j 1) r c)

theorem bandPairFibreSymbolicMatrix_map_eval (q : BandPairPivots Spt W) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (g : ℂ) (y : BandPairFibreIndex q → ℂ) :
    (bandPairFibreSymbolicMatrix q v w h g).map (MvPolynomial.eval y) =
      bandPairChartMatrix q v w (bandPairFibreDecode q y).1
        ((bandPairFibreDecode q y).1+g) (bandPairFibreDecode q y).2 := by
  classical
  let L := bandPairFibreDirection q v w h
  have hSum : (∑ j : BandPairFibreIndex q, y j • (Pi.single j (1:ℂ) : BandPairFibreIndex q → ℂ))=y := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using
      (Pi.basisFun ℂ (BandPairFibreIndex q)).sum_repr y
  have hRec (r c : Site W ℓ) :
      L y r c=∑ j : BandPairFibreIndex q, y j*L (Pi.single j 1) r c := by
    have he := congrArg (fun t ↦ L t r c) hSum
    rw [map_sum] at he
    simpa only [map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using he.symm
  rw [bandPairChartMatrix_eq_gap_affine q v w h,← bandPairFibreDirection_apply q v w h]
  ext r c
  simp only [bandPairFibreSymbolicMatrix,Matrix.map_apply,map_add,map_sum,map_mul,MvPolynomial.eval_C,
    MvPolynomial.eval_X,Matrix.add_apply]
  exact congrArg (fun z : ℂ ↦ bandPairChartMatrix q v w 0 g 0 r c+z) (hRec r c).symm

end NHBandPoisson
