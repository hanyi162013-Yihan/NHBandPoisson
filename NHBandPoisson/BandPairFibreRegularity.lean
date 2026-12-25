module

public import NHBandPoisson.BandPairFibrePolynomial
public import NHBandPoisson.GaussianPinnedSpectralRegularity

/-! A fibre that has a regular matrix at one parameter is regular for
almost every center and almost every collection of free entries. -/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

def BandPairFibreRegular (q : BandPairPivots Spt W) (v w : BandVector W ℓ) (g : ℂ)
    (p : ℂ × BandPairFreeRows q) : Prop :=
  let A := bandPairChartMatrix q v w p.1 (p.1+g) p.2
  A.charpoly.Separable ∧ ∀ r : Site W ℓ,
    (principalMinor (shiftedBandMatrix A p.1) r).det≠0 ∧
      (principalMinor (shiftedBandMatrix A (p.1+g)) r).det≠0

private noncomputable def bandPairFibreSymbolicMinor
    {q : BandPairPivots Spt W} (A : Matrix (Site W ℓ) (Site W ℓ) (MvPolynomial (BandPairFibreIndex q) ℂ))
    (z : MvPolynomial (BandPairFibreIndex q) ℂ) (r : Site W ℓ) :=
  (A.submatrix (Subtype.val : DeletedSite r → Site W ℓ) Subtype.val-z • 1).det

private theorem bandPairFibreSymbolicMinor_eval
    {q : BandPairPivots Spt W} (A : Matrix (Site W ℓ) (Site W ℓ) (MvPolynomial (BandPairFibreIndex q) ℂ))
    (z : MvPolynomial (BandPairFibreIndex q) ℂ) (r : Site W ℓ) (y : BandPairFibreIndex q → ℂ) :
    MvPolynomial.eval y (bandPairFibreSymbolicMinor A z r) =
      (principalMinor (shiftedBandMatrix (A.map (MvPolynomial.eval y)) (MvPolynomial.eval y z)) r).det := by
  unfold bandPairFibreSymbolicMinor
  rw [RingHom.map_det]
  congr 1
  ext j k
  by_cases hjk : j=k
  · subst k
    simp [Matrix.map_apply,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
      principalMinor,shiftedBandMatrix,Matrix.one_apply]
  · have hval : j.val≠k.val := fun he ↦ hjk (Subtype.ext he)
    simp [Matrix.map_apply,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
      principalMinor,shiftedBandMatrix,Matrix.one_apply,hjk,hval]

set_option maxHeartbeats 2200000 in
theorem ae_bandPairFibreRegular_of_exists
    (q : BandPairPivots Spt W) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (g : ℂ) (hEx : ∃ p, BandPairFibreRegular q v w g p) :
    ∀ᵐ p : ℂ × BandPairFreeRows q ∂volume, BandPairFibreRegular q v w g p := by
  let E := bandPairFibreDecode q
  let M := bandPairFibreSymbolicMatrix q v w h g
  let A (p : ℂ × BandPairFreeRows q) := bandPairChartMatrix q v w p.1 (p.1+g) p.2
  let z : MvPolynomial (BandPairFibreIndex q) ℂ := MvPolynomial.X (.inl ())
  let s := spectralResultant M
  let S (r : Site W ℓ) := bandPairFibreSymbolicMinor M z r
  let T (r : Site W ℓ) := bandPairFibreSymbolicMinor M (z+MvPolynomial.C g) r
  have hMat (p : ℂ × BandPairFreeRows q) : M.map (MvPolynomial.eval (E.symm p))=A p := by
    simpa only [M,E,MeasurableEquiv.apply_symm_apply,A] using
      bandPairFibreSymbolicMatrix_map_eval q v w h g (E.symm p)
  have hZ (p : ℂ × BandPairFreeRows q) : MvPolynomial.eval (E.symm p) z=p.1 := by
    rw [show z=MvPolynomial.X (.inl ()) from rfl,MvPolynomial.eval_X]
    have hh := congrArg Prod.fst (E.apply_symm_apply p)
    exact hh
  have hReg (p : ℂ × BandPairFreeRows q) :
      MvPolynomial.eval (E.symm p) s=spectralResultant (A p) := by
    rw [show s=spectralResultant M from rfl,← spectralResultant_map,hMat]
  have hS (p : ℂ × BandPairFreeRows q) (r : Site W ℓ) :
      MvPolynomial.eval (E.symm p) (S r)=(principalMinor (shiftedBandMatrix (A p) p.1) r).det := by
    dsimp only [S]
    rw [bandPairFibreSymbolicMinor_eval,hMat,hZ]
  have hT (p : ℂ × BandPairFreeRows q) (r : Site W ℓ) :
      MvPolynomial.eval (E.symm p) (T r)=(principalMinor (shiftedBandMatrix (A p) (p.1+g)) r).det := by
    dsimp only [T]
    rw [bandPairFibreSymbolicMinor_eval,hMat,map_add,hZ,MvPolynomial.eval_C]
  obtain ⟨p₀,h₀,h₁⟩ := hEx
  have hSN : s≠0 := by
    intro hz
    have hne := (spectralResultant_ne_zero_iff (A p₀)).mpr h₀
    exact hne ((hReg p₀).symm.trans (by rw [hz,map_zero]))
  have hM₁ (r : Site W ℓ) : S r≠0 := by
    intro hz
    exact (h₁ r).1 ((hS p₀ r).symm.trans (by rw [hz,map_zero]))
  have hM₂ (r : Site W ℓ) : T r≠0 := by
    intro hz
    exact (h₁ r).2 ((hT p₀ r).symm.trans (by rw [hz,map_zero]))
  have hAE (f : MvPolynomial (BandPairFibreIndex q) ℂ) (hf : f≠0) :
      ∀ᵐ p : ℂ × BandPairFreeRows q ∂volume, MvPolynomial.eval (E.symm p) f≠0 :=
    (measurePreserving_bandPairFibreDecode q).symm.quasiMeasurePreserving.ae
      (ae_eval_ne_zero_pi (volume : Measure ℂ) f hf)
  filter_upwards [hAE s hSN,eventually_all.mpr (fun r ↦ hAE (S r) (hM₁ r)),
    eventually_all.mpr (fun r ↦ hAE (T r) (hM₂ r))] with p hs hMs hMt
  rw [hReg] at hs
  exact ⟨(spectralResultant_ne_zero_iff _).mp hs,fun r ↦
    ⟨hS p r ▸ hMs r,hT p r ▸ hMt r⟩⟩

end NHBandPoisson
