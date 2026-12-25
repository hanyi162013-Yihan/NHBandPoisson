module

public import NHBandPoisson.GinibreFrameClosingGaussianDensity
public import NHBandPoisson.QuadraticRingEnergyVariation

/-! At fixed leading fields and diagonal coordinates the rank-one
increment of the tangent action is exactly the complex row energy. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k n : ℕ}
local notation "J" => Fin (n+1)
local notation "I" => Fin k
local notation "X" => HermitianMatrixCoordinates k
local notation "Y" => HermitianMatrixCoordinates (k+1)

theorem ginibrePositiveFrameQuadratic_splitLast (q : ℝ) (y : J → Y) :
    let r := fun i ↦ hermitianLastCoordinateSplitEquiv k (y i)
    let z := ginibreComplexVectorRealification (fun p : J × I ↦ (r p.1).2.1 p.2)
    ginibrePositiveFrameQuadratic q y =
      ginibrePositiveFrameQuadratic q (fun i ↦ (r i).2.2) +
        quadraticRingEnergy q (fun i ↦ (r i).1) + ginibreCyclicShearRowEnergy q z := by
  intro r z
  let d (b : Fin (k+1)) := quadraticRingEnergy q (fun i ↦ (y i).1 b)
  let f (p : FlagLowerEntry (k+1)) := quadraticRingEnergy q
    (fun i ↦ Real.sqrt 2*((y i).2 p).re)
  let g (p : FlagLowerEntry (k+1)) := quadraticRingEnergy q
    (fun i ↦ Real.sqrt 2*((y i).2 p).im)
  let u := hermitianLastUpperEntrySplit k
  have h (i : J) := hermitianLastCoordinateSplitEquiv_apply k (y i)
  have hY : ginibrePositiveFrameQuadratic q y =
      (∑ b, d b)+((∑ p, f p)+(∑ p, g p)) := by
    rw [ginibrePositiveFrameQuadratic_eq_scalar,Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
  have hLead : ginibrePositiveFrameQuadratic q (fun i ↦ (r i).2.2)=
      (∑ b : I, d b.castSucc)+
        ((∑ p : FlagLowerEntry k, f (hermitianLeadingUpperEntry p))+
         (∑ p : FlagLowerEntry k, g (hermitianLeadingUpperEntry p))) := by
    rw [ginibrePositiveFrameQuadratic_eq_scalar,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [ginibreHermitianTangentComponent,r,h,d,f,g]
  have hDiag : quadraticRingEnergy q (fun i ↦ (r i).1)=d (Fin.last k) := by
    simp only [r,h,d]
  have hp (b : I) :
      f (hermitianLastUpperEntry b) =
        2*quadraticRingEnergy q (fun i ↦ z ((i,b),0)) := by
    unfold f
    rw [show (fun i : J ↦ Real.sqrt 2*((y i).2 (hermitianLastUpperEntry b)).re)=
        (Real.sqrt 2) • (fun i : J ↦ z ((i,b),0)) by
      funext i
      simp [z,ginibreComplexVectorRealification,r,h,Pi.smul_apply,smul_eq_mul],quadraticRingEnergy_smul,Real.sq_sqrt (by norm_num)]
  have hs (b : I) :
      g (hermitianLastUpperEntry b) =
        2*quadraticRingEnergy q (fun i ↦ z ((i,b),1)) := by
    unfold g
    rw [show (fun i : J ↦ Real.sqrt 2*((y i).2 (hermitianLastUpperEntry b)).im)=
        (Real.sqrt 2) • (fun i : J ↦ z ((i,b),1)) by
      funext i
      simp [z,ginibreComplexVectorRealification,r,h],quadraticRingEnergy_smul,
      Real.sq_sqrt (by norm_num)]
  have hShear : ginibreCyclicShearRowEnergy q z=
      (∑ b : I, f (hermitianLastUpperEntry b))+(∑ b : I, g (hermitianLastUpperEntry b)) := by
    unfold ginibreCyclicShearRowEnergy
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    simp only [Fin.sum_univ_two,mul_add,Finset.sum_add_distrib,hp,hs]
  rw [hY,hLead,hDiag,hShear,Fin.sum_univ_castSucc d,← Equiv.sum_comp u f,← Equiv.sum_comp u g,
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [u,hermitianLastUpperEntrySplit,Equiv.ofBijective_apply,Sum.elim_inl,Sum.elim_inr]
  ring

end NHBandPoisson
