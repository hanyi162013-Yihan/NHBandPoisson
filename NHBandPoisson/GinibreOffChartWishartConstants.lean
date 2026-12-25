module

public import NHBandPoisson.GinibreWishartAlignedField
public import NHBandPoisson.SchurFlagVolumeFactor

/-! The factorials in the off-chart prefactor cancel between the
Wishart laws and the Schur flag volume. -/

@[expose] public noncomputable section

open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem ginibreAlignedWishartMass_mul_densityConstant (w q : ℝ) (hw : 0≤w) (k n : ℕ) :
    ginibreAlignedWishartMass w q k n*complexWishartDensityConstant k n=
      ENNReal.ofReal (w⁻¹^(k*n)*Real.exp (w*q*k))*complexWishartSquareDensityConstant k := by
  let T := complexWishartDeterminantTiltMass k n
  have hT : T*T⁻¹=1 := ENNReal.mul_inv_cancel
    (complexWishartDeterminantTiltMass_ne_zero _ _) (complexWishartDeterminantTiltMass_ne_top _ _)
  unfold ginibreAlignedWishartMass ginibreWishartTiltMass complexWishartDensityConstant
  change (ENNReal.ofReal (w⁻¹^(k*n))*T*ENNReal.ofReal (Real.exp (w*q*k)))*
      (complexWishartSquareDensityConstant k/T)=_
  rw [div_eq_mul_inv,ENNReal.ofReal_mul]
  · calc
      _ = (T*T⁻¹)*((ENNReal.ofReal (w⁻¹^(k*n))*ENNReal.ofReal (Real.exp (w*q*k)))*
            complexWishartSquareDensityConstant k) := by ac_rfl
      _ = _ := by rw [hT,one_mul]
  · exact pow_nonneg (inv_nonneg.mpr hw) _

theorem toReal_complexWishartSquareDensityConstant_eq_prod (k : ℕ) :
    (complexWishartSquareDensityConstant k).toReal =
      ∏ j ∈ Finset.range k, ((j.factorial:ℝ)⁻¹*(Real.pi⁻¹)^j) := by
  induction k with
  | zero => simp [complexWishartSquareDensityConstant]
  | succ k ih =>
    rw [complexWishartSquareDensityConstant,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity),ih,Finset.prod_range_succ,mul_comm]

theorem toReal_complexWishartDensityConstant_inv_eq_prod (k p : ℕ) :
    ((complexWishartDensityConstant k p)⁻¹).toReal =
      ∏ j : Fin k, (((j.val+p).factorial:ℝ)*Real.pi^j.val) := by
  unfold complexWishartDensityConstant complexWishartDeterminantTiltMass
  rw [ENNReal.toReal_inv,ENNReal.toReal_div,toReal_complexWishartSquareDensityConstant_eq_prod,
    ENNReal.toReal_prod]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast]
  rw [inv_div,← Finset.prod_div_distrib,Fin.prod_univ_eq_prod_range
    (fun j : ℕ ↦ (((j+p).factorial:ℝ)*Real.pi^j))]
  apply Finset.prod_congr rfl
  intro j _
  have hF : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [inv_pow]
  field_simp [hF,Real.pi_pos.ne']

theorem ofReal_schurFlagReferenceVolumeFactor_mul_wishartDensity_inv
    {N k : ℕ} (hk : k≤N) :
    ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)*
      (complexWishartDensityConstant k (N-k))⁻¹ =
      ENNReal.ofReal (Real.pi^(k*(N-1))) := by
  have hR : 0≤schurFlagReferenceVolumeFactor N k := by unfold schurFlagReferenceVolumeFactor; positivity
  rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (complexWishartDensityConstant_ne_zero k (N-k))),
    ← ENNReal.ofReal_mul hR,toReal_complexWishartDensityConstant_inv_eq_prod]
  congr 1
  unfold schurFlagReferenceVolumeFactor
  have hMatch (j : Fin k) : j.rev.val+(N-k)=N-(j.val+1) := by
    rw [Fin.val_rev]
    have hj := j.isLt
    omega
  let f (j : Fin k) := ((j.val+(N-k)).factorial:ℝ)
  have hFacts : (∏ j : Fin k, ((N-(j.val+1)).factorial:ℝ))=∏ j : Fin k,f j := by
    simp only [← hMatch]
    exact (Equiv.prod_comp (Fin.revPerm : Fin k ≃ Fin k) f)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib]
  rw [hFacts]
  have hP : (∏ j : Fin k,f j)≠0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ ↦ by unfold f; positivity)
  change ((∏ j : Fin k,Real.pi^(N-(j.val+1)))/(∏ j : Fin k,f j))*
    ((∏ j : Fin k,f j)*(∏ j : Fin k,Real.pi^j.val))=_
  rw [← mul_assoc,div_mul_cancel₀ _ hP]
  rw [← Finset.prod_mul_distrib]
  have hPi (j : Fin k) : Real.pi^(N-(j.val+1))*Real.pi^j.val=Real.pi^(N-1) := by
    rw [← pow_add]
    congr 1
    have hj := j.isLt
    omega
  simp only [hPi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,mul_comm (N-1) k]

end NHBandPoisson
