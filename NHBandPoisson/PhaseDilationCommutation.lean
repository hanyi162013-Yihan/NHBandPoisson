module

public import NHBandPoisson.PhaseDilationOperator

/-! Dilation and multiplication commute up to the dilation parameter on
inputs with a zero constant coefficient. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

def phaseLowerCoefficients {D : ℕ} (p : Fin (D+1) → ℂ) : Fin (D+1) → ℂ :=
  Fin.lastCases 0 (fun k : Fin D ↦ p k.succ)

theorem vectorPolynomialEval_eq_mul_lower {D : ℕ} (p : Fin (D+1) → ℂ) (hp : p 0=0)
    (z : ℂ) :
    vectorPolynomialEval p z=z*vectorPolynomialEval (phaseLowerCoefficients p) z := by
  unfold vectorPolynomialEval
  rw [Fin.sum_univ_succ (f := fun k : Fin (D+1) ↦ (z^k.val) • p k),
    Fin.sum_univ_castSucc (f := fun k : Fin (D+1) ↦ (z^k.val) • phaseLowerCoefficients p k)]
  simp only [hp,smul_eq_mul,mul_zero,zero_add,phaseLowerCoefficients,Fin.lastCases_last,add_zero,
    Fin.lastCases_castSucc,Fin.val_castSucc,Fin.val_succ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

theorem phaseAngleMulUnitary_ae (a : ℝ) (f : Lp ℂ 2 (phaseAngleLaw a)) :
    ⇑(phaseAngleMulUnitary a f) =ᵐ[phaseAngleLaw a] fun x ↦ phaseAtAngle x*f x :=
  phaseMulLinear_ae continuous_phaseAtAngle.aestronglyMeasurable
    (ae_of_all _ norm_phaseAtAngle) f

theorem phaseAngleMulUnitary_lower (D : ℕ) (a : ℝ)
    (p : Fin (D+1) → ℂ) (hp : p 0=0) :
    phaseAngleMulUnitary a (phasePolynomialToLp D a (phaseLowerCoefficients p))=
      phasePolynomialToLp D a p := by
  apply Lp.ext
  filter_upwards [phaseAngleMulUnitary_ae a (phasePolynomialToLp D a (phaseLowerCoefficients p)),
    phasePolynomialToLp_ae D a (phaseLowerCoefficients p),phasePolynomialToLp_ae D a p]
    with x hM hQ hP
  change phaseAngleMulUnitary a (phasePolynomialToLp D a (phaseLowerCoefficients p)) x=
    phasePolynomialToLp D a p x
  rw [hM,hQ,hP]
  exact (vectorPolynomialEval_eq_mul_lower p hp (phaseAtAngle x)).symm

theorem phaseDilationOperator_mul_comm_of_const_zero (D : ℕ) {a : ℝ}
    (ha : 0≤a) (t : ℂ) (p : Fin (D+1) → ℂ) (hp : p 0=0) :
    phaseDilationOperator D ha t (phasePolynomialToLp D a p)=
      t • phaseAngleMulUnitary a
        (phaseDilationOperator D ha t ((phaseAngleMulUnitary a).symm (phasePolynomialToLp D a p))) := by
  let q := phaseLowerCoefficients p
  have hInv : (phaseAngleMulUnitary a).symm (phasePolynomialToLp D a p)=phasePolynomialToLp D a q := by
    apply (LinearIsometryEquiv.symm_apply_eq (phaseAngleMulUnitary a)).mpr
    exact (phaseAngleMulUnitary_lower D a p hp).symm
  rw [hInv,phaseDilationOperator_phasePolynomialToLp,phaseDilationOperator_phasePolynomialToLp]
  let P := phasePolynomialToLp D a (phaseDilationCoefficients D t p)
  let Q := phasePolynomialToLp D a (phaseDilationCoefficients D t q)
  change P=t • phaseAngleMulUnitary a Q
  apply Lp.ext
  filter_upwards [phasePolynomialToLp_ae D a (phaseDilationCoefficients D t p),
    phasePolynomialToLp_ae D a (phaseDilationCoefficients D t q),
    phaseAngleMulUnitary_ae a Q,Lp.coeFn_smul t (phaseAngleMulUnitary a Q)] with x hP hQ hM hs
  change P x=(⇑(t • phaseAngleMulUnitary a Q) : ℝ → ℂ) x
  rw [hP,hs,Pi.smul_apply,hM,hQ]
  unfold phasePolynomialFun
  rw [vectorPolynomialEval_phaseDilationCoefficients,
    vectorPolynomialEval_phaseDilationCoefficients,
    vectorPolynomialEval_eq_mul_lower p hp]
  rw [smul_eq_mul,mul_assoc]

theorem phaseDilationOperator_one_phasePolynomialToLp (D : ℕ) {a : ℝ} (ha : 0≤a)
    (p : Fin (D+1) → ℂ) :
    phaseDilationOperator D ha 1 (phasePolynomialToLp D a p)=phasePolynomialToLp D a p := by
  rw [phaseDilationOperator_phasePolynomialToLp]
  congr 1
  funext k
  change (1:ℂ)^k.val*p k=p k
  simp

end NHBandPoisson
