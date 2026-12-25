module

public import NHBandPoisson.CrossoverArcBandPencil
public import NHBandPoisson.CrossoverArcPinnedCompanion
public import NHBandPoisson.PinSpectralBranches

/-! The finite mixed moment of the block-arc pencil has a cofactor
readout, including the exponential gauge used before the matrix limit. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped ComplexConjugate

namespace NHBandPoisson

def crossoverRingArcProjection {W l : ℕ} (arc : Finset (Fin l)) : BandMatrix W l :=
  Matrix.diagonal (fun i : Site W l ↦ if i.1∈arc then 1 else 0)

def crossoverRingArcPinMatrix {W l : ℕ} (arc : Finset (Fin l)) (A : BandMatrix W l)
    (a : Fin l→ℂ) (ε u : ℂ) : BandMatrix W l :=
  A-ε • Matrix.diagonal (fun i : Site W l ↦ a i.1+if i.1∈arc then u else 0)

theorem eval_crossoverRingArcPencilPolynomial_shift {W l : ℕ} (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) (ε u w : ℂ) :
    (crossoverRingArcPencilPolynomial arc A a ε).eval (u+w)=
      (crossoverRingArcPinMatrix arc A a ε u-(ε*w) • crossoverRingArcProjection arc).det := by
  rw [eval_crossoverRingArcPencilPolynomial]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i.1∈arc
    · simp [crossoverRingArcPinMatrix,crossoverRingArcProjection,Matrix.sub_apply,hi]
      ring
    · simp [crossoverRingArcPinMatrix,crossoverRingArcProjection,Matrix.sub_apply,hi]
  · simp [crossoverRingArcPinMatrix,crossoverRingArcProjection,Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hij]

theorem crossoverRingArcPencil_gaugedCompanion_cancels_derivativeJacobian {W l : ℕ}
    (arc : Finset (Fin l)) (A Q : BandMatrix W l) (a : Fin l→ℂ) (j : Site W l)
    (ε u w b : ℂ) (hQ : Q.det=1)
    (hPin : ∀ i, (crossoverRingArcPinMatrix arc A a ε u*Q) i j=0)
    (hSep : (crossoverRingArcPencilPolynomial arc A a ε).Separable) :
    let p := crossoverRingArcPencilPolynomial arc A a ε
    let Y := crossoverRingArcPinMatrix arc A a ε u
    let P := crossoverRingArcProjection (W:=W) arc
    ‖p.derivative.eval u‖^2*
      ‖Complex.exp (-w*conj b)*(crossoverArcPinnedCompanionPolynomial p u).eval w‖^2 =
      Real.exp (-2*(w*conj b).re)*‖ε‖^2*
        ‖(crossoverArcPinnedOutputMatrix Y P Q j ε w).det‖^2 := by
  intro p Y P
  have hEval (z : ℂ) : p.eval (u+z)=(Y-(ε*z) • P).det :=
    eval_crossoverRingArcPencilPolynomial_shift arc A a ε u z
  have hRoot : p.eval u=0 := by
    have h := (hEval 0).trans (det_crossoverArc_sub_source_eq_pinnedOutput Y P Q j ε 0 hQ hPin)
    simpa only [add_zero,mul_zero,zero_mul] using h
  have hSimple : p.derivative.eval u≠0 :=
    eval_derivative_ne_zero_of_root_separable hSep hRoot
  have hCancel := arcPinnedCompanion_cancels_derivativeJacobian p u w Y P Q j ε
    hRoot hSimple hQ hPin hEval
  have hGauge : ‖Complex.exp (-w*conj b)‖^2=Real.exp (-2*(w*conj b).re) := by
    rw [Complex.norm_exp,pow_two,← Real.exp_add,neg_mul,Complex.neg_re]
    congr 1
    ring
  rw [norm_mul,mul_pow,hGauge]
  calc
    _ = Real.exp (-2*(w*conj b).re)*
        (‖p.derivative.eval u‖^2*‖(crossoverArcPinnedCompanionPolynomial p u).eval w‖^2) := by ring
    _ = _ := by rw [hCancel]; ring

end NHBandPoisson
