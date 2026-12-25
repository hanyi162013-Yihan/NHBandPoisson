module

public import NHBandPoisson.CrossoverArcWindowMeasurability
public import NHBandPoisson.PeriodicUniformAnchorLaw

/-! A cyclic block rotation preserves the spatial pencil after rotating
its support and profile. This transfers window-count laws to arcs that
start anywhere on the ring, including arcs that cross the cut. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]
local notation "J" => Fin L
local notation "I" => Site W L
local notation "M" => BandMatrix W L

def crossoverArcRotateSet (t : J) (A : Finset J) : Finset J :=
  A.map (Equiv.addRight t).toEmbedding

theorem mem_crossoverArcRotateSet_add {t i : J} {A : Finset J} :
    i+t∈crossoverArcRotateSet t A ↔ i∈A := by
  change (Equiv.addRight t) i∈A.map (Equiv.addRight t).toEmbedding ↔ _
  simp

theorem crossoverRingArcPencilPolynomial_rotateRingBlocks
    (t : J) (A : Finset J) (X : M) (a : J→ℂ) (ε : ℂ) :
    crossoverRingArcPencilPolynomial A (rotateRingBlocks t X) a ε=
      crossoverRingArcPencilPolynomial (crossoverArcRotateSet t A) X (fun i ↦ a (i-t)) ε := by
  apply Polynomial.funext
  intro z
  rw [eval_crossoverRingArcPencilPolynomial,eval_crossoverRingArcPencilPolynomial,
    ← Matrix.det_submatrix_equiv_self (ringBlockRotation W t)
      (X-ε • Matrix.diagonal (fun x : I ↦ a (x.1-t)+
        if x.1∈crossoverArcRotateSet t A then z else 0))]
  congr 1
  ext i j
  let e := ringBlockRotation W t
  have he (x : I) : (e x).1=x.1+t := rfl
  have ha (x : I) : a ((e x).1-t)=a x.1 := by rw [he,add_sub_cancel_right]
  have hA (x : I) : (e x).1∈crossoverArcRotateSet t A ↔ x.1∈A := by
    rw [he,mem_crossoverArcRotateSet_add]
  change X (e i) (e j)-ε*Matrix.diagonal (fun x : I ↦ a x.1+if x.1∈A then z else 0) i j=
    X (e i) (e j)-ε*Matrix.diagonal (fun x : I ↦ a (x.1-t)+
      if x.1∈crossoverArcRotateSet t A then z else 0) (e i) (e j)
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,ha,hA]
  · rw [Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ (fun h ↦ hij (e.injective h))]

theorem crossoverArcWindowEquationCount_rotateRingBlocks
    (t : J) (A : Finset J) (X : M) (a : J→ℂ) (ε : ℂ) (D : Set ℂ) :
    crossoverArcWindowEquationCount A (rotateRingBlocks t X) a ε D=
      crossoverArcWindowEquationCount (crossoverArcRotateSet t A) X (fun i ↦ a (i-t)) ε D := by
  unfold crossoverArcWindowEquationCount
  rw [crossoverRingArcPencilPolynomial_rotateRingBlocks]

theorem lintegral_crossoverArcWindowEquationCount_rotateRingBlocks
    (t : J) (A : Finset J) (a : J→ℂ) (ε : ℂ) {D : Set ℂ} (hD : IsCompact D) (f : ℕ→ℝ≥0∞) :
    (∫⁻ X : M,f (crossoverArcWindowEquationCount (crossoverArcRotateSet t A) X (fun i ↦ a (i-t)) ε D)
      ∂matrixLaw W L)=
      ∫⁻ X : M,f (crossoverArcWindowEquationCount A X a ε D) ∂matrixLaw W L := by
  have hF : Measurable (fun X : M ↦ f (crossoverArcWindowEquationCount A X a ε D)) :=
    Measurable.of_discrete.comp (measurable_crossoverArcWindowEquationCount A a ε hD)
  have h := (measurePreserving_rotateRingBlocks (W:=W) t).lintegral_comp hF
  exact (lintegral_congr fun X ↦ congrArg f
    (crossoverArcWindowEquationCount_rotateRingBlocks t A X a ε D).symm).trans h

theorem lintegral_crossoverArcRotatedWindowCount_eq
    (t : J) (A : Finset J) (a : J→ℂ) (ε : ℂ) {D : Set ℂ} (hD : IsCompact D) (f : ℕ→ℝ≥0∞) :
    (∫⁻ X : M,f (crossoverArcWindowEquationCount (crossoverArcRotateSet t A) X a ε D) ∂matrixLaw W L)=
      ∫⁻ X : M,f (crossoverArcWindowEquationCount A X (fun i ↦ a (i+t)) ε D) ∂matrixLaw W L := by
  simpa only [sub_add_cancel] using
    lintegral_crossoverArcWindowEquationCount_rotateRingBlocks (W:=W) t A (fun i ↦ a (i+t)) ε hD f

end NHBandPoisson
