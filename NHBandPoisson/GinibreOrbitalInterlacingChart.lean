module

public import NHBandPoisson.GinibreOrbitalInterlacingJacobian
public import Mathlib.MeasureTheory.Function.Jacobian

/-! The interlacing residue chart gives the Vandermonde-weighted change of variables. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)
local notation "I" => Fin (n+1)

def ginibreInterlaceDomain (a : I → ℝ) : Set V := {b | GinibreStrictInterlace a b}

def ginibreOpenSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 < p i) ∧ ∑ i, p i < 1}

theorem isOpen_ginibreInterlaceDomain (a : I → ℝ) : IsOpen (ginibreInterlaceDomain a) := by
  have h : ginibreInterlaceDomain a =
      ⋂ i : Fin n, ((fun b : V ↦ b i) ⁻¹' Ioo (a i.castSucc) (a i.succ)) := by
    ext b
    simp [ginibreInterlaceDomain,GinibreStrictInterlace]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)

private theorem ginibreInterlaceWeight_last (a : I → ℝ) (b : V) (ha : Function.Injective a) :
    ginibreInterlaceWeight a b (Fin.last n) = 1 - ∑ i, ginibreInterlaceChart a b i := by
  have h := sum_ginibreInterlaceWeight a b ha
  rw [Fin.sum_univ_castSucc] at h
  change (∑ i, ginibreInterlaceChart a b i)+ginibreInterlaceWeight a b (Fin.last n)=1 at h
  linarith

theorem injOn_ginibreInterlaceChart (a : I → ℝ) (ha : StrictMono a) :
    InjOn (ginibreInterlaceChart a) (ginibreInterlaceDomain a) := by
  classical
  intro b hb c hc h
  have hp : ginibreInterlaceWeight a b = ginibreInterlaceWeight a c := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [ginibreInterlaceWeight_last a _ ha.injective,h]
    · exact congrFun h j
  have hPoly := (ginibreCornerRealPolynomial_interlaceWeight a b ha.injective).symm.trans
    ((congrArg (ginibreCornerRealPolynomial a) hp).trans
      (ginibreCornerRealPolynomial_interlaceWeight a c ha.injective))
  funext i
  have hEval := congrArg (Polynomial.eval (b i)) hPoly
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hEval
  have hZero : (∏ j, (b i-b j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [hZero,eq_comm] at hEval
  obtain ⟨j,_,hEq⟩ := Finset.prod_eq_zero_iff.mp hEval
  have hij : i=j := by
    have hb' : GinibreStrictInterlace a b := hb
    have hc' : GinibreStrictInterlace a c := hc
    rcases lt_trichotomy i j with hlt|heq|hlt
    · have hBound : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hlt
      exact False.elim ((ne_of_lt (((hb' i).2.trans_le (ha.monotone hBound)).trans (hc' j).1))
        (sub_eq_zero.mp hEq))
    · exact heq
    · have hBound : j.succ ≤ i.castSucc := Nat.succ_le_of_lt hlt
      exact False.elim ((ne_of_gt (((hc' j).2.trans_le (ha.monotone hBound)).trans (hb' i).1))
        (sub_eq_zero.mp hEq))
  subst j
  exact sub_eq_zero.mp hEq

theorem image_ginibreInterlaceChart (a : I → ℝ) (ha : StrictMono a) :
    ginibreInterlaceChart a '' ginibreInterlaceDomain a = ginibreOpenSimplex n := by
  ext p
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨fun i ↦ ginibreInterlaceWeight_pos a b ha hb _,?_⟩
    have h := ginibreInterlaceWeight_pos a b ha hb (Fin.last n)
    rw [ginibreInterlaceWeight_last a b ha.injective] at h
    linarith
  · intro hp
    have hp' : (∀ i, 0 < p i) ∧ ∑ i, p i < 1 := hp
    let q : I → ℝ := Fin.snoc (α:=fun _ : I ↦ ℝ) p (1 - ∑ i, p i)
    have hq (i : I) : 0 < q i := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [q] using sub_pos.mpr hp'.2
      · simpa [q] using hp'.1 j
    have hSum : ∑ i, q i = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp [q]
    obtain ⟨b,hb,hPoly⟩ := exists_ginibreCornerRealPolynomial_roots a q ha hq hSum
    refine ⟨b,hb,?_⟩
    funext i
    change ginibreInterlaceWeight a b i.castSucc=p i
    rw [ginibreInterlaceWeight_eq_of_factorization a q b ha.injective hPoly]
    simp [q]

theorem lintegral_ginibreInterlaceChart (a : I → ℝ) (ha : StrictMono a) (F : V → ℝ≥0∞) :
    (∫⁻ p in ginibreOpenSimplex n, F p) =
      ∫⁻ b in ginibreInterlaceDomain a,
        ENNReal.ofReal ((Matrix.vandermonde b).det/(Matrix.vandermonde a).det) *
          F (ginibreInterlaceChart a b) := by
  rw [← image_ginibreInterlaceChart a ha]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure V)
    (isOpen_ginibreInterlaceDomain a).measurableSet
    (fun b _ ↦ (hasFDerivAt_ginibreInterlaceChart a b).hasFDerivWithinAt)
    (injOn_ginibreInterlaceChart a ha) F
  rw [h]
  apply setLIntegral_congr_fun (isOpen_ginibreInterlaceDomain a).measurableSet
  intro b hb
  dsimp only
  rw [← (hasFDerivAt_ginibreInterlaceChart a b).fderiv,
    abs_det_fderiv_ginibreInterlaceChart a b ha hb]

end NHBandPoisson
