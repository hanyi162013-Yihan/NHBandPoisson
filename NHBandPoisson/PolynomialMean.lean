module

public import NHBandPoisson.VectorPolynomialInterpolation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Algebra.Polynomial.BigOperators

/-! A bounded-degree polynomial identity survives integration. Integrability
at the interpolation nodes is enough to construct the averaged polynomial. -/

@[expose] public section

open Set MeasureTheory Polynomial
open scoped Polynomial

namespace NHBandPoisson

theorem vectorPolynomialEval_coeff {p : ℂ[X]} {D : ℕ} (hD : p.natDegree≤D) (z : ℂ) :
    vectorPolynomialEval (fun i : Fin (D+1) ↦ p.coeff i.val) z=p.eval z := by
  have he := congrArg (evalRingHom z) (p.as_sum_range' (D+1) (by omega))
  simp only [map_sum,coe_evalRingHom,eval_monomial] at he
  unfold vectorPolynomialEval
  simp only [smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ z^k * p.coeff k) (D+1),he]
  exact Finset.sum_congr rfl (fun k _ ↦ mul_comm _ _)

theorem exists_polynomial_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D : ℕ} (S : Set ℂ) (w : Fin (D+1) → ℂ) (hw : Function.Injective w) (hwS : ∀ i, w i∈S)
    (f : Ω → ℂ → ℂ) (hInt : ∀ i, Integrable (fun ω ↦ f ω (w i)) μ)
    (hPoly : ∀ ω, ∃ p : ℂ[X], p.natDegree≤D ∧ ∀ z∈S, p.eval z=f ω z) :
    ∃ p : ℂ[X], p.natDegree≤D ∧ ∀ z∈S, p.eval z=∫ ω, f ω z ∂μ := by
  let L (i : Fin (D+1)) : ℂ[X] := Lagrange.basis Finset.univ w i
  let P := ∑ i, C (∫ ω, f ω (w i) ∂μ)*L i
  have hL (i : Fin (D+1)) : (L i).natDegree=D := by
    dsimp only [L]
    rw [Lagrange.natDegree_basis hw.injOn (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  refine ⟨P,natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ ?_),fun z hz ↦ ?_⟩
  · exact natDegree_mul_le.trans (by rw [natDegree_C,hL,zero_add])
  · have hF (ω : Ω) : f ω z=∑ i, (L i).eval z • f ω (w i) := by
      obtain ⟨p,hp,hEval⟩ := hPoly ω
      rw [← hEval z hz,← vectorPolynomialEval_coeff hp,
        vectorPolynomialEval_eq_lagrange _ w hw z]
      apply Finset.sum_congr rfl
      intro i _
      rw [vectorPolynomialEval_coeff hp,hEval _ (hwS i)]
    simp only [P,eval_finsetSum,eval_mul,eval_C]
    rw [show (∫ ω, f ω z ∂μ) = ∫ ω, ∑ i, (L i).eval z • f ω (w i) ∂μ from integral_congr_ae (ae_of_all _ hF)]
    rw [integral_finsetSum Finset.univ (f := fun i ω ↦ (L i).eval z • f ω (w i))
      (fun i _ ↦ (hInt i).smul ((L i).eval z))]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ∫ ω, (L i).eval z • f ω (w i) ∂μ
    rw [integral_smul,smul_eq_mul,mul_comm]

theorem exists_polynomial_integral_realInterval {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : ℕ) (f : Ω → ℝ → ℂ)
    (hInt : ∀ s∈Icc (0:ℝ) 1, Integrable (fun ω ↦ f ω s) μ)
    (hPoly : ∀ ω, ∃ p : ℂ[X], p.natDegree≤D ∧ ∀ s∈Icc (0:ℝ) 1, p.eval (s:ℂ)=f ω s) :
    ∃ p : ℂ[X], p.natDegree≤D ∧ ∀ s∈Icc (0:ℝ) 1, p.eval (s:ℂ)=∫ ω, f ω s ∂μ := by
  let S : Set ℂ := Complex.ofReal '' Icc (0:ℝ) 1
  let x (i : Fin (D+1)) : ℝ := (i.val:ℝ)/(D+1)
  let w (i : Fin (D+1)) : ℂ := x i
  have hden : 0<(D+1:ℝ) := by positivity
  have hx (i : Fin (D+1)) : x i∈Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by positivity) hden.le,(div_le_one hden).mpr ?_⟩
    exact_mod_cast i.isLt.le
  have hw : Function.Injective w := by
    intro i j h
    have h' : x i=x j := Complex.ofReal_injective h
    have hc : (i.val:ℝ)=(j.val:ℝ) := (div_left_inj' hden.ne').mp h'
    exact Fin.ext (by exact_mod_cast hc)
  let g (ω : Ω) (z : ℂ) := f ω z.re
  obtain ⟨p,hD,hEval⟩ := exists_polynomial_integral μ S w hw (fun i ↦ ⟨x i,hx i,rfl⟩) g
    (fun i ↦ by simpa [g,w] using hInt (x i) (hx i)) (fun ω ↦ by
      obtain ⟨p,hp,he⟩ := hPoly ω
      refine ⟨p,hp,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      simpa [g] using he s hs)
  exact ⟨p,hD,fun s hs ↦ by simpa [g] using hEval (s:ℂ) ⟨s,hs,rfl⟩⟩

end NHBandPoisson
