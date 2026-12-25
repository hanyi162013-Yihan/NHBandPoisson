module

public import NHBandPoisson.CrossoverSchurPinRadialEnvelope
public import NHBandPoisson.GinibreWishartOperatorEnergy
public import NHBandPoisson.CrossoverSchurPinRadialPolynomial

/-! The complement of the frame has total rank deficit k. It costs
at most k squared to replace the site weights in the radial envelope
by their uncompressed values. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "T" => Fin (k*l)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ

theorem crossoverSchurPinSiteWeight_le (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (hAll : U*Uᴴ+Q*Qᴴ=1) (i : J) : crossoverSchurPinSiteWeight U i≤k := by
  let E := ginibreRingAmplitudeBlock (k:=k) i
  have he : E.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro p
    change 0≤(if p.1=i then (1:ℂ) else 0)
    split_ifs <;> simp
  have htr : E.trace.re = k := by
    simp only [E,ginibreRingAmplitudeBlock,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,Fintype.sum_prod_type]
    have hs (j : J) : (∑ _ : F, if j=i then (1:ℂ) else 0)=if j=i then (k:ℂ) else 0 := by
      by_cases hh : j=i <;> simp [hh]
    simp only [hs,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Complex.natCast_re]
  have ht {ι : Type} [Fintype ι] (V : Matrix I ι ℂ) : (Vᴴ*E*V).trace=(E*(V*Vᴴ)).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm Vᴴ,Matrix.mul_assoc]
  have h : (Uᴴ*E*U).trace+(Qᴴ*E*Q).trace=E.trace := by rw [ht,ht,← Matrix.trace_add,← Matrix.mul_add,hAll,Matrix.mul_one]
  have hn := (Complex.nonneg_iff.mp (he.conjTranspose_mul_mul_same Q).trace_nonneg).1
  have h' := congrArg Complex.re h
  rw [Complex.add_re,htr] at h'
  change (Uᴴ*E*U).trace.re≤_
  linarith

theorem sum_crossoverSchurPinSiteWeight_radial_excess_le (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (hAll : U*Uᴴ+Q*Qᴴ=1) (hW : (∑ i, crossoverSchurPinSiteWeight U i)=(k*l:ℕ)) (R : J → M)
    (hTube : ∀ i, ‖R i-1‖≤1) :
    (∑ i, crossoverSchurPinSiteWeight U i*(ginibreComplexFrobeniusSq (R i)-(k:ℝ))) ≤
      (k:ℝ)^2+2*k*ginibreWishartFieldCenteredTrace R+(k:ℝ)^2*ginibreWishartFieldClippedOperatorEnergy R := by
  let w := crossoverSchurPinSiteWeight U
  let F₀ (i : J) := ginibreComplexFrobeniusSq (R i)
  have hww : (∑ i, w i*F₀ i) ≤ (k:ℝ)*∑ i, F₀ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (crossoverSchurPinSiteWeight_le Q U hAll i) (ginibreComplexFrobeniusSq_nonneg _)
  have hF (i : J) : ginibreComplexFrobeniusSq (R i-1) ≤ ‖R i-1‖^2*(k:ℝ) := by
    have h := ginibreComplexFrobeniusSq_mul_le (R i-1) (1:M)
    simpa [ginibreComplexFrobeniusSq_eq_trace_re] using h
  have hsum (i : J) : F₀ i ≤ k+2*ginibreWishartCenteredTrace (R i)+‖R i-1‖^2*(k:ℝ) := by
    dsimp [F₀]
    linarith [ginibreComplexFrobeniusSq_eq_centered_radial_energy (R i),hF i]
  have hsum' := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i (_ : i∈Finset.univ) ↦ hsum i)) (Nat.cast_nonneg k)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul] at hsum'
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hW,ginibreWishartFieldCenteredTrace,ginibreWishartFieldClippedOperatorEnergy_eq R hTube,Nat.cast_mul]
  change (∑ i, w i*F₀ i)-_ ≤ _
  push_cast at hsum'
  nlinarith only [hww,hsum']

theorem crossoverSchurPinBlockProduct_le_clipped_radial (hL : 3≤l+1) (z : F → ℂ) (A : M)
    (Q : Matrix I F ℂ) (U : Matrix I T ℂ) (R : J → M) (Y : J → ComplexUnitary F)
    (hU : Uᴴ*U=1) (hAll : U*Uᴴ+Q*Qᴴ=1)
    (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    {η : ℝ} (hCap : η^2≤Real.exp (-1)) (hTube : ∀ i, ‖R i-1‖≤1) :
    crossoverSchurPinBlockProduct (crossoverSchurPinSpecialMatrix z A Q U R Y) η ≤
      Real.exp ((k:ℝ)^2+2*k*ginibreWishartFieldCenteredTrace R+(k:ℝ)^2*ginibreWishartFieldClippedOperatorEnergy R) := by
  have hS := (crossoverSchurPin_frame_weights hL Q U hU hCov).2.1
  have hW : (∑ i, crossoverSchurPinSiteWeight U i)=(k*l:ℕ) := by
    simp only [crossoverSchurPinSiteWeight,← Complex.re_sum,← Matrix.trace_sum,hS,Matrix.trace_one,Fintype.card_fin,Complex.natCast_re]
  exact (crossoverSchurPinBlockProduct_le_radial_excess hL z A Q U R Y hU hCov hCap).trans
    (Real.exp_le_exp.mpr (sum_crossoverSchurPinSiteWeight_radial_excess_le Q U hAll hW R hTube))

end NHBandPoisson
