module

public import NHBandPoisson.GinibreOrbitalHaarBlock
public import NHBandPoisson.GinibreOrbitalDeterminantRecursion

/-! The Haar average over the stabilizer reduces the integrand to the orbital integral of the corner. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {K : Type*} [Fintype K] [DecidableEq K]

theorem ginibreOrbitalRealWeight_shiftSecond (a x : K → ℝ) (u : ComplexUnitary K) (c : ℝ) :
    ginibreOrbitalRealWeight a x u =
      Real.exp (c*(∑ i, a i))*ginibreOrbitalRealWeight a (fun i ↦ x i-c) u := by
  let d (z : K → ℝ) := Matrix.diagonal (fun i ↦ (z i:ℂ))
  let C := u.valᴴ*d a*u.val
  have hD : d (fun i ↦ x i-c) = d x-(c:ℂ) • (1 : Matrix K K ℂ) := by
    ext i j
    by_cases hij : i=j <;>
      simp [d,Matrix.diagonal_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,hij]
  have hC : C.trace=((∑ i, a i:ℝ):ℂ) := by
    unfold C
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,complexUnitary_mul_conjTranspose,Matrix.one_mul]
    exact (Matrix.trace_diagonal _).trans (Complex.ofReal_sum _ _).symm
  have hS : (C*d (fun i ↦ x i-c)).trace = (C*d x).trace-((c*∑ i, a i:ℝ):ℂ) := by
    rw [hD,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,hC,
      smul_eq_mul,Complex.ofReal_mul]
  change Real.exp (C*d x).trace.re =
    Real.exp (c*(∑ i, a i))*Real.exp (C*d (fun i ↦ x i-c)).trace.re
  rw [hS,Complex.sub_re,Complex.ofReal_re,← Real.exp_add]
  congr 1
  ring

variable {n : ℕ}
local notation "I" => Fin n
local notation "J" => I ⊕ Fin 1
local notation "S" => Fin (n+1)
local notation "U" => ComplexUnitary J
local notation "V" => ComplexUnitary I

theorem ginibreOrbitalRealWeight_corner (a x : S → ℝ) (u : U) (b : I → ℝ)
    (q : V) (hq : ginibreOrbitalCorner a u=
      q.val*Matrix.diagonal (fun i ↦ (b i:ℂ))*q.valᴴ) (v : V) :
    ginibreOrbitalRealWeight (a ∘ (finSumFinEquiv : J ≃ S)) (x ∘ (finSumFinEquiv : J ≃ S))
        (u*ginibreOrbitalBlockUnitary v) =
      Real.exp (x (Fin.last n)*(∑ i, a i)) *
        ginibreOrbitalRealWeight b (ginibreOrbitalShiftLast x) (q⁻¹*v) := by
  let e : J ≃ S := finSumFinEquiv
  let s (i : S) := x i-x (Fin.last n)
  let C := ginibreOrbitalCornerFull a u
  let w := ginibreOrbitalBlockUnitary v
  have hSum : (∑ i : J, (a ∘ e) i)=∑ i, a i :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hM : (u*w).valᴴ*Matrix.diagonal (fun i : J ↦ (a (e i):ℂ))*(u*w).val =
      w.valᴴ*C*w.val := by
    change (u.val*w.val)ᴴ*Matrix.diagonal (fun i : J ↦ (a (e i):ℂ))*(u.val*w.val)=_
    simp [C,ginibreOrbitalCornerFull,Matrix.conjTranspose_mul,Matrix.mul_assoc,e]
  have hQ : v.valᴴ*C.toBlocks₁₁*v.val =
      (q⁻¹*v).valᴴ*Matrix.diagonal (fun i ↦ (b i:ℂ))*(q⁻¹*v).val := by
    change v.valᴴ*ginibreOrbitalCorner a u*v.val =
      (q.valᴴ*v.val)ᴴ*Matrix.diagonal (fun i ↦ (b i:ℂ))*(q.valᴴ*v.val)
    rw [hq,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hExp :
      ginibrePairedOrbitalExponent (fun i : J ↦ (a (e i):ℂ)) (fun i : J ↦ (s (e i):ℂ)) (u*w) =
      ginibrePairedOrbitalExponent (fun i : I ↦ (b i:ℂ)) (fun i : I ↦ (ginibreOrbitalShiftLast x i:ℂ)) (q⁻¹*v) := by
    unfold ginibrePairedOrbitalExponent
    rw [hM]
    change (_*Matrix.diagonal (fun i : J ↦ (s (finSumFinEquiv i):ℂ))).trace=_
    rw [trace_ginibreOrbitalDiagonalPairBlock]
    change (((ginibreOrbitalBlockUnitary v).valᴴ*C*(ginibreOrbitalBlockUnitary v).val).toBlocks₁₁*
      Matrix.diagonal (fun i : I ↦ (s i.castSucc:ℂ))).trace + _=_
    rw [ginibreOrbitalBlockUnitary_conj_blocks]
    simp only [Matrix.toBlocks_fromBlocks₁₁,s,sub_self,Complex.ofReal_zero,mul_zero,add_zero]
    rw [hQ]
    rfl
  change ginibreOrbitalRealWeight (a ∘ e) (x ∘ e) (u*w)=_
  rw [ginibreOrbitalRealWeight_shiftSecond _ _ _ (x (Fin.last n)),hSum]
  exact congrArg (fun t ↦ Real.exp (x (Fin.last n)*(∑ i, a i))*Real.exp t.re) hExp

theorem integral_ginibreOrbitalRealWeight_corner (a x : S → ℝ) (u : U) (b : I → ℝ)
    (q : V) (hq : ginibreOrbitalCorner a u=
      q.val*Matrix.diagonal (fun i ↦ (b i:ℂ))*q.valᴴ) :
    (∫ v, ginibreOrbitalRealWeight (a ∘ (finSumFinEquiv : J ≃ S)) (x ∘ (finSumFinEquiv : J ≃ S))
        (u*ginibreOrbitalBlockUnitary v) ∂complexUnitaryHaar I) =
      Real.exp (x (Fin.last n)*(∑ i, a i))*ginibreOrbitalRealIntegral b (ginibreOrbitalShiftLast x) := by
  simp_rw [ginibreOrbitalRealWeight_corner a x u b q hq]
  rw [integral_const_mul,integral_mul_left_eq_self]
  rfl

end NHBandPoisson
