module

public import NHBandPoisson.CrossoverSourceRankOneArcFieldReadout
public import NHBandPoisson.CrossoverSourceCompactChartClosure
public import NHBandPoisson.CrossoverScalarAngularAction

/-! The rank-one decoded regular chart retains the original site
coordinates and has an integer total angular winding. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "G" => ComplexUnitary (Fin 1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "V[" l "]" => (Fin (l+1) × (Fin 1 × Fin 1) → ℝ)

theorem exists_crossoverSourceRankOne_decodedAngles_winding {l : ℕ} (γ : Fin (l+1)→G)
    (hγ : ginibreOrderedFinProduct γ=1) :
    ∃ m : ℤ,(∑ i,crossoverSourceRankOneDecodedAngles γ i)=2*Real.pi*(m:ℝ) := by
  let e : G→*ℂ := Circle.coeHom.comp ginibreRankOneUnitaryCircle.toMonoidHom
  let y := crossoverSourceRankOneDecodedAngles γ
  have hEntry (i : Fin (l+1)) : e (γ i)=Complex.exp ((y i:ℂ)*Complex.I) := by
    change (γ i).val 0 0=_
    have h := Complex.norm_mul_exp_arg_mul_I ((γ i).val 0 0)
    rw [norm_ginibreRankOneUnitary_entry,Complex.ofReal_one,one_mul] at h
    exact h.symm
  have h := congrArg e hγ
  rw [ginibreOrderedFinProduct,map_list_prod,List.map_ofFn,List.prod_ofFn,map_one] at h
  simp_rw [Function.comp_apply,hEntry] at h
  have hExp : Complex.exp (((∑ i,y i:ℝ):ℂ)*Complex.I)=1 := by
    rw [Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    exact h
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hExp
  have hReal : (((∑ i,y i:ℝ):ℂ))=((2*Real.pi*(m:ℝ):ℝ):ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    calc
      _ = (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := hm
      _ = _ := by push_cast; ring
  exact ⟨m,by exact_mod_cast hReal⟩

set_option maxHeartbeats 5500000 in
theorem crossoverSourceRankOne_decodedAngles_eq_coordinate {l : ℕ}
    (X : V[l]) (i : Fin (l+1)) (hX : ‖ginibreCyclicCoordinateMatrix X i‖<Real.pi) :
    let A := ginibreCyclicCoordinateMatrix X i
    crossoverSourceRankOneDecodedAngles (crossoverCompactDecodedChartIncrements X) i=(A 0 0).re ∧
      |crossoverSourceRankOneDecodedAngles (crossoverCompactDecodedChartIncrements X) i|≤‖A‖ := by
  intro A
  let a := (A 0 0).re
  have hHerm : A.IsHermitian := isHermitian_ginibreCyclicCoordinateMatrix X i
  have hReal : A 0 0=(a:ℂ) := by
    have hi := congrArg (fun B : M ↦ (B 0 0).im) hHerm
    change (star (A 0 0)).im=(A 0 0).im at hi
    rw [Complex.star_def,Complex.conj_im] at hi
    apply Complex.ext
    · simp [a]
    · rw [Complex.ofReal_im]
      linarith
  have hA : A=(a:ℂ) • (1:M) := by
    ext j k
    have hj : j=0 := Subsingleton.elim _ _
    have hk : k=0 := Subsingleton.elim _ _
    subst j k
    simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] using hReal
  have hNorm : ‖A‖=|a| := by rw [hA,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have ha : |a|<Real.pi := hNorm ▸ hX
  have hArg : crossoverSourceRankOneDecodedAngles (crossoverCompactDecodedChartIncrements X) i=a := by
    change Complex.arg (ginibreMatrixExponential (Complex.I • A) 0 0)=a
    rw [hA,smul_smul,ginibreMatrixExponential_smul_one_finOne]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
    rw [mul_comm Complex.I,Complex.arg_exp_mul_I,toIocMod_eq_self Real.two_pi_pos]
    exact ⟨(abs_lt.mp ha).1,by linarith only [(abs_lt.mp ha).2]⟩
  exact ⟨hArg, by rw [hArg,hNorm]⟩

theorem exists_crossoverSourceRankOne_regularChart_decodedWinding {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax : qMax<1) :
    ∃ R>0,∀ (l : ℕ) (q : ℝ),q∈Icc (0:ℝ) qMax →
      ∀ (X : V[l]), (∀ i,‖ginibreCyclicCoordinateMatrix X i‖≤R) →
      ∀ (ζ : G→M) (u : Fin (l+1)→G),
        (∀ i,(ζ (u i)).IsHermitian) →
        (∀ i,ginibreMatrixExponential (Complex.I • ζ (u i))=(u i).val) →
        ginibreCyclicCoordinateTransfer (finRotate (l+1)).symm (ginibreAngularIncrementWeight q)
          (1-ginibreAngularIncrementWeight q) X=ginibreCyclicCoordinateEncode (ζ ∘ u) →
        ginibreOrderedFinProduct u=1 →
        let y := crossoverSourceRankOneDecodedAngles (crossoverCompactDecodedChartIncrements X)
        (∀ i,y i=(ginibreCyclicCoordinateMatrix X i 0 0).re ∧ |y i|≤R) ∧
        ∃ m : ℤ,(∑ i,y i)=2*Real.pi*(m:ℝ) := by
  obtain ⟨R,hR,hClosure⟩ := exists_crossoverSourceCompactChart_closure 1 hqMax₀ hqMax
  refine ⟨min R (Real.pi/2),lt_min hR (half_pos Real.pi_pos),?_⟩
  intro l q hq X hX ζ u hHerm hExp hTr hClosed y
  have h := hClosure l q hq X (fun i ↦ (hX i).trans (min_le_left _ _))
    ζ u hHerm hExp hTr hClosed
  refine ⟨?_,exists_crossoverSourceRankOne_decodedAngles_winding _ h⟩
  intro i
  have hi := crossoverSourceRankOne_decodedAngles_eq_coordinate X i
    (((hX i).trans (min_le_right _ _)).trans_lt (half_lt_self Real.pi_pos))
  exact ⟨hi.1,hi.2.trans (hX i)⟩

end NHBandPoisson
