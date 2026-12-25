module

public import NHBandPoisson.CrossoverConeGramGeneratorAxes
public import NHBandPoisson.CrossoverConeSpectralEulerSmooth
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The full matrix generator in Gram coordinates. Its first-order
part becomes a scalar multiple of the starting positive matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverConeGramAxisDirection {k : ℕ} : K[k] → M[k]
  | .inl i => crossoverConeGramDiagonalDirection i
  | .inr (.inl p) => crossoverConeGramShearDirection p 0
  | .inr (.inr p) => crossoverConeGramShearDirection p 1

def crossoverConeGramAxisCurvature {k : ℕ} : K[k] → M[k]
  | .inl i => crossoverConeGramDiagonalDirection i
  | .inr (.inl p) => crossoverConeGramDiagonalDirection p.2.val
  | .inr (.inr p) => crossoverConeGramDiagonalDirection p.2.val

def crossoverConeFactorCongruence {k : ℕ} (A : M[k]) : M[k] →L[ℝ] M[k] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ (A * B) * Aᴴ
      map_add' := by simp only [mul_add,add_mul,implies_true]
      map_smul' := by simp only [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
        RingHom.id_apply,implies_true] }

def crossoverConeFactorGramChart {k : ℕ} (A : M[k]) (u : E[k]) : M[k] :=
  crossoverConeFactorCongruence A (crossoverConeDiagonalIncrementGram 0 (WithLp.ofLp u))

theorem contDiff_crossoverConeFactorGramChart {k : ℕ} (A : M[k+1]) (n : ℕ∞ω) :
    ContDiff ℝ n (crossoverConeFactorGramChart A) :=
  (crossoverConeFactorCongruence A).contDiff.comp
    ((contDiff_crossoverConeDiagonalIncrementGram n 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).toContinuousLinearMap.contDiff)

theorem crossoverConeFactorGramChart_zero {k : ℕ} (A : M[k+1]) :
    crossoverConeFactorGramChart A 0 = A*Aᴴ := by
  change (A * crossoverConeDiagonalIncrementGram (0 : Fin (k+1) → ℝ) 0) * Aᴴ = _
  rw [crossoverConeDiagonalIncrementGram_zero]
  simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one,mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem crossoverConeGramAxis_inner_derivatives {k : ℕ} (d : K[k]) :
    let φ (t : ℝ) := crossoverConeDiagonalIncrementGram (0 : Fin k → ℝ) (Pi.single d t)
    HasDerivAt φ (crossoverConeGramAxisDirection d) 0 ∧
      HasDerivAt (deriv φ) (crossoverConeGramAxisCurvature d) 0 := by
  intro φ
  have hShear (p : FlagLowerEntry k) (a : Fin 2) :
      let ψ (t : ℝ) := crossoverConeDiagonalIncrementGram (0 : Fin k → ℝ)
        (Pi.single (crossoverCholeskyShearAxisLabel p a) t)
      HasDerivAt ψ (crossoverConeGramShearDirection p a) 0 ∧
        HasDerivAt (deriv ψ) (crossoverConeGramDiagonalDirection p.2.val) 0 := by
    intro ψ
    let V := crossoverConeGramShearDirection p a
    let W := crossoverConeGramDiagonalDirection p.2.val
    have hD (t : ℝ) : HasDerivAt ψ (V + t • W) t := by
      have hSq : HasDerivAt (fun s : ℝ ↦ s^2/2) t t := by
        convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> norm_num [id]
      have h := (((hasDerivAt_id t).smul_const V).const_add (1:M[k])).add (hSq.smul_const W)
      convert h using 1 <;> try rfl
      · funext u
        exact crossoverConeDiagonalIncrementGram_zero_log_shear_axis p a u
      · rw [one_smul]
    constructor
    · simpa only [zero_smul,add_zero,V] using hD 0
    · have hEq : deriv ψ = fun t ↦ V + t • W := funext fun t ↦ (hD t).deriv
      rw [hEq]
      simpa only [id_eq,one_smul,W] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add V
  rcases d with i | (p | p)
  · let V := crossoverConeGramDiagonalDirection i
    have hD (t : ℝ) : HasDerivAt φ (Real.exp t • V) t := by
      have h := (((Real.hasDerivAt_exp t).sub_const 1).smul_const V).const_add (1:M[k])
      simpa only [id_eq,φ,V,crossoverConeDiagonalIncrementGram_zero_log_diagonal_axis] using h
    constructor
    · simpa only [Real.exp_zero,one_smul,V,crossoverConeGramAxisDirection] using hD 0
    · have hEq : deriv φ = fun t ↦ Real.exp t • V := funext fun t ↦ (hD t).deriv
      rw [hEq]
      simpa only [id_eq,Real.exp_zero,one_smul,V,crossoverConeGramAxisCurvature] using
        (Real.hasDerivAt_exp 0).smul_const V
  · simpa only [φ,crossoverCholeskyShearAxisLabel,ite_true,crossoverConeGramAxisDirection,
      crossoverConeGramAxisCurvature] using hShear p 0
  · simpa only [φ,crossoverCholeskyShearAxisLabel,show (1:Fin 2) ≠ 0 by decide,ite_false,
      crossoverConeGramAxisDirection,crossoverConeGramAxisCurvature] using hShear p 1

set_option backward.isDefEq.respectTransparency false in
private theorem deriv₂_crossoverConeFactorGramTest {k : ℕ} (A : M[k+1]) (g : M[k+1] → ℝ)
    (hg : ContDiff ℝ 3 g) (d : K[k+1]) :
    let φ (t : ℝ) := g (crossoverConeFactorGramChart A (PiLp.single 2 d t))
    let P := A*Aᴴ
    let L := crossoverConeFactorCongruence A
    let V := L (crossoverConeGramAxisDirection d)
    let W := L (crossoverConeGramAxisCurvature d)
    deriv φ 0 = fderiv ℝ g P V ∧
      deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ g) P V V + fderiv ℝ g P W := by
  intro φ P L V W
  let ψ (t : ℝ) := crossoverConeDiagonalIncrementGram (0 : Fin (k+1) → ℝ) (Pi.single d t)
  let F (t : ℝ) := L (ψ t)
  have hψ : ContDiff ℝ 3 ψ :=
    (contDiff_crossoverConeDiagonalIncrementGram 3 0).comp
      (contDiff_pi.mpr fun j ↦ by
        by_cases h : d = j
        · subst j
          simp only [Pi.single_eq_same]
          exact contDiff_id
        · simpa [h] using (contDiff_const : ContDiff ℝ 3 (fun _ : ℝ ↦ (0:ℝ))))
  have hF (t : ℝ) : HasDerivAt F (L (deriv ψ t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t ((hψ.differentiable (by norm_num) t).hasDerivAt)
  have hEq : deriv φ = fun t ↦ fderiv ℝ g (F t) (L (deriv ψ t)) := by
    funext t
    exact ((hg.differentiable (by norm_num) (F t)).hasFDerivAt.comp_hasDerivAt t (hF t)).deriv
  have h₀ : F 0 = P := by
    unfold F ψ
    rw [Pi.single_zero,crossoverConeDiagonalIncrementGram_zero]
    change (A * Matrix.diagonal (fun i : Fin (k+1) ↦ (Real.exp ((0 : Fin (k+1) → ℝ) i) : ℂ))) * Aᴴ = _
    simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one,mul_one,P]
  have hAxes := crossoverConeGramAxis_inner_derivatives d
  have hF₀ : HasDerivAt F V 0 := L.hasFDerivAt.comp_hasDerivAt 0 hAxes.1
  have hL₂ : HasDerivAt (fun t ↦ L (deriv ψ t)) W 0 := L.hasFDerivAt.comp_hasDerivAt 0 hAxes.2
  have hDiff : DifferentiableAt ℝ (fderiv ℝ g) P :=
    (hg.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) P
  have hC : HasDerivAt (fun t ↦ fderiv ℝ g (F t)) (fderiv ℝ (fderiv ℝ g) P V) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ g) 0 hF₀ h₀.symm
  rw [hEq]
  have hv : L (deriv ψ 0) = V := congrArg L hAxes.1.deriv
  refine ⟨?_,?_⟩
  · change fderiv ℝ g (F 0) (L (deriv ψ 0)) = _
    rw [h₀,hv]
  · simpa only [h₀,hv] using (hC.clm_apply hL₂).deriv

/-! The deterministic expression below is the coordinate generator of
the pullback of a smooth observable under the factor Gram chart. -/

set_option maxHeartbeats 2400000 in
theorem crossoverCholeskyEulerGenerator_coneFactorGramChart {k : ℕ} (A : M[k+1])
    (g : M[k+1] → ℝ) (hg : ContDiff ℝ 3 g) :
    let F := g ∘ crossoverConeFactorGramChart A
    let e (d : K[k+1]) := (PiLp.single 2 d 1 : E[k+1])
    let a : E[k+1] := WithLp.toLp 2 (fun d ↦ fderiv ℝ F 0 (e d))
    let Q : Matrix K[k+1] K[k+1] ℝ := fun d j ↦ fderiv ℝ (fderiv ℝ F) 0 (e d) (e j)
    let P := A*Aᴴ
    let V (d : K[k+1]) := crossoverConeFactorCongruence A (crossoverConeGramAxisDirection d)
    crossoverCholeskyEulerGenerator (k+1) a Q =
      (1/2:ℝ)*(∑ d : K[k+1], fderiv ℝ (fderiv ℝ g) P (V d) (V d)) +
        ((k+1:ℕ):ℝ)/2 * fderiv ℝ g P P := by
  intro F e a Q P V
  have hF : ContDiff ℝ 3 F := hg.comp (contDiff_crossoverConeFactorGramChart A 3)
  let W (d : K[k+1]) := crossoverConeFactorCongruence A (crossoverConeGramAxisCurvature d)
  let D := fderiv ℝ g P
  let H := fderiv ℝ (fderiv ℝ g) P
  have hAxis (d : K[k+1]) : a d = D (V d) ∧ Q d d = H (V d) (V d) + D (W d) := by
    let L : ℝ →L[ℝ] E[k+1] := (ContinuousLinearMap.id ℝ ℝ).smulRight (e d)
    have hL (t : ℝ) : L t = PiLp.single 2 d t := by
      ext j
      by_cases hj : d = j <;> simp [L,e,hj]
    have h₁ : L 1 = e d := hL 1
    have h₀ : L 0 = 0 := L.map_zero
    have hD := deriv₂_crossoverConeFactorGramTest A g hg d
    change deriv (fun t ↦ F (PiLp.single 2 d t)) 0 = D (V d) ∧
      deriv (deriv fun t ↦ F (PiLp.single 2 d t)) 0 = H (V d) (V d) + D (W d) at hD
    simp_rw [← hL] at hD
    change deriv (F ∘ L) 0 = _ ∧ deriv (deriv (F ∘ L)) 0 = _ at hD
    have hLinear := (hF.differentiable (by norm_num) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
      L.hasDerivAt h₀.symm
    rw [h₁] at hLinear
    have hSecond : deriv (deriv (F ∘ L)) 0 = Q d d := by
      rw [← show iteratedDeriv 2 (F ∘ L) = deriv (deriv (F ∘ L)) from by
        rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one],iteratedDeriv_eq_iteratedFDeriv,
        L.iteratedFDeriv_comp_right hF 0 (by norm_num)]
      change iteratedFDeriv ℝ 2 F (L 0) (fun _ ↦ L 1) = _
      rw [iteratedFDeriv_two_apply,h₀,h₁]
    exact ⟨hLinear.deriv.symm.trans hD.1,hSecond.symm.trans hD.2⟩
  let γ (i : Fin (k+1)) := D (crossoverConeFactorCongruence A (crossoverConeGramDiagonalDirection i))
  have hDrift :
      (1/2:ℝ)*(∑ d : K[k+1], (D (W d) + crossoverCholeskyFlowDivergence (k+1) d * D (V d))) =
        ((k+1:ℕ):ℝ)/2 * D P := by
    have hSum : (∑ i, γ i) = D P := by
      unfold γ crossoverConeGramDiagonalDirection
      rw [← map_sum,← map_sum,Matrix.sum_single_one]
      change D ((A*1)*Aᴴ) = D P
      rw [mul_one]
    rw [← hSum,Fintype.sum_sum_type,Fintype.sum_sum_type]
    change (1/2:ℝ)*((∑ i : Fin (k+1), (γ i + crossoverCholeskyFlowDivergence (k+1) (.inl i)*γ i)) +
      ((∑ p : FlagLowerEntry (k+1), (γ p.2.val + 0*D (V (.inr (.inl p))))) +
        ∑ p : FlagLowerEntry (k+1), (γ p.2.val + 0*D (V (.inr (.inr p)))))) = _
    simp only [zero_mul,add_zero,← two_mul,← one_add_mul]
    exact crossoverConeGramGenerator_drift_cancellation γ
  unfold crossoverCholeskyEulerGenerator
  simp_rw [fun d ↦ (hAxis d).1,fun d ↦ (hAxis d).2]
  simp_rw [add_assoc]
  rw [Finset.sum_add_distrib,mul_add,hDrift]

end NHBandPoisson
