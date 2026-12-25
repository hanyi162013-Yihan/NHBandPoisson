module

public import NHBandPoisson.CrossoverFreeCholeskyDisjointIntervals
public import NHBandPoisson.CrossoverFreeCholeskyAnchor

/-! The terminal Cholesky laws compose by triangular matrix
multiplication over adjacent time intervals. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverFreeCholeskyTerminalLaw {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    ProbabilityMeasure M[k+1] :=
  (crossoverFreeCholeskyState hT v k).map (fun x ↦ x.2 1)

theorem crossoverFreeCholeskyTerminalLaw_split {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ)
    (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let hL : 0<T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    let hR : 0<T*(1-(u:ℝ)) := mul_pos hT (sub_pos.mpr hu₁)
    crossoverFreeCholeskyTerminalLaw hT v k=
      ((crossoverFreeCholeskyTerminalLaw hL v k).prod (crossoverFreeCholeskyTerminalLaw hR v k)).map
        (fun p : M[k+1]×M[k+1] ↦ p.1*p.2) := by
  intro hL hR
  let A := crossoverCholeskyStateRebase (k+1) 0 (crossoverAffineTime 0 u hu₀.le)
  let B := crossoverCholeskyStateRebase (k+1) u (crossoverAffineTime u 1 hu₁.le)
  let F (x : X[k+1]) : M[k+1] := x.2 1
  let G (x : X[k+1]) := (A x,B x)
  let H (p : X[k+1]×X[k+1]) := (F p.1,F p.2)
  let Mul (p : M[k+1]×M[k+1]) := p.1*p.2
  let μ := (crossoverFreeCholeskyState hT v k:Measure X[k+1])
  let μL := (crossoverFreeCholeskyState hL v k:Measure X[k+1])
  let μR := (crossoverFreeCholeskyState hR v k:Measure X[k+1])
  have hF : Measurable F := ((continuous_eval_const (1:unitInterval)).comp continuous_snd).measurable
  have hG : Measurable G := ((continuous_crossoverCholeskyStateRebase (k+1) 0 _).prodMk
    (continuous_crossoverCholeskyStateRebase (k+1) u _)).measurable
  have hH : Measurable H := hF.prodMap hF
  have hM : Measurable Mul := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Mul,Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ ↦ measurable_fst.eval_matrix.mul measurable_snd.eval_matrix
  have hCross : μ.map G=μL.prod μR := by
    simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
      congrArg (fun p : ProbabilityMeasure (X[k+1]×X[k+1]) ↦ (p:Measure (X[k+1]×X[k+1])))
        (crossoverFreeCholeskyState_disjoint_affine_rebase hT v k 0 u u 1 hu₀ hu₁ le_rfl)
  have hEq : F=ᵐ[μ] Mul ∘ H ∘ G := by
    filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k,ae_crossoverFreeCholeskyState_atIdentity hT v k] with x hx hInit
    let J (s : unitInterval) : M[k+1] := crossoverPositiveShearPathWeight (k+1) (x,s)
    have hZero : J 0=1 := by
      change crossoverPositiveShearPathWeight (k+1) (x,0)=1
      rw [hx 0]
      exact hInit.2
    have hUnit : IsUnit (J u).det := isUnit_det_crossoverPositiveShearPathWeight (k+1) (x,u)
    change F x=((J 0)⁻¹*J (crossoverAffineTime 0 u hu₀.le 1))*
      ((J u)⁻¹*J (crossoverAffineTime u 1 hu₁.le 1))
    rw [crossoverAffineTime_one,crossoverAffineTime_one,hZero,inv_one,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hUnit,Matrix.one_mul]
    exact (hx 1).symm
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverFreeCholeskyTerminalLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change μ.map F=((μL.map F).prod (μR.map F)).map Mul
  rw [Measure.map_prod_map _ _ hF hF,← hCross]
  change μ.map F=((μ.map G).map H).map Mul
  rw [Measure.map_map hH hG,Measure.map_map hM (hH.comp hG)]
  exact Measure.map_congr hEq

theorem crossoverFreeCholeskyTerminalLaw_semigroup {S T : ℝ} (hS : 0<S) (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyTerminalLaw (add_pos hS hT) v k=
      ((crossoverFreeCholeskyTerminalLaw hS v k).prod (crossoverFreeCholeskyTerminalLaw hT v k)).map
        (fun p : M[k+1]×M[k+1] ↦ p.1*p.2) := by
  have hST := add_pos hS hT
  let u : unitInterval := ⟨S/(S+T),(div_pos hS hST).le,
    (div_le_one₀ hST).mpr (le_add_of_nonneg_right hT.le)⟩
  have hu₀ : 0<u := div_pos hS hST
  have hu₁ : u<1 := (div_lt_one₀ hST).mpr (lt_add_of_pos_right _ hT)
  have hL : (S+T)*((u:ℝ)-0)=S := by
    change (S+T)*(S/(S+T)-0)=S
    rw [sub_zero,mul_div_cancel₀ _ hST.ne']
  have hR : (S+T)*(1-(u:ℝ))=T := by
    change (S+T)*(1-S/(S+T))=T
    field_simp
    ring
  have h := crossoverFreeCholeskyTerminalLaw_split hST v k u hu₀ hu₁
  have hLeft : crossoverFreeCholeskyTerminalLaw (mul_pos hST (sub_pos.mpr hu₀)) v k=
      crossoverFreeCholeskyTerminalLaw hS v k := by congr 1
  have hRight : crossoverFreeCholeskyTerminalLaw (mul_pos hST (sub_pos.mpr hu₁)) v k=
      crossoverFreeCholeskyTerminalLaw hT v k := by congr 1
  rw [← hLeft,← hRight]
  exact h

end NHBandPoisson
