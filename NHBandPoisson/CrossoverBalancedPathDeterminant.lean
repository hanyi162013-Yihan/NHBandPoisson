module

public import NHBandPoisson.CrossoverBalancedCausalEuler
public import NHBandPoisson.CrossoverBlockEulerResponseLimit
public import NHBandPoisson.CrossoverVolterraResponse

/-! The ideal balanced causal determinant converges to the physical
path determinant with the coefficient and tensor weights of the path equation. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "H" => Matrix P P ℂ
local notation "B" => P⊕P
local notation "A" => Matrix B B ℂ
local notation "J" => Icc (0:ℝ) 1
local notation "d" => Fintype.card B
local notation "T" => Matrix (Fin d) (Fin d) ℂ

theorem det_crossoverBlockEulerBorder_congr {r n : ℕ}
    (L E L' E' : ℕ→Matrix (Fin r) (Fin r) ℂ)
    (hL : ∀ i<n,L i=L' i) (hE : ∀ i<n,E i=E' i) :
    (crossoverBlockEulerBorder L E n).det=(crossoverBlockEulerBorder L' E' n).det := by
  congr 1
  ext (i|i) (j|j)
  · simp only [crossoverBlockEulerBorder,Matrix.fromBlocks_apply₁₁,Matrix.add_apply,
      crossoverArcCausalGridKernel,hL _ (ofLex j).1.isLt]
  · rfl
  · simp only [crossoverBlockEulerBorder,Matrix.fromBlocks_apply₂₁,crossoverArcCausalGridOutput,
      hE _ (ofLex j).1.isLt]
  · rfl

set_option maxHeartbeats 2600000 in
theorem tendsto_det_crossoverBalancedCausalBorder {τ : ℝ} (hk : 0<k)
    (D Z : M) (F₀ : ℝ→M) (U : ℝ→ComplexUnitary F) (Φ : ℝ→A)
    (hSol : CrossoverPathSolves τ D Z F₀ U Φ) (hΦ : Continuous Φ)
    (hC : Continuous (fun s ↦ crossoverPathCoefficient τ D Z (F₀ s) (U s)))
    (hW : Continuous (fun s ↦ Matrix.fromBlocks
      (crossoverPositiveTensor (F₀ s) (U s)) 0 0 (crossoverInverseTensor (F₀ s) (U s)))) :
    let X := crossoverTensorSource D Z
    let P₀ (n : ℕ) (i : Fin (n+1)) :=
      crossoverPositiveTensor (F₀ (crossoverArcMeshTime n i.val)) (U (crossoverArcMeshTime n i.val))
    let Q₀ (n : ℕ) (i : Fin (n+1)) :=
      crossoverInverseTensor (F₀ (crossoverArcMeshTime n i.val)) (U (crossoverArcMeshTime n i.val))
    let c := (Real.sqrt (crossoverBrownianTime τ):ℂ)
    Tendsto (fun n : ℕ ↦
      (Matrix.fromBlocks
        (1+crossoverBalancedCausalKernel X (P₀ n) (Q₀ n) (((1/(n+1):ℝ):ℂ)*c))
        (crossoverBalancedCutColumns (L:=n+1) (k:=k))
        (crossoverBalancedCutReadout (P₀ n) (Q₀ n) ((1/(n+1):ℝ):ℂ)) (0:Matrix B B ℂ)).det)
      atTop (𝓝 (crossoverPathDeterminant F₀ U Φ)) := by
  intro X P₀ Q₀ c
  let _ : Nonempty F := ⟨⟨0,hk⟩⟩
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let e := (Fintype.equivFin B).symm
  let toT : A →L[ℂ] T :=
    ({ toFun := fun A₀ ↦ A₀.submatrix e e
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : A →ₗ[ℂ] T).toContinuousLinearMap
  let C (t : ℝ) := crossoverPathCoefficient τ D Z (F₀ t) (U t)
  let W (t : ℝ) : A := Matrix.fromBlocks (crossoverPositiveTensor (F₀ t) (U t)) 0 0
    (crossoverInverseTensor (F₀ t) (U t))
  let S := crossoverCausalSign k
  let Φ₀ (t : ℝ) := S*Φ t*S
  let Cf (t : ℝ) := toT (-C t)
  let Wf (t : ℝ) := toT (W t)
  let Φf (t : ℝ) := toT (Φ₀ t)
  have hc' : Continuous Cf := toT.continuous.comp hC.neg
  have hw' : Continuous Wf := toT.continuous.comp hW
  have hΦ₀ : Continuous Φ₀ := (continuous_const.mul hΦ).mul continuous_const
  have hΦf : Continuous Φf := toT.continuous.comp hΦ₀
  have hMul (A₀ B₀ : A) : toT (A₀*B₀)=toT A₀*toT B₀ :=
    (Matrix.submatrix_mul_equiv A₀ B₀ e e e).symm
  have hOne : toT (1:A)=1 := Matrix.submatrix_one_equiv e
  have hSol₀ (t : ℝ) (ht : t∈J) : Φ₀ t=1+∫ s in (0:ℝ)..t,(-C s)*Φ₀ s := by
    have h := crossoverCausal_response_integral τ D Z F₀ U Φ hSol hC.continuousOn 1 t ht
    simpa only [Φ₀,S,C,Matrix.mul_one,Matrix.neg_mul,intervalIntegral.integral_neg,
      sub_eq_add_neg] using h
  have hSol' (t : ℝ) (ht : t∈J) :
      Φf t=1+∫ s in (0:ℝ)..t,Cf s*Φf s := by
    have hI : IntervalIntegrable (fun s ↦ (-C s)*Φ₀ s) volume 0 t :=
      (hC.neg.mul hΦ₀).intervalIntegrable _ _
    have h := congrArg toT (hSol₀ t ht)
    rw [map_add,hOne] at h
    calc
      Φf t=1+toT (∫ s in (0:ℝ)..t,(-C s)*Φ₀ s) := h
      _ = 1+(∫ s in (0:ℝ)..t,toT ((-C s)*Φ₀ s)) :=
        congrArg (1+·) (toT.intervalIntegral_comp_comm hI).symm
      _ = _ := by simp only [hMul,Cf,Φf]
  have hLim := tendsto_det_crossoverBlockEulerBorder Cf Wf Φf hc' hw' hΦf hSol'
  let δ (n : ℕ) := (1/(n+1):ℝ)
  have hCₙ (n j : ℕ) (hj : j<n+1) :
      crossoverBalancedCausalStep X (P₀ n) (Q₀ n) (((δ n):ℂ)*c) j=
        δ n • Cf (crossoverArcMeshTime n j) := by
    unfold crossoverBalancedCausalStep
    rw [dite_eq_left hj]
    let s := crossoverArcMeshTime n j
    let A₀ := Matrix.fromBlocks (0:H) (X*Q₀ n ⟨j,hj⟩) (Xᴴ*P₀ n ⟨j,hj⟩) 0
    have hA : C s=c • A₀ := rfl
    have hB : (((δ n):ℂ)*c) • (-A₀)=
        Matrix.fromBlocks (0:H) (-((((δ n):ℂ)*c) • (X*Q₀ n ⟨j,hj⟩)))
          (-((((δ n):ℂ)*c) • (Xᴴ*P₀ n ⟨j,hj⟩))) 0 := by
      simp only [A₀,Matrix.fromBlocks_neg,Matrix.fromBlocks_smul,neg_zero,smul_zero,smul_neg]
    change _=(δ n) • ((-C s).submatrix e e)
    rw [← hB,hA,← smul_neg]
    change ((((δ n):ℂ)*c) • (-A₀)).submatrix e e=
      (((δ n:ℂ)) • (c • (-A₀))).submatrix e e
    rw [smul_smul]
  have hWₙ (n j : ℕ) (hj : j<n+1) :
      crossoverBalancedCausalWeight (P₀ n) (Q₀ n) (δ n:ℂ) j=
        δ n • Wf (crossoverArcMeshTime n j) := by
    unfold crossoverBalancedCausalWeight
    rw [dite_eq_left hj]
    let s := crossoverArcMeshTime n j
    change _=((δ n:ℂ) • W s).submatrix e e
    dsimp only [W]
    rw [Matrix.fromBlocks_smul,smul_zero]
  have hLimit :
      (∫ s in (0:ℝ)..1,Wf s*Φf s).det=crossoverPathDeterminant F₀ U Φ := by
    have hI : IntervalIntegrable (fun s ↦ W s*Φ₀ s) volume 0 1 := (hW.mul hΦ₀).intervalIntegrable _ _
    have hEq : (∫ s in (0:ℝ)..1,Wf s*Φf s)=toT (∫ s in (0:ℝ)..1,W s*Φ₀ s) := by
      calc
        _ = ∫ s in (0:ℝ)..1,toT (W s*Φ₀ s) := by simp only [hMul,Wf,Φf]
        _ = _ := toT.intervalIntegral_comp_comm hI
    rw [hEq]
    change ((∫ s in (0:ℝ)..1,W s*Φ₀ s).submatrix e e).det=_
    have hInt : crossoverMatrixPathIntegral (fun s ↦ W s*Φ₀ s)=∫ s in (0:ℝ)..1,W s*Φ₀ s := by
      ext i j
      let p : A →L[ℂ] ℂ :=
        ({ toFun := fun A₀ ↦ A₀ i j, map_add' := fun _ _ ↦ rfl,
           map_smul' := fun _ _ ↦ rfl } : A →ₗ[ℂ] ℂ).toContinuousLinearMap
      exact p.intervalIntegral_comp_comm hI
    rw [Matrix.det_submatrix_equiv_self,← hInt]
    have h := crossoverCausal_response_det
      (fun s ↦ crossoverPositiveTensor (F₀ s) (U s))
      (fun s ↦ crossoverInverseTensor (F₀ s) (U s)) Φ (1:H) 1 (hW.mul hΦ).continuousOn
    simpa only [one_smul,Matrix.fromBlocks_one,Matrix.one_mul,Matrix.mul_one,Matrix.det_one,
      one_pow,one_mul,W,Φ₀,S,crossoverPathDeterminant] using h
  rw [hLimit] at hLim
  convert hLim using 1
  funext n
  rw [det_crossoverBalancedCausalBorder_eq_euler]
  exact det_crossoverBlockEulerBorder_congr _ _ _ _ (hCₙ n) (hWₙ n)

end NHBandPoisson
