module

public import NHBandPoisson.JointSplitChart

/-! Differentiate the two linear eigenline constraints along a
joint chart branch. -/

@[expose] public section

open Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem mulVec_constraint_firstOrder {A : E → Matrix I I ℂ} {v : E → I → ℂ}
    {A' : E →L[ℂ] Matrix I I ℂ} {v' : E →L[ℂ] I → ℂ} {x : E}
    (hA : HasFDerivAt A A' x) (hv : HasFDerivAt v v' x)
    (h : ∀ᶠ y in 𝓝 x, A y *ᵥ v y=0) (u : E) :
    A' u *ᵥ v x + A x *ᵥ v' u=0 := by
  funext i
  let M (j : I) : E →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp A')
  let V (j : I) : E →L[ℂ] ℂ := (ContinuousLinearMap.proj j).comp v'
  have hM (j : I) : HasFDerivAt (fun y ↦ A y i j) (M j) x := by
    let p : Matrix I I ℂ →L[ℂ] I → ℂ := ContinuousLinearMap.proj i
    let q : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    exact q.hasFDerivAt.comp x (p.hasFDerivAt.comp x hA)
  have hV (j : I) : HasFDerivAt (fun y ↦ v y j) (V j) x := by
    let q : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    exact q.hasFDerivAt.comp x hv
  have hD := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ (hM j).mul (hV j))
  have hZ : (fun _ : E ↦ (0:ℂ)) =ᶠ[𝓝 x] (fun y : E ↦ ∑ j, A y i j*v y j) :=
    h.mono fun y hy ↦ (congrFun hy i).symm
  have hs := (hD.congr_of_eventuallyEq hZ).unique (hasFDerivAt_const (0:ℂ) x)
  have hu := congrArg (fun L : E →L[ℂ] ℂ ↦ L u) hs
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,ContinuousLinearMap.zero_apply,M,V] at hu
  simp only [Pi.add_apply,Pi.zero_apply,Matrix.mulVec,dotProduct,← Finset.sum_add_distrib]
  convert hu using 1
  apply Finset.sum_congr rfl
  intro j _
  change A' u i j * v x j + A x i j * v' u j =
    A x i j * v' u j + v x j * A' u i j
  ring

theorem vecMul_constraint_firstOrder {A : E → Matrix I I ℂ} {v : E → I → ℂ}
    {A' : E →L[ℂ] Matrix I I ℂ} {v' : E →L[ℂ] I → ℂ} {x : E}
    (hA : HasFDerivAt A A' x) (hv : HasFDerivAt v v' x)
    (h : ∀ᶠ y in 𝓝 x, v y ᵥ* A y=0) (u : E) :
    v x ᵥ* A' u + v' u ᵥ* A x=0 := by
  let T : Matrix I I ℂ →L[ℂ] Matrix I I ℂ := Matrix.transposeLinearEquiv I I ℂ ℂ |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : HasFDerivAt (fun y ↦ (A y)ᵀ) (T.comp A') x := T.hasFDerivAt.comp x hA
  have hZ : ∀ᶠ y in 𝓝 x, (A y)ᵀ*ᵥ v y=0 := h.mono fun y hy ↦ by rw [Matrix.mulVec_transpose,hy]
  have he := mulVec_constraint_firstOrder hD hv hZ u
  change (A' u)ᵀ *ᵥ v x + (A x)ᵀ *ᵥ v' u = 0 at he
  simpa only [Matrix.mulVec_transpose] using he

end NHBandPoisson
