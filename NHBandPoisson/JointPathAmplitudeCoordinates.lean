module

public import NHBandPoisson.JointPathNormalizedAmplitude

/-! The two mass-weighted constraints give the normalized edge-coordinate
expansion of every supported path amplitude matrix. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathAmplitudeFlux (u t : Fin (n+1) → ℝ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ pathAmplitudeEntryScale u t i j*A i j

noncomputable def pathAmplitudeEdgeCoordinate (u t : Fin (n+1) → ℝ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (e : Fin n) : ℂ :=
  -pathAmplitudeFlux u t A e.castSucc e.succ*(Real.sqrt (pathAmplitudeEdgeNormSq u t e):ℂ)

theorem sum_pathAmplitudeFlux_row (u t : Fin (n+1) → ℝ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hR : A*ᵥ(fun j ↦ (Real.sqrt (t j):ℂ))=0) (i : Fin (n+1)) :
    (∑ j, pathAmplitudeFlux u t A i j)=0 := by
  have h := congrFun hR i
  change (∑ j, A i j*(Real.sqrt (t j):ℂ))=0 at h
  calc
    _ = (Real.sqrt (u i):ℂ)*(∑ j, A i j*(Real.sqrt (t j):ℂ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ by
        simp only [pathAmplitudeFlux,Matrix.of_apply,pathAmplitudeEntryScale]
        ring)
    _ = 0 := by rw [h,mul_zero]

theorem sum_pathAmplitudeFlux_col (u t : Fin (n+1) → ℝ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hL : (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*A=0) (j : Fin (n+1)) :
    (∑ i, pathAmplitudeFlux u t A i j)=0 := by
  have h := congrFun hL j
  change (∑ i, (Real.sqrt (u i):ℂ)*A i j)=0 at h
  calc
    _ = (Real.sqrt (t j):ℂ)*(∑ i, (Real.sqrt (u i):ℂ)*A i j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by
        simp only [pathAmplitudeFlux,Matrix.of_apply,pathAmplitudeEntryScale]
        ring)
    _ = 0 := by rw [h,mul_zero]

theorem pathAmplitude_eq_sum_normalizedEdges (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hSupp : ∀ i j, ¬OpenAdjacent i j → A i j=0)
    (hR : A*ᵥ(fun j ↦ (Real.sqrt (t j):ℂ))=0) (hL : (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*A=0) :
    A=∑ e : Fin n, pathAmplitudeEdgeCoordinate u t A e • pathNormalizedAmplitudeEdge u t e := by
  let B := pathAmplitudeFlux u t A
  have hBS (i j : Fin (n+1)) (h : ¬OpenAdjacent i j) : B i j=0 := by
    simp [B,pathAmplitudeFlux,hSupp i j h]
  have hB := openBalancedAmplitude_eq_sum_edges B hBS
    (sum_pathAmplitudeFlux_row u t A hR) (sum_pathAmplitudeFlux_col u t A hL)
  ext i j
  let S := pathAmplitudeEntryScale u t i j
  have hS : S≠0 := pathAmplitudeEntryScale_ne_zero hu ht i j
  apply mul_left_cancel₀ hS
  have hEntry := congrArg (fun Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ Q i j) hB
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hEntry ⊢
  change S*A i j=_
  change S*A i j=∑ e : Fin n, (-B e.castSucc e.succ)*pathEdgeBalanceMatrix e i j at hEntry
  rw [hEntry,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  let D := (Real.sqrt (pathAmplitudeEdgeNormSq u t e):ℂ)
  have hD : D≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (pathAmplitudeEdgeNormSq_pos hu ht e)).ne'
  change (-B e.castSucc e.succ)*pathEdgeBalanceMatrix e i j=
    S*((-B e.castSucc e.succ*D)*(pathEdgeBalanceMatrix e i j/(D*S)))
  field_simp

end NHBandPoisson
