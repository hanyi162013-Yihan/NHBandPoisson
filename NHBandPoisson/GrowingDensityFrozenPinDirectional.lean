module

public import NHBandPoisson.GrowingDensityTransferPerron
public import NHBandPoisson.KernelInteriorDirectional

/-! Cancellation of the two incident frozen log slopes under the
Perron sign-pair law. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix

namespace NHBandPoisson

def growingDensityFrozenPinTransfer (q x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  kernelInteriorTransfer q (1-q) ((1-q)/3) ((1-q)/3) x y

theorem growingDensityFrozenPinLogDirectional_eq_partialSum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (i j : Fin 2) :
    deriv (fun t : ℝ ↦ Real.log (growingDensityFrozenPinTransfer q t t i j)) 0 =
      deriv (fun t : ℝ ↦ Real.log (growingDensityFrozenPinTransfer q t 0 i j)) 0 +
      deriv (fun t : ℝ ↦ Real.log (growingDensityFrozenPinTransfer q 0 t i j)) 0 := by
  let T (p : ℝ×ℝ) := growingDensityFrozenPinTransfer q p.1 p.2 i j
  have h0 : T (0,0) = kernelReferenceTransfer q i j := by
    unfold T growingDensityFrozenPinTransfer
    rw [kernelInteriorTransfer_flat]
  have hPos : 0 < T (0,0) := h0 ▸ kernelReferenceTransfer_pos hq₀ hq₁ i j
  have hT : DifferentiableAt ℝ T (0,0) := by
    have hN := (neighborhoodRatio_pos 0 0).ne'
    have hq := (sub_pos.mpr hq₁).ne'
    unfold T growingDensityFrozenPinTransfer kernelInteriorTransfer
    fin_cases i <;> fin_cases j <;> simp [neighborhoodRatio] <;>
      fun_prop (disch := first | exact hN | exact hq | positivity)
  let F (p : ℝ×ℝ) := Real.log (T p)
  have hF : DifferentiableAt ℝ F (0,0) := hT.log hPos.ne'
  let D := fderiv ℝ F (0,0)
  have hD : HasFDerivAt F D (0,0) := hF.hasFDerivAt
  have hx : HasDerivAt (fun t : ℝ ↦ (t,(0:ℝ))) (1,0) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have hy : HasDerivAt (fun t : ℝ ↦ ((0:ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id _)
  have hd : HasDerivAt (fun t : ℝ ↦ (t,t)) (1,1) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_id _)
  change deriv (F ∘ fun t : ℝ ↦ (t,t)) 0 =
    deriv (F ∘ fun t : ℝ ↦ (t,0)) 0 + deriv (F ∘ fun t : ℝ ↦ (0,t)) 0
  rw [(hD.comp_hasDerivAt_of_eq (0:ℝ) hd rfl).deriv,
    (hD.comp_hasDerivAt_of_eq (0:ℝ) hx rfl).deriv,
    (hD.comp_hasDerivAt_of_eq (0:ℝ) hy rfl).deriv,← map_add]
  congr 1
  ext <;> simp

theorem growingDensityFrozenPinLogSlope_perron_mean_zero {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    let P := growingDensityTransferPerronProjection q
    let T := kernelReferenceTransfer q
    (∑ i, ∑ j, T i j*P j i*
      (deriv (fun t : ℝ ↦ Real.log (growingDensityFrozenPinTransfer q t 0 i j)) 0 +
       deriv (fun t : ℝ ↦ Real.log (growingDensityFrozenPinTransfer q 0 t i j)) 0)) /
      (∑ i, ∑ j, T i j*P j i) = 0 := by
  intro P T
  have hPoint (i j : Fin 2) :
      T i j*P j i*
        (deriv (fun t : ℝ ↦ Real.log (growingDensityFrozenPinTransfer q t 0 i j)) 0 +
         deriv (fun t : ℝ ↦ Real.log (growingDensityFrozenPinTransfer q 0 t i j)) 0) =
      kernelReferenceDerivative q i j*P j i := by
    have hT : T i j ≠ 0 := (kernelReferenceTransfer_pos hq₀ hq₁ i j).ne'
    have h0 : growingDensityFrozenPinTransfer q 0 0 i j = T i j := by
      unfold growingDensityFrozenPinTransfer T
      rw [kernelInteriorTransfer_flat]
    have hD : HasDerivAt (fun t : ℝ ↦ growingDensityFrozenPinTransfer q t t i j)
        (kernelReferenceDerivative q i j) 0 := hasDerivAt_kernelInteriorTransfer_flat q i j
    rw [← growingDensityFrozenPinLogDirectional_eq_partialSum hq₀ hq₁,
      (hD.log (h0.trans_ne hT)).deriv,h0]
    field_simp [hT]
  simp_rw [hPoint]
  have hSum : (∑ i, ∑ j, kernelReferenceDerivative q i j*P j i)=0 := by
    simp [Fin.sum_univ_two,kernelReferenceDerivative,P,growingDensityTransferPerronProjection]
  rw [hSum,zero_div]

end NHBandPoisson
