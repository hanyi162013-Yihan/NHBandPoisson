module

public import NHBandPoisson.GinibreCyclicGaussianRowPrecision

/-! The covariance bound and the density-ratio estimate specialize to
the cyclic row law, uniformly in the frozen closing weights. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Kronecker

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "M" => Matrix I I ℂ

theorem ginibreFrameFrozenRow_cyclic_covariance_le {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) :
    let b := 3/(min (2/3:ℝ) (2*δ)*W)
    let K := ginibreCyclicComplexRowCovariance n q W
    let S := K ⊗ₖ (1:M)
    let P := gaussianConstraintResidual S
      (ginibreRowConstraintMatrix (ginibreFrameClosingRowWeight a x))
    ((b:ℂ) • 1-P*S*Pᴴ).PosSemidef := by
  intro b K S P
  obtain ⟨hK,_,hHi⟩ := ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n
  change ((b:ℂ) • 1-K).PosSemidef at hHi
  have h := hHi.kronecker (Matrix.PosSemidef.one : (1:M).PosSemidef)
  have hKron : (((b:ℂ) • 1-K) ⊗ₖ (1:M))=(b:ℂ) • 1-S := by
    have h : (((b:ℂ) • 1-K) ⊗ₖ (1:M)) =
        (b:ℂ) • ((1:Matrix J J ℂ) ⊗ₖ (1:M))-S := by
      ext p q
      simp only [S,Matrix.kroneckerMap_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [h,Matrix.one_kronecker_one]
  rw [hKron] at h
  have hReg := (ginibreFrameFrozenRow_regression K hK a x).2.2.2.2
  change (S-P*S*Pᴴ).PosSemidef at hReg
  have hR := h.add hReg
  rwa [sub_add_sub_cancel] at hR

theorem ginibreFrameFrozenRow_cyclic_densityRatio_le {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) :
    let E := ginibreFrameClosingRowWeight a x
    ginibreRowConstraintDensityRatio (ginibreCyclicComplexRowCovariance n q W) E ≤
      (2/min (2/3:ℝ) (2*δ))^k*(Complex.normSq (ginibreFrameMeanWeight E).det)⁻¹ := by
  intro E
  obtain ⟨hK,hLo,hHi⟩ := ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n
  have hE : IsUnit (∑ i, E i) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_sum_ginibreFrameClosingRowWeight a x)
  have h := ginibreRowConstraintDensityRatio_le hK E (by positivity : 0<3/(2*W))
    (by positivity : 0≤3/(min (2/3:ℝ) (2*δ)*W)) hLo hHi hE
  have hR : (3/(min (2/3:ℝ) (2*δ)*W))/(3/(2*W))=2/min (2/3:ℝ) (2*δ) := by
    have hc : 0<min (2/3:ℝ) (2*δ) := by positivity
    field_simp
  dsimp only at h
  rw [hR,Fintype.card_fin] at h
  simpa only [ginibreFrameMeanWeight,Fintype.card_fin,Nat.cast_add,Nat.cast_one,Complex.ofReal_inv,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.normSq_eq_norm_sq] using h

end NHBandPoisson
