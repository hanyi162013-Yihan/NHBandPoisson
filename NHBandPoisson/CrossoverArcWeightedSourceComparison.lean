module

public import NHBandPoisson.CrossoverArcResidualDeterminant

/-! The compact spatial comparison for the joint determinant and
ordinary source multiplier. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem norm_crossoverArcWeightedDet₂_sub_le (A B : M) (u v : ℂ) {H M₀ E D : ℝ}
    (hA : ginibreComplexFrobeniusSq A ≤ H)
    (hu : u.re ≤ M₀) (hv : v.re ≤ M₀) (hE : E ≤ 1) (hδ : ‖v-u‖ ≤ E)
    (hD : ‖crossoverFiniteDet₂ B-crossoverFiniteDet₂ A‖ ≤ D) :
    ‖Complex.exp v*crossoverFiniteDet₂ B-Complex.exp u*crossoverFiniteDet₂ A‖ ≤
      Real.exp M₀*(D+2*Real.exp (H/2)*E) := by
  have hExp : ‖Complex.exp v-Complex.exp u‖ ≤ Real.exp M₀*(2*E) := by
    have hEq : Complex.exp v-Complex.exp u = Complex.exp u * (Complex.exp (v-u)-1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      ring
    rw [hEq, norm_mul, Complex.norm_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr hu)
      ((Complex.norm_exp_sub_one_le (hδ.trans hE)).trans (by gcongr))
      (norm_nonneg _) (Real.exp_nonneg _)
  have hDet : ‖crossoverFiniteDet₂ A‖ ≤ Real.exp (H/2) :=
    (norm_crossoverFiniteDet₂_le A).trans (Real.exp_le_exp.mpr (by linarith))
  have hSplit : Complex.exp v*crossoverFiniteDet₂ B-Complex.exp u*crossoverFiniteDet₂ A =
      Complex.exp v*(crossoverFiniteDet₂ B-crossoverFiniteDet₂ A) +
        (Complex.exp v-Complex.exp u)*crossoverFiniteDet₂ A := by ring
  rw [hSplit]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_exp]
  calc
    _ ≤ Real.exp M₀*D + (Real.exp M₀*(2*E))*Real.exp (H/2) :=
      add_le_add (mul_le_mul (Real.exp_le_exp.mpr hv) hD (norm_nonneg _) (Real.exp_nonneg _))
        (mul_le_mul hExp hDet (norm_nonneg _)
          (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hδ))))
    _ = _ := by ring

variable {l k : ℕ}
local notation "P" => Fin (l+1)
local notation "J" => Fin k × Fin k
local notation "F" => Matrix (Fin k) (Fin k) ℂ
local notation "A" => Matrix (P×J) (P×J) ℂ

theorem norm_crossoverArcWeightedLiftedSource_sub_le
    (F₀ : P→F) (D B : F) (a : P→ℂ) (L R : P→Matrix J J ℂ)
    (G : A) (u v : ℂ) {W C H M₀ E : ℝ} (hW : 0<W)
    (hS : ∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : F).det)
    (hBound : ∀ (i e : P) (p q : J),
      ‖(L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F₀ D B a i e*R e) p q-
        (L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F₀ D B 0 i e*R e) p q‖≤C)
    (hu : u.re ≤ M₀) (hv : v.re ≤ M₀) (hE : E ≤ 1) (hδ : ‖v-u‖ ≤ E) :
    let ε := (Real.sqrt (((l+1:ℕ):ℝ)*W))⁻¹
    let K := G+crossoverArcLiftedSourceResidual F₀ D B a L R ε
    let K₀ := G+crossoverArcLiftedSourceResidual F₀ D B 0 L R ε
    ginibreComplexFrobeniusSq K≤H → ginibreComplexFrobeniusSq K₀≤H →
    ‖Complex.exp v*crossoverFiniteDet₂ K-Complex.exp u*crossoverFiniteDet₂ K₀‖≤
      Real.exp M₀*(Real.exp (4*H+1)*Real.sqrt (4*(k:ℝ)^4*C^2/W) +
        2*Real.exp (H/2)*E) := by
  intro ε K K₀ hK hK₀
  exact norm_crossoverArcWeightedDet₂_sub_le K₀ K u v hK₀ hu hv hE hδ
    (norm_crossoverArcLiftedSourceResidual_det₂_sub_le F₀ D B a L R G hW hS hBound hK hK₀)

end NHBandPoisson
