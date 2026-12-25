module

public import NHBandPoisson.SchurFlagRingBlockNormalization
public import Mathlib.Analysis.Matrix.PosDef

/-! The Schur source cost dominates its squared Hilbert--Schmidt norm. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Elementwise BigOperators ComplexOrder

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

theorem sum_schurFlagRingBlockMass (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) :
    (∑ i : Fin L, schurFlagRingBlockMass d V i) = Vᴴ*V := by
  let P (i : Fin L) := (flagActiveRows (schurFlagRingBlockEmbedding d i))ᴴ *
    flagActiveRows (schurFlagRingBlockEmbedding d i)
  have hP : (∑ i : Fin L, P i) = 1 := by
    ext r s
    have hLocal (i : Fin L) : r ∈ range (schurFlagRingBlockEmbedding d i) ↔ (d r).1 = i := by
      constructor
      · rintro ⟨j,hj⟩
        rw [← hj]
        change (d (d.symm (i,j))).1 = i
        rw [d.apply_symm_apply]
      · intro hi
        refine ⟨(d r).2,?_⟩
        apply d.injective
        change d (d.symm (i,(d r).2)) = d r
        rw [d.apply_symm_apply,← hi,Prod.eta]
    simp only [P,conjTranspose_mul_flagActiveRows,Matrix.sum_apply]
    by_cases h : r = s
    · subst s
      simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      simp_rw [hLocal]
      rw [Finset.sum_eq_single (d r).1]
      · simp
      · intro i _ hi
        rw [ite_eq_right (Ne.symm hi)]
      · simp
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  change (∑ i : Fin L, Vᴴ * P i * V) = Vᴴ * V
  rw [← Matrix.sum_mul,← Matrix.mul_sum,hP,Matrix.mul_one]

private theorem posSemidef_one_sub_scaled_flagProjection {I : Type*} [Fintype I] (e : I ↪ R) :
    ((1 : Matrix R R ℂ) - (1/3 : ℂ) • ((flagActiveRows e)ᴴ * flagActiveRows e)).PosSemidef := by
  classical
  rw [conjTranspose_mul_flagActiveRows e]
  have he : (1 : Matrix R R ℂ) - (1/3 : ℂ) •
      Matrix.diagonal (fun r : R ↦ if r ∈ range e then (1 : ℂ) else 0) =
      Matrix.diagonal (fun r : R ↦ 1 - (1/3 : ℂ) * (if r ∈ range e then 1 else 0)) := by
    ext r s
    by_cases h : r = s <;> simp [h]
  rw [he,Matrix.posSemidef_diagonal_iff]
  intro r
  by_cases hr : r ∈ range e
  · rw [ite_eq_left hr,mul_one]
    exact Complex.nonneg_iff.mpr ⟨by norm_num,by norm_num⟩
  · simp [hr]

private theorem schurFlagBlockCovariance_sub_one_posSemidef (d : R ≃ Site W L)
    (V : Matrix R (Fin k) ℂ) (hV : Vᴴ*V = 1) (i : Fin L) :
    (1 - schurFlagRingBlockCovariance d V i).PosSemidef := by
  let e := schurFlagRingActiveEmbedding d i
  have h := (posSemidef_one_sub_scaled_flagProjection e).conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hV,Matrix.mul_smul,Matrix.smul_mul] at h
  exact h

private theorem posSemidef_inv_sub_one {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℂ) (hC : C.PosDef) (hS : ((1 : Matrix I I ℂ)-C).PosSemidef) :
    (C⁻¹ - 1).PosSemidef := by
  let D := (1 : Matrix I I ℂ)-C
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hh := hS.add (hC.posSemidef.inv.conjTranspose_mul_mul_same D)
  have hSelf : Dᴴ = D := hS.isHermitian.eq
  rw [hSelf] at hh
  have he : D + D*C⁻¹*D = C⁻¹-1 := by
    unfold D
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_nonsing_inv _ hU,
      Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.nonsing_inv_mul _ hU,Matrix.one_mul]
    abel
  rwa [he] at hh

private theorem trace_re_mul_posSemidef_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (C D : Matrix I I ℂ) (hC : C.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (C*D).trace.re := by
  obtain ⟨G,hG⟩ := exists_gram_of_posSemidef C hC
  have h : (Gᴴ*D*G).PosSemidef := hD.conjTranspose_mul_mul_same G
  rw [hG,← Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

set_option maxHeartbeats 2000000 in
theorem trace_conjTranspose_mul_le_schurFlagRingSchurCost_of_covariance_posDef
    (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hOrth : Vᴴ*V = 1) (hC : ∀ i,(schurFlagRingBlockCovariance d V i).PosDef) :
    (Aᴴ*A).trace.re ≤ schurFlagRingSchurCost d V A := by
  let T (i : Fin L) := schurFlagRingBlockMass d V i
  let C (i : Fin L) := schurFlagRingBlockCovariance d V i
  let B (i : Fin L) := Aᴴ*T i*A
  have hSum : (∑ i : Fin L, (B i).trace.re) = (Aᴴ*A).trace.re := by
    have h := sum_schurFlagRingBlockMass d V
    change ∑ i : Fin L, T i = _ at h
    rw [hOrth] at h
    change (∑ i : Fin L, Complex.reCLM (Matrix.trace (B i))) = _
    rw [← map_sum,← Matrix.trace_sum]
    unfold B
    rw [← Matrix.sum_mul,← Matrix.mul_sum,h,Matrix.mul_one]
    rfl
  have hB (i : Fin L) : (B i).PosSemidef := by
    unfold B T schurFlagRingBlockMass flagConstraintCovariance
    exact ((Matrix.posSemidef_conjTranspose_mul_self _).conjTranspose_mul_mul_same V).conjTranspose_mul_mul_same A
  rw [← hSum]
  apply Finset.sum_le_sum
  intro i _
  have hn := trace_re_mul_posSemidef_nonneg (B i) ((C i)⁻¹-1)
    (hB i) (posSemidef_inv_sub_one (C i) (hC i) (schurFlagBlockCovariance_sub_one_posSemidef d V hOrth i))
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,sub_nonneg] at hn
  exact hn

set_option maxHeartbeats 2000000 in
theorem trace_conjTranspose_mul_le_schurFlagRingSchurCost
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (V : Matrix R (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hOrth : Vᴴ*V = 1)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) V r).det ≠ 0) :
    (Aᴴ*A).trace.re ≤ schurFlagRingSchurCost d V A := by
  apply trace_conjTranspose_mul_le_schurFlagRingSchurCost_of_covariance_posDef d V A hOrth
  intro i
  have hc := schurFlagRingRawBlockCovariance_posDef d q hW V hV i
  change ((1/3 : ℂ) • schurFlagRingRawBlockCovariance d V i).PosDef
  exact hc.smul (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)

end NHBandPoisson
