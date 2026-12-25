module

public import NHBandPoisson.GinibreRingResidualBlock
public import NHBandPoisson.GinibreTensorVolterra
public import NHBandPoisson.GinibreResidualBlockNorms

/-! The ring residual and the cut transfer use the same two internal
flag indices. Reassociation preserves row support and energy. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {n k : ℕ}
local notation "J" => Fin (n+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix (J × F) F ℂ
local notation "N" => J × (F × F)
local notation "R" => Matrix N N ℂ
local notation "SiteIndex[" L "," r "]" => (Fin L × (Fin r × Fin r))

def ginibreRingResidualBySite (Q : V) (T D : M) (ε : ℝ) : R :=
  let e := (Equiv.prodAssoc J F F).symm
  (ginibreRingResidualBlock Q T D ε).submatrix e e

theorem card_ginibreRingResidualBySite_row_support_le (hL : 3 ≤ n+1)
    (Q : V) (T D : M) (ε : ℝ) (a : N) :
    ((Finset.univ : Finset N).filter (fun b ↦ ginibreRingResidualBySite Q T D ε a b ≠ 0)).card ≤
      3*(k+1)*(k+1) := by
  classical
  let e := (Equiv.prodAssoc J F F).symm
  let U : Finset N := Finset.univ.filter (fun b ↦ ginibreRingResidualBySite Q T D ε a b ≠ 0)
  let Y := Finset.univ.filter (fun b ↦ ginibreRingResidualBlock Q T D ε (e a) b ≠ 0)
  have h : U.map e.toEmbedding = Y := by
    ext b
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply,U,Y]
    constructor
    · rintro ⟨a',ha',rfl⟩
      exact ha'
    · intro hb
      exact ⟨e.symm b,by simpa only [ginibreRingResidualBySite,Matrix.submatrix_apply,e,
        Equiv.apply_symm_apply] using hb,e.apply_symm_apply b⟩
  change U.card ≤ _
  rw [← Finset.card_map e.toEmbedding,h]
  exact card_ginibreRingResidualBlock_row_support_le hL Q T D ε (e a)

set_option maxHeartbeats 800000 in
theorem trace_re_ginibreRingResidualBySite_energy_eq (Q : V) (T D : M) (ε : ℝ) :
    ((ginibreRingResidualBySite Q T D ε)ᴴ*ginibreRingResidualBySite Q T D ε).trace.re =
      ((ginibreRingResidualBlock Q T D ε)ᴴ*ginibreRingResidualBlock Q T D ε).trace.re := by
  simp only [trace_re_conjTranspose_mul_eq_sum_directionLengthSq,directionLengthSq,
    ginibreRingResidualBySite,Matrix.submatrix_apply]
  let e := (Equiv.prodAssoc J F F).symm
  change (∑ a, ∑ b, ‖ginibreRingResidualBlock Q T D ε (e a) (e b)‖^2) = _
  calc
    _ = ∑ a, ∑ b, ‖ginibreRingResidualBlock Q T D ε (e a) b‖^2 :=
      Finset.sum_congr rfl fun a _ ↦ Equiv.sum_comp e _
    _ = _ := Equiv.sum_comp e
      (fun a ↦ ∑ b, ‖ginibreRingResidualBlock Q T D ε a b‖^2)

def ginibreRingResidualScaleSq (Q : V) (T D : M) (ε : ℝ) : ℝ :=
  let V₀ := ginibreRingResidualBySite Q T D ε
  (n+1:ℝ)*(V₀ᴴ*V₀).trace.re

theorem ginibreRingResidualScaleSq_le (Q : V) (T D : M) {W ε : ℝ} (hW : 0 < W)
    (hε : ε^2=((n+1:ℝ)*W)⁻¹)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let X := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T
    ginibreRingResidualScaleSq Q T D ε ≤
      2*(k+1:ℝ)*((n+1:ℝ)/W)*(ginibreHilbertSchmidtSq D+W*X/3) := by
  intro X
  change (n+1:ℝ)*((ginibreRingResidualBySite Q T D ε)ᴴ*ginibreRingResidualBySite Q T D ε).trace.re ≤ _
  rw [trace_re_ginibreRingResidualBySite_energy_eq]
  refine (mul_le_mul_of_nonneg_left (trace_re_ginibreRingResidualBlock_energy_le Q T D ε hC)
    (by positivity : (0:ℝ) ≤ n+1)).trans_eq ?_
  push_cast
  rw [hε]
  have hL : (n+1:ℝ) ≠ 0 := by positivity
  field_simp [hL,hW.ne']
  ring

theorem ginibreRingResidualScaleSq_nonneg (Q : V) (T D : M) (ε : ℝ) :
    0 ≤ ginibreRingResidualScaleSq Q T D ε := by
  unfold ginibreRingResidualScaleSq
  apply mul_nonneg (by positivity)
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

theorem exists_ginibreRingResidualTransfer_bounds (k : ℕ) {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n : ℕ} (_hL : 3 ≤ n+1)
      (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1))
      (Q : Matrix (Fin (n+1) × Fin (k+1)) (Fin (k+1)) ℂ)
      (T D : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (ε : ℝ)
      (K : Matrix (SiteIndex[n+1,k+1] ⊕ SiteIndex[n+1,k+1])
        (SiteIndex[n+1,k+1] ⊕ SiteIndex[n+1,k+1]) ℂ)
      {C : ℝ} (_hC : 0 ≤ C),
      x ∈ ginibreFrameClippingBox δ →
      (∀ j, (∑ i, ‖K.toBlocks₂₁ i j‖) ≤ C) →
      (∀ j, (∑ i, ‖K.toBlocks₁₂ j i‖) ≤ C) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let f := ginibreFrameTangentIntervalTransferLog x
      let H := ginibreTensorTransferPrefix g
      let R₀ := ginibreResetVolterraMatrix H (ginibreGreedySiteInterval f τ) (fun s ↦ s.val.val.1.val)
      let R₁ := ginibreCutVolterraMatrix H-R₀
      let E₀ := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T D ε*R₀)
      let E₁ := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T D ε*R₁)
      let κ₂ := ginibreRingResidualScaleSq Q T D ε
      let d := ((k+1:ℝ)*(k+1:ℝ))*(3*((k+1:ℝ)*(k+1:ℝ)))
      let l := ginibreGreedyIntervalCount f τ
      ginibreComplexFrobeniusSq E₀ ≤ 2*d*B^2*κ₂ ∧
        ‖(K*E₀).trace‖ ≤ 2*Real.sqrt (d*B^2*C^2*κ₂) ∧
        ginibreComplexFrobeniusSq E₁ ≤ 2*d*(((k+1:ℝ)*B)^l)^2*κ₂ ∧
        E₁.rank ≤ 2*((k+1)*(k+1))*l := by
  obtain ⟨B,hB,hWithin⟩ := exists_ginibreFrameGreedyTensorVolterra_bounds k hδ hτ
  refine ⟨B,hB,?_⟩
  intro n hL x Q T D ε K C hC hx hCol hRow g f H R₀ R₁ E₀ E₁ κ₂ d l
  obtain ⟨hR₀,hR₁⟩ := hWithin x hx
  let U := ginibreRingResidualBySite Q T D ε
  let s := 3*(k+1)*(k+1)
  have hU := card_ginibreRingResidualBySite_row_support_le hL Q T D ε
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hCard : (Fintype.card (SiteIndex[n+1,k+1]):ℝ)*(s:ℝ)=(n+1:ℝ)*d := by
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_succ,s,d]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · refine (ginibreComplexFrobeniusSq_sparseOffDiagonal_le U R₀ s hU hB₀ hR₀).trans_eq ?_
    rw [mul_assoc (2:ℝ),hCard]
    unfold κ₂ ginibreRingResidualScaleSq U
    ring
  · refine (norm_trace_mul_ginibreSparseOffDiagonal_le U R₀ K s hU hB₀ hC hR₀ hCol hRow).trans_eq ?_
    rw [hCard]
    congr 2
    unfold κ₂ ginibreRingResidualScaleSq U
    ring
  · have h := ginibreComplexFrobeniusSq_sparseOffDiagonal_le U R₁ s hU (by positivity) hR₁
    refine h.trans_eq ?_
    rw [mul_assoc (2:ℝ),hCard]
    unfold κ₂ ginibreRingResidualScaleSq U
    ring
  · have h := rank_ginibreResidualVolterra_greedy_reset_le H f τ U
    refine h.trans_eq ?_
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring

end NHBandPoisson
