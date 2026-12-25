module

public import NHBandPoisson.GinibreFrameFrozenIntervalExponential
public import NHBandPoisson.GinibreIntervalSketchPartition

/-! A phase choice realizes the complex modulus in the real support
function, so the Gaussian bound applies to the weighted complex rows. -/

@[expose] public noncomputable section

open Matrix
open scoped InnerProductSpace ComplexConjugate NNReal

namespace NHBandPoisson

variable {L k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin L
local notation "H" => EuclideanSpace ℝ (I × Fin 2)
local notation "E" => EuclideanSpace ℝ (J × (I × Fin 2))
local notation "T" => (J → Matrix I I ℂ)

def ginibreSiteComplexRealification (y : J → I → ℂ) : E :=
  WithLp.toLp 2 (fun p ↦ (ginibreComplexVectorRealification (y p.1)) p.2)

def ginibreComplexIntervalWeights (A : T) (i : J) : H →L[ℝ] H :=
  gaussianMatrixReadout (gaussianComplexMatrixRealification (A i))

def ginibreComplexIntervalReadout (A : T) (s : Finset J) (y : J → I → ℂ) (v : I → ℂ) : ℂ :=
  ∑ i∈s, ∑ j, conj (y i j)*(A i *ᵥ v) j

theorem ginibreComplexIntervalSketch_inner_eq (A : T) (s : Finset J)
    (y : J → I → ℂ) (v : I → ℂ) :
    ⟪ginibreSiteComplexRealification y,
      ginibreIntervalSketch (ginibreComplexIntervalWeights A) s (ginibreComplexVectorRealification v)⟫_ℝ =
        (ginibreComplexIntervalReadout A s y v).re := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  have h (i : J) : (∑ j : I × Fin 2,
      ⟪ginibreSiteComplexRealification y (i,j),
        ginibreIntervalSketch (ginibreComplexIntervalWeights A) s (ginibreComplexVectorRealification v) (i,j)⟫_ℝ) =
      if i∈s then (∑ j, conj (y i j)*(A i *ᵥ v) j).re else 0 := by
    by_cases hi : i∈s
    · have hB : ginibreComplexIntervalWeights A i (ginibreComplexVectorRealification v) =
          ginibreComplexVectorRealification (A i *ᵥ v) := gaussianMatrixReadout_realification_eq _ _
      simp only [Fintype.sum_prod_type,Fin.sum_univ_two,ginibreIntervalSketch_apply,hi,ite_true,
        RCLike.inner_apply,Complex.re_sum,Complex.mul_re]
      apply Finset.sum_congr rfl
      intro j _
      rw [hB]
      change ((A i *ᵥ v) j).re*(y i j).re+((A i *ᵥ v) j).im*(y i j).im =
        (conj (y i j)).re*((A i *ᵥ v) j).re-(conj (y i j)).im*((A i *ᵥ v) j).im
      rw [Complex.conj_re,Complex.conj_im]
      ring
    · simp [ginibreIntervalSketch_apply,hi]
  simp_rw [h,← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,ginibreComplexIntervalReadout,Complex.re_sum]

theorem norm_sq_ginibreComplexVectorRealification {P : Type*} [Fintype P] (z : P → ℂ) :
    ‖ginibreComplexVectorRealification z‖^2=∑ i, ‖z i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  change (z i).re^2+(z i).im^2=‖z i‖^2
  rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]

theorem norm_ginibreComplexVectorRealification_smul {P : Type*} [Fintype P]
    (c : ℂ) (z : P → ℂ) :
    ‖ginibreComplexVectorRealification (c • z)‖=‖c‖*‖ginibreComplexVectorRealification z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,norm_sq_ginibreComplexVectorRealification,norm_sq_ginibreComplexVectorRealification,Finset.mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]

theorem ginibreComplexIntervalWeight_unitPhase (A : T) (s : Finset J) (v : I → ℂ)
    (c : ℂ) (hc : ‖c‖=1) :
    ginibreIntervalMaximumWeight (ginibreComplexIntervalWeights A) s (ginibreComplexVectorRealification (c • v)) =
      ginibreIntervalMaximumWeight (ginibreComplexIntervalWeights A) s (ginibreComplexVectorRealification v) := by
  unfold ginibreIntervalMaximumWeight
  congr 1
  funext i
  apply NNReal.eq
  dsimp only [ginibreComplexIntervalWeights]
  rw [gaussianMatrixReadout_realification_eq,gaussianMatrixReadout_realification_eq,Matrix.mulVec_smul]
  change ‖ginibreComplexVectorRealification (c • (A i *ᵥ v))‖=‖ginibreComplexVectorRealification (A i *ᵥ v)‖
  rw [norm_ginibreComplexVectorRealification_smul,hc,one_mul]

theorem exists_complex_unitPhase_mul_re_eq_norm (z : ℂ) :
    ∃ c : ℂ, ‖c‖=1 ∧ (c*z).re=‖z‖ := by
  by_cases hz : z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  · let c := conj z/(‖z‖:ℂ)
    have hn : 0<‖z‖ := norm_pos_iff.mpr hz
    refine ⟨c,?_,?_⟩
    · unfold c
      rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
    · unfold c
      rw [div_mul_eq_mul_div,mul_comm (conj z) z,Complex.mul_conj']
      rw [← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re,pow_two,mul_div_cancel_right₀ _ hn.ne']

theorem ginibreComplexIntervalReadout_smul (A : T) (s : Finset J)
    (y : J → I → ℂ) (v : I → ℂ) (c : ℂ) :
    ginibreComplexIntervalReadout A s y (c • v)=c*ginibreComplexIntervalReadout A s y v := by
  simp only [ginibreComplexIntervalReadout,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ginibreComplexIntervalReadout_realized (A : T) (s : Finset J)
    (y : J → I → ℂ) (v : I → ℂ) :
    ∃ u : H,
      ⟪ginibreSiteComplexRealification y,
        ginibreIntervalNormalizedSketch (ginibreComplexIntervalWeights A) s u⟫_ℝ =
      ‖ginibreComplexIntervalReadout A s y v‖ /
        (ginibreIntervalMaximumWeight (ginibreComplexIntervalWeights A) s (ginibreComplexVectorRealification v):ℝ) := by
  obtain ⟨c,hc,he⟩ := exists_complex_unitPhase_mul_re_eq_norm (ginibreComplexIntervalReadout A s y v)
  refine ⟨ginibreComplexVectorRealification (c • v),?_⟩
  rw [ginibreIntervalNormalizedSketch,real_inner_smul_right,ginibreComplexIntervalWeight_unitPhase A s v c hc,
    ginibreComplexIntervalSketch_inner_eq,ginibreComplexIntervalReadout_smul,he,div_eq_inv_mul]

theorem sum_ginibreComplexIntervalReadout_le_support (A : T) (j : ℕ)
    (ss : Finset (Finset J)) (hCard : ss.card≤j) (hMem : ∀ s∈ss, s∈ginibreCutIntervals L)
    (hDisj : (ss:Set (Finset J)).PairwiseDisjoint id) (y : J → I → ℂ) (v : Finset J → I → ℂ) :
    (∑ s∈ss, ‖ginibreComplexIntervalReadout A s y (v s)‖ /
      (ginibreIntervalMaximumWeight (ginibreComplexIntervalWeights A) s
        (ginibreComplexVectorRealification (v s)):ℝ)) ≤
      ginibreLinearSupport (ginibreDisjointIntervalVectors (ginibreComplexIntervalWeights A)
        (ginibreCutIntervals L) j) (ginibreSiteComplexRealification y) := by
  classical
  let B := ginibreComplexIntervalWeights A
  let x := ginibreSiteComplexRealification y
  let C := ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j
  choose u hu using fun s : Finset J ↦ ginibreComplexIntervalReadout_realized A s y (v s)
  let z := ∑ s∈ss, ginibreIntervalNormalizedSketch B s (u s)
  have hz : z∈C := ⟨ss,u,hCard,hMem,hDisj,rfl⟩
  have hB (z : E) (hz : z∈C) : ‖z‖≤Real.sqrt (Fintype.card J:ℝ) :=
    norm_le_of_mem_ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j hz
  have h := le_csSup (bddAbove_ginibreLinearSupport_values hB x) (Set.mem_image_of_mem _ hz)
  change ⟪x, z⟫_ℝ ≤ ginibreLinearSupport C x at h
  unfold z at h
  rw [inner_sum] at h
  change (∑ s∈ss, ⟪ginibreSiteComplexRealification y,
    ginibreIntervalNormalizedSketch (ginibreComplexIntervalWeights A) s (u s)⟫_ℝ)≤_ at h
  simpa only [hu] using h

theorem ginibreFrameFullConditionedRowSiteReadout_closed {n : ℕ}
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) (z : Fin n → I → ℂ) :
    ginibreFrameFullConditionedRowSiteReadout a x (ginibreFrameClosingUpperRowShift a x z) =
      ginibreSiteComplexRealification (fun i b ↦ ginibreFrameExtendedUpperRow a x z (i,b)) := by
  unfold ginibreFrameFullConditionedRowSiteReadout ginibreFrameFullConditionedRowReadout
  rw [ginibreComplexRowRealificationEquiv_apply,gaussianMatrixReadout_realification_eq,
    ginibreFrameExtendedUpperRow_eq_gaussianConstraintGraph]
  ext ⟨i,b,c⟩
  rw [euclideanCoordinateReadout_apply]
  simp only [ginibreFrameFullConditionedRowSiteIndex,Equiv.trans_apply,Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,ginibreSiteComplexRealification,WithLp.ofLp_toLp,
    ginibreComplexVectorRealification,Function.comp_apply,Equiv.apply_symm_apply]

theorem ginibreFrameFullConditionedRowSiteReadout_closedShearRow {n : ℕ}
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) (w : Fin n → I → ℂ) :
    ginibreFrameFullConditionedRowSiteReadout a x w =
      ginibreSiteComplexRealification (fun i b ↦ ginibreFrameClosedShearRow a x w (i,b)) := by
  obtain ⟨z,hz⟩ := surjective_ginibreFrameClosingUpperRowShift a x w
  have he : ginibreFrameExtendedUpperRow a x z=ginibreFrameClosedShearRow a x w := by
    unfold ginibreFrameExtendedUpperRow ginibreFrameClosedShearRow
    rw [ginibreFrameExtendClosedRow_eq_close,hz]
    rfl
  rw [← he,← ginibreFrameFullConditionedRowSiteReadout_closed,hz]

end NHBandPoisson
