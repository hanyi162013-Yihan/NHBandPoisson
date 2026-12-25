module

public import NHBandPoisson.GammaAdjugateMark

/-! Split the inverse overlap into single-row marks multiplied by the
fraction of the pinned vector's neighborhood mass in the central block. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def inverseOverlapRowShare (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) : ℝ :=
  let v := pinnedRowCandidate A z i
  blockMass v i.1/(∑ j : AdjacentRowColumns R i, ‖v j.val‖^2)

set_option maxHeartbeats 850000 in
theorem measurable_inverseOverlapRowShare (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (i : Site W ℓ) :
    Measurable (fun p : ℂ × BandMatrix W ℓ ↦ inverseOverlapRowShare R p.2 p.1 i) := by
  let V (p : ℂ × BandMatrix W ℓ) : BandVector W ℓ := pinnedRowCandidate p.2 p.1 i
  let T (p : ℂ × BandMatrix W ℓ) : BandMatrix W ℓ × ℂ := (p.2,p.1)
  have hT : Measurable T := measurable_snd.prodMk measurable_fst
  have hV : Measurable V := by
    change Measurable ((fun q : BandMatrix W ℓ × ℂ ↦ pinnedRowCandidate q.1 q.2 i) ∘ T)
    exact (measurable_pinnedRowCandidate_joint i).comp hT
  let D (p : ℂ × BandMatrix W ℓ) : ℝ := ∑ j : AdjacentRowColumns R i, ‖V p j.val‖^2
  let N (p : ℂ × BandMatrix W ℓ) : ℝ := blockMass (V p) i.1
  have hD : Measurable D := by
    unfold D
    apply Finset.measurable_fun_sum
    intro j _
    have h : Measurable (fun p : ℂ × BandMatrix W ℓ ↦ V p j.val) :=
      (measurable_pi_apply j.val).comp hV
    exact h.norm.pow_const 2
  have hN : Measurable N := (continuous_blockMass i.1).measurable.comp hV
  change Measurable (fun p ↦ N p/D p)
  exact hN.div hD

theorem one_le_pinnedBlockMass (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    1≤blockMass (pinnedRowCandidate A z i) i.1 := by
  have h := Finset.single_le_sum (f := fun j : Fin W ↦ ‖pinnedRowCandidate A z i (i.1,j)‖^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i.2)
  rw [Prod.eta,pinnedRowCandidate_at_pin,norm_one,one_pow] at h
  exact h

theorem inverseOverlapRowShare_ge_inv_rowMass (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    (∑ j : AdjacentRowColumns R i, ‖pinnedRowCandidate A z i j.val‖^2)⁻¹≤
      inverseOverlapRowShare R A z i := by
  unfold inverseOverlapRowShare
  rw [← one_div]
  exact div_le_div_of_nonneg_right (one_le_pinnedBlockMass A z i) (by positivity)

theorem inverseOverlapRowShare_nonneg (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    0 ≤ inverseOverlapRowShare R A z i := by
  unfold inverseOverlapRowShare blockMass
  positivity

set_option maxHeartbeats 900000 in
theorem ofReal_inverseOverlapByAdjugate_eq_rowShares (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hR : ∀ k, R k k) (A : BandMatrix W ℓ) (z : ℂ)
    (hz : A.charpoly.IsRoot z)
    (hM : ∀ i, (principalMinor (shiftedBandMatrix A z) i).det≠0) :
    ENNReal.ofReal (inverseOverlapByAdjugate (A-z • 1))=
      ∑ i, gaussianRowSpectralMark W A z i (Function.Embedding.subtype (fun j ↦ R i.1 j.1))*
        ENNReal.ofReal (3*inverseOverlapRowShare R A z i) := by
  let S : BandMatrix W ℓ := A-z • 1
  let P : BandMatrix W ℓ := spectralResidueProjector A z
  let v (i : Site W ℓ) := pinnedRowCandidate A z i
  let V (i : Site W ℓ) := ∑ j : AdjacentRowColumns R i, ‖v i j.val‖^2
  have hV (i : Site W ℓ) : 0<V i := by
    let a : AdjacentRowColumns R i := ⟨i,hR _⟩
    have h := Finset.single_le_sum (f := fun j : AdjacentRowColumns R i ↦ ‖v i j.val‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    change ‖pinnedRowCandidate A z i i‖^2≤V i at h
    rw [pinnedRowCandidate_at_pin,norm_one,one_pow] at h
    exact zero_lt_one.trans_le h
  have hP (i j : Site W ℓ) :
      ‖P j i‖^2=‖P i i‖^2*‖v i j‖^2 := by
    unfold P v
    rw [spectralResidueProjector_entry_eq_pinnedColumn A hz i j i (hM i),norm_mul,mul_pow]
  have hSum : inverseOverlapByAdjugate S=(∑ i : Site W ℓ, ∑ j : Fin W, ‖P (i.1,j) i‖^2)/(W:ℝ) := by
    let D := ‖S.charpoly.coeff 1‖^2
    let a (i : Site W ℓ) (j : Fin W) := ‖S.adjugate (i.1,j) i‖^2
    have h (i : Site W ℓ) : (∑ j : Fin W, ‖P (i.1,j) i‖^2)=(∑ j : Fin W, a i j)/D := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ ↦ by
        unfold P a D S
        rw [norm_spectralResidueProjector_eq_shiftedAdjugate,div_pow])
    have hA : (∑ b : Fin ℓ, ∑ j : Fin W, ∑ i : Fin W, ‖S.adjugate (b,j) (b,i)‖^2)=
        ∑ i : Site W ℓ, ∑ j : Fin W, a i j := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    unfold inverseOverlapByAdjugate inverseOverlapAdjugateNumerator
    rw [hA]
    change (∑ i, ∑ j, a i j)/(W:ℝ)/D=_
    simp_rw [h]
    rw [← Finset.sum_div]
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [hSum,Finset.sum_div]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  apply Finset.sum_congr rfl
  intro i _
  rw [gaussianRowSpectralMark_eq_columnProjectorMass R hW _ _ _ hz (hM i)]
  have hNonneg : 0≤(∑ j : AdjacentRowColumns R i, ‖P j.val i‖^2)/(3*(W:ℝ)) := by positivity
  rw [← ENNReal.ofReal_mul hNonneg]
  apply congrArg ENNReal.ofReal
  have hSum₁ : (∑ j : Fin W, ‖P (i.1,j) i‖^2)=‖P i i‖^2*blockMass (v i) i.1 := by
    rw [blockMass,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ hP i (i.1,j))
  have hSum₂ : (∑ j : AdjacentRowColumns R i, ‖P j.val i‖^2)=‖P i i‖^2*V i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ hP i j.val)
  change (∑ j : Fin W, ‖P (i.1,j) i‖^2)/(W:ℝ)=
    ((∑ j : AdjacentRowColumns R i, ‖P j.val i‖^2)/(3*(W:ℝ)))*(3*(blockMass (v i) i.1/V i))
  rw [hSum₁,hSum₂]
  have hW' : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
  field_simp [(hV i).ne']

end NHBandPoisson
