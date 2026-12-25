module

public import NHBandPoisson.CrossoverBulkPhysicalMixedKernel
public import NHBandPoisson.CrossoverRankOneRegularTraceLagDecay
public import NHBandPoisson.GinibreRingInverseSummability

/-! Geometric inverse decay bounds the mixed physical convolution
uniformly over cyclic lengths and bulk energies. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory
open scoped BigOperators Fin.CommRing Fin.IntCast Topology

namespace NHBandPoisson

theorem exists_sum_norm_crossoverBulkPhysicalMixedKernel_le {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (l : ℕ),3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      (∑ j : Fin (l+1),‖crossoverBulkPhysicalMixedKernel a j‖)≤C := by
  obtain ⟨A,u,hA,hu,hu₁,hInv⟩ := exists_crossoverRankOneFlatInverse_entry_geometric hδ
  obtain ⟨B,v,hB,hv,hv₁,hLag⟩ := exists_crossoverRankOneRegularTraceLagCoefficient_geometric hδ
  let M := A+B*(2*(1-v)⁻¹)
  have hM : 0≤M := by unfold M; positivity
  refine ⟨729*M,by positivity,?_⟩
  intro l hl a ha
  have ha₁ : ‖a‖≤1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [ha,hδ])
  have hq₀ : 0≤‖a‖^2 := sq_nonneg _
  have hq₁ : ‖a‖^2≤1 := by linarith only [ha,hδ]
  have hs (c : Fin 9) : ‖crossoverBulkTermScalar a c‖≤1 := by
    fin_cases c <;> simp [crossoverBulkTermScalar,ha₁]
  have hLeft (c : Fin 9) : ‖crossoverBulkFlatLeftScalar c‖≤1 := by
    fin_cases c <;> norm_num [crossoverBulkFlatLeftScalar, norm_div]
  have hRight (d : Fin 9) : ‖crossoverBulkFlatRightScalar a d‖≤1 := by
    fin_cases d <;> try simp [crossoverBulkFlatRightScalar]
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hq₁)]
    linarith only [hq₀]
  have hPos (c : Fin 9) (s : Fin 3) : ‖(crossoverBulkPositiveTraceStencil c s:ℂ)/2‖≤1 := by
    fin_cases c <;> fin_cases s <;>
      norm_num [crossoverBulkPositiveTraceStencil, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hComp (d : Fin 9) (s : Fin 3) :
      ‖(-Complex.I)*(crossoverBulkCompactTraceStencil (‖a‖^2) d s:ℂ)‖≤1 := by
    fin_cases d <;> fin_cases s <;>
      simp [crossoverBulkCompactTraceStencil] <;>
      linarith only [hq₁]
  have hBase (c d : Fin 9) : (∑ j : Fin (l+1),‖crossoverBulkMixedBaseKernel a c d j‖)≤M := by
    let t := crossoverRankOneRegularTermTemplate l c
    have H : ‖(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (ginibreSiteEdgeLabel t.colSite t.offset)
        (ginibreSiteEdgeLabel t.rowSite 0)‖≤A :=
      (hInv l hl a ha _ _ _ _).trans (mul_le_of_le_one_right hA.le (pow_le_one₀ hu.le hu₁.le))
    calc
      _ ≤ ∑ j : Fin (l+1),((if j=0 then A else 0)+B*v^(cyclicBlockDistance j 0)) := by
        apply Finset.sum_le_sum
        intro j _
        unfold crossoverBulkMixedBaseKernel
        apply (norm_sub_le _ _).trans
        apply add_le_add
        · by_cases hj : j=0
          · rw [if_pos hj]
            by_cases hd : d=c
            · rw [if_pos ⟨hd,hj⟩,norm_mul]
              exact (mul_le_of_le_one_right (norm_nonneg _) (hs c)).trans H
            · rw [if_neg (fun h ↦ hd h.1),norm_zero]
              exact hA.le
          · rw [if_neg hj,if_neg (fun h ↦ hj h.2),norm_zero]
        · simp only [norm_mul]
          have hcd : ‖crossoverBulkTermScalar a c‖*‖crossoverBulkTermScalar a d‖≤1 :=
            (mul_le_of_le_one_right (norm_nonneg _) (hs d)).trans (hs c)
          apply le_trans _ (hLag l hl a ha c d j)
          exact ((mul_le_of_le_one_right (by positivity) (hRight c)).trans
            (mul_le_of_le_one_right (by positivity) (hLeft d))).trans
            (mul_le_of_le_one_right (norm_nonneg _) hcd)
      _ ≤ M := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
          ← Finset.mul_sum,cyclicBlockDistance_comm _ (0:Fin (l+1))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_pow_cyclicBlockDistance_le (0:Fin (l+1)) hv.le hv₁) hB.le)
  let K (c d : Fin 9) (j : Fin (l+1)) := crossoverBulkMixedStencilKernel (crossoverBulkMixedBaseKernel a c d)
      (fun u ↦ (crossoverBulkPositiveTraceStencil c u:ℂ)/2)
      (fun v ↦ (-Complex.I)*(crossoverBulkCompactTraceStencil (‖a‖^2) d v:ℂ))
      (fun u ↦ Int.cast (crossoverBulkTraceStencilOffset u))
      (fun v ↦ Int.cast (crossoverBulkTraceStencilOffset v)) j
  have hK (c d : Fin 9) : (∑ j,‖K c d j‖)≤9*M := by
    apply (norm_sum_crossoverBulkMixedStencilKernel_le _ _ _ _ _).trans
    have hp : (∑ s : Fin 3,‖(crossoverBulkPositiveTraceStencil c s:ℂ)/2‖)≤3 := by
      simpa using Finset.sum_le_sum (fun s (_ : s∈(Finset.univ : Finset (Fin 3))) ↦ hPos c s)
    have hc : (∑ s : Fin 3,‖(-Complex.I)*(crossoverBulkCompactTraceStencil (‖a‖^2) d s:ℂ)‖)≤3 := by
      simpa using Finset.sum_le_sum (fun s (_ : s∈(Finset.univ : Finset (Fin 3))) ↦ hComp d s)
    have h := mul_le_mul (mul_le_mul hp hc (by positivity) (by norm_num)) (hBase c d)
      (by positivity) (by norm_num : (0:ℝ)≤3*3)
    simpa only [show (3*3:ℝ)=9 by norm_num] using h
  change (∑ j : Fin (l+1),‖∑ c,∑ d,K c d j‖)≤_
  calc
    _ ≤ ∑ j : Fin (l+1),∑ c,∑ d,‖K c d j‖ := by
      exact Finset.sum_le_sum fun j _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ norm_sum_le _ _)
    _ = ∑ c,∑ d,∑ j : Fin (l+1),‖K c d j‖ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ ≤ ∑ _c : Fin 9,∑ _d : Fin 9,9*M :=
      Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ hK c d
    _ = _ := by simp; ring

end NHBandPoisson
