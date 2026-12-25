module

public import NHBandPoisson.CrossoverSourcePositiveStateCost
public import NHBandPoisson.CrossoverSourcePositivePhysicalTube
public import NHBandPoisson.CrossoverSourceShiftedPositivePathLimit
public import NHBandPoisson.GinibrePhysicalSchurMixedCost

/-! The leading microscopic positive source cost is a Riemann sum of
the physical Gram readout, uniformly on compact good frame tubes. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator Topology ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

def crossoverSourcePositiveFiniteCost {k l : ℕ} (W : ℝ) (T : M[k+1]) (u : U[k+1,l]) : ℝ :=
  W * ginibreRingPhysicalSchurCost u ((((Real.sqrt (W*(l+1:ℝ)))⁻¹ : ℝ):ℂ) • T)

theorem crossoverSourcePositiveFiniteCost_eq_gridAverage {k l : ℕ} {W : ℝ} (hW : 0 < W)
    (T : M[k+1]) (u : U[k+1,l]) :
    let F := ginibreFrameSiteMass (ginibreFramePhysicalPrefix u)
    let S := frameMassThreePointAverage (finRotate (l+1)) F
    crossoverSourcePositiveFiniteCost W T u =
      ((∑ i, crossoverSourcePositiveMassTrace T (F i,S i))/(l+1:ℂ)).re := by
  intro F S
  have hCost (A : M[k+1]) : ginibreRingPhysicalSchurCost u A = ginibreSchurMassCost F A := by
    simp only [ginibreRingPhysicalSchurCost,ginibreSchurFrameCost,ginibreSchurFramePairing,
      ginibreSchurMassCost,Complex.re_sum,frameMassThreePointAverage,ginibreFrameSmoothedMass,F]
  unfold crossoverSourcePositiveFiniteCost
  rw [hCost,ginibreSchurMassCost_real_smul_source,← mul_assoc,inv_pow,Real.sq_sqrt
    (mul_nonneg hW.le (by positivity))]
  have hScale : W*(W*(l+1:ℝ))⁻¹ = (l+1:ℝ)⁻¹ := by field_simp
  rw [hScale]
  unfold ginibreSchurMassCost crossoverSourcePositiveMassTrace S
  have hC : (l+1:ℂ) = ((l+1:ℝ):ℂ) := by push_cast; rfl
  rw [hC,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.re_sum,mul_comm]

set_option maxHeartbeats 11500000 in
theorem exists_eventually_crossoverSourcePositiveFiniteCost_sub_le_on_compact_joint {k : ℕ}
    (K : Set X[k+1]) (hK : IsCompact K) (J : Set M[k+1]) (hJ : IsCompact J)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ l in atTop, ∀ {W : ℝ}, 0 < W → ∀ T ∈ J, ∀ u : U[k+1,l],
      crossoverClosedTangentStatePath (k+1) l u ∈ K →
      (∀ i, ‖ginibreFrameAnchoredPrefix u i‖ ≤ B) → (∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i) ≤ r) →
      |crossoverSourcePositiveFiniteCost W T u-crossoverSourcePositiveContinuumCost T
        (crossoverClosedTangentStatePath (k+1) l u)| ≤ ε := by
  let A (p : X[k+1] × unitInterval) := crossoverSourcePositiveStateGram p.1 p.2
  have hA : Continuous A := ((continuous_crossoverSourcePositiveStateGram _).comp continuous_fst).eval continuous_snd
  let D (p : X[k+1] × unitInterval) := (A p,A p)
  let L := J ×ˢ (D '' (K ×ˢ (univ : Set unitInterval)))
  let H (p : M[k+1] × (M[k+1] × M[k+1])) := crossoverSourcePositiveMassTrace p.1 p.2
  have hL : IsCompact L := hJ.prod ((hK.prod isCompact_univ).image (hA.prodMk hA))
  have hAt : ∀ x ∈ L, ContinuousAt H x := by
    rintro ⟨T,x⟩ ⟨_,y,_,rfl⟩
    exact continuousAt_crossoverSourcePositiveMassTrace_joint _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (crossoverSourcePositiveStateGram_posDef y.1 y.2).isUnit)
  obtain ⟨ρ,hρ,hClose⟩ := Metric.mem_uniformity_dist.mp
    (hL.uniformContinuousAt_of_continuousAt H hAt
      (Metric.dist_mem_uniformity (by positivity : 0 < ε/3)))
  let P := crossoverQuadraticGramPath (k+1)
  let K₁ := P '' K
  have hK₁ : IsCompact K₁ := hK.image (continuous_crossoverQuadraticGramPath _)
  have hPos : ∀ p ∈ K₁, ∀ t, (Matrix.of (p t)).PosDef := by
    rintro _ ⟨v,_,rfl⟩ t
    exact crossoverQuadraticGramPath_posDef (k+1) v t
  have hNorm := eventually_norm_crossoverSourceGramCongruencePath_sub_le_on_compact K₁ hK₁ hPos
    (show 0 < ρ/4 by positivity)
  let R (p : M[k+1] × X[k+1]) := crossoverSourcePositiveStateTrace p.1 p.2
  have hR := eventually_norm_crossoverSourceGridAverage_sub_le_on_compact (R '' (J ×ˢ K))
    ((hJ.prod hK).image continuous_crossoverSourcePositiveStateTrace_joint) (show 0 < ε/3 by positivity)
  obtain ⟨r₀,C,hr₀,hC,hTube⟩ := exists_crossoverSourcePositive_physicalTube k hB
  let r := min r₀ (ρ/(4*C))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [hNorm,hR] with l hn hRₙ W hW T hT u hu hG hGi hSize
  let x := crossoverClosedTangentStatePath (k+1) l u
  let e := finRotate (l+1)
  let F := ginibreFrameSiteMass (ginibreFramePhysicalPrefix u)
  let S := frameMassThreePointAverage e F
  let s (i : Fin (l+1)) := crossoverGridEndpoint l i.castSucc
  let Q := crossoverSourcePositiveStateGram x
  let f (i : Fin (l+1)) := crossoverSourcePositiveMassTrace T (F i,S i)
  let g (i : Fin (l+1)) := R (T,x) (s i)
  have hDiff (i : Fin (l+1)) : ‖F i-Q (s i)‖ ≤ ρ/4 := by
    have h := hn (P x) (mem_image_of_mem _ hu)
    have hi := (ContinuousMap.norm_coe_le_norm
      (crossoverSourceGramCongruencePath (crossoverSourceGridGramAverage l (P x)) (P x)-Q) (s i)).trans h
    change ‖crossoverSourceGramCongruencePath (crossoverSourceGridGramAverage l (P x)) (P x) (s i)-Q (s i)‖ ≤ ρ/4 at hi
    exact (show ‖F i-Q (s i)‖ = ‖crossoverSourceGramCongruencePath (crossoverSourceGridGramAverage l (P x))
      (P x) (s i)-Q (s i)‖ by rw [crossoverSourceGramCongruencePath_closedState_at_grid]).le.trans hi
  have hSize' (i : Fin (l+1)) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i) ≤ r₀ :=
    (hSize i).trans (min_le_left _ _)
  have hStep (i : Fin (l+1)) : ‖crossoverRingFrameDifference e F i‖ ≤ ρ/4 := by
    refine (hTube u hG hGi hSize' i).2.2.2.2.trans ?_
    exact (mul_le_mul_of_nonneg_left ((hSize i).trans (min_le_right _ _)) hC.le).trans_eq (by field_simp [hC.ne'])
  have hSite (i : Fin (l+1)) : ‖f i-g i‖ ≤ ε/3 := by
    have hSm : ‖S i-F i‖ ≤ ρ/4 := by
      let d := crossoverRingFrameDifference e F
      have hEq : S i-F i = (1/3:ℂ) • (d i-d (e.symm i)) := by
        unfold S d frameMassThreePointAverage crossoverRingFrameDifference
        simp only [Equiv.apply_symm_apply]
        module
      rw [hEq,norm_smul,show ‖(1/3:ℂ)‖ = 1/3 by norm_num]
      have h := (norm_sub_le (d i) (d (e.symm i))).trans (add_le_add (hStep i) (hStep (e.symm i)))
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by linarith only [hρ])
    have hS : ‖S i-Q (s i)‖ ≤ ρ/2 :=
      (norm_sub_le_norm_sub_add_norm_sub _ (F i) _).trans ((add_le_add hSm (hDiff i)).trans_eq (by ring))
    have hDist : dist (T,(Q (s i),Q (s i))) (T,(F i,S i)) < ρ := by
      rw [Prod.dist_eq,dist_self,max_lt_iff,Prod.dist_eq,dist_comm (Q (s i)) (F i),dist_comm (Q (s i)) (S i),dist_eq_norm,dist_eq_norm,max_lt_iff]
      exact ⟨hρ,(hDiff i).trans_lt (by linarith only [hρ]),hS.trans_lt (half_lt_self hρ)⟩
    have hMem : (T,(Q (s i),Q (s i))) ∈ L := ⟨hT,(x,s i),⟨hu,mem_univ _⟩,rfl⟩
    have h : dist (g i) (f i) < ε/3 := (hClose hDist) hMem
    simpa only [dist_comm (g i) (f i),dist_eq_norm] using h.le
  have hAvg : ‖(∑ i, f i)/(l+1:ℂ)-(∑ i, g i)/(l+1:ℂ)‖ ≤ ε/3 := by
    rw [← sub_div,norm_div,← Finset.sum_sub_distrib,show (l+1:ℂ)=((l+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
    apply (div_le_iff₀ (by positivity : 0 < ((l+1:ℕ):ℝ))).mpr
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hSite i).trans_eq
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring))
  have hFinal : ‖(∑ i, f i)/(l+1:ℂ)-crossoverSourcePathIntegral (R (T,x))‖ ≤ ε := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((∑ i, g i)/(l+1:ℂ)) _).trans
      ((add_le_add hAvg (hRₙ (R (T,x)) (mem_image_of_mem _ ⟨hT,hu⟩))).trans (by linarith only [hε]))
  rw [crossoverSourcePositiveFiniteCost_eq_gridAverage hW]
  unfold crossoverSourcePositiveContinuumCost
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hFinal

theorem exists_eventually_crossoverSourcePositiveFiniteCost_sub_le_on_compact {k : ℕ}
    (K : Set X[k+1]) (hK : IsCompact K) (T : M[k+1]) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ l in atTop, ∀ {W : ℝ}, 0 < W → ∀ u : U[k+1,l],
      crossoverClosedTangentStatePath (k+1) l u ∈ K →
      (∀ i, ‖ginibreFrameAnchoredPrefix u i‖ ≤ B) → (∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i) ≤ r) →
      |crossoverSourcePositiveFiniteCost W T u-crossoverSourcePositiveContinuumCost T
        (crossoverClosedTangentStatePath (k+1) l u)| ≤ ε := by
  obtain ⟨r,hr,h⟩ := exists_eventually_crossoverSourcePositiveFiniteCost_sub_le_on_compact_joint
    K hK {T} isCompact_singleton hB hε
  refine ⟨r,hr,h.mono fun l hl W hW ↦ hl hW T (mem_singleton T)⟩

end NHBandPoisson
