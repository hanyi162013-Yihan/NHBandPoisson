module

public import NHBandPoisson.CrossoverConeActualMarkovContinuity
public import NHBandPoisson.CrossoverCholeskyEndpointInverse
public import Mathlib.Topology.MetricSpace.Sequences

/-! The Cholesky chart is a homeomorphism onto the positive cone,
and the actual Markov transition is jointly weakly continuous. -/

@[expose] public noncomputable section

open Bornology Filter Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "P[" k "]" => CrossoverPositiveCone k

private theorem norm_matrix_le_sqrt_norm_gram {k : ℕ} (A : M[k]) :
    ‖A‖ ≤ Real.sqrt ‖A*Aᴴ‖ := by
  apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr
  intro i j
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (norm_nonneg _)]
  have hD : ((A*Aᴴ) i i).re = ∑ l, ‖A i l‖^2 := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
      Complex.re_sum,Complex.ofReal_re,Complex.sq_norm]
  calc
    _ ≤ (∑ l, ‖A i l‖^2) := Finset.single_le_sum (f := fun l ↦ ‖A i l‖^2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    _ = ((A*Aᴴ) i i).re := hD.symm
    _ ≤ ‖(A*Aᴴ) i i‖ := Complex.re_le_norm _
    _ ≤ _ := Matrix.norm_entry_le_entrywise_sup_norm _

set_option maxHeartbeats 2400000 in
theorem continuous_crossoverPositiveConeCholeskyFactor (k : ℕ) :
    Continuous (crossoverPositiveConeCholeskyFactor k) := by
  let A := crossoverPositiveConeCholeskyFactor k
  let e := crossoverPositiveConeCholeskyChart k
  let : FirstCountableTopology M[k+1] :=
    inferInstanceAs (FirstCountableTopology (Fin (k+1) → Fin (k+1) → ℂ))
  apply continuous_iff_seqContinuous.mpr
  intro u P hU
  change Tendsto (A ∘ u) atTop (𝓝 (A P))
  have hVal : Tendsto (fun n ↦ (u n).val) atTop (𝓝 P.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hU
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto _ hVal).subset_closedBall (0 : M[k+1])
  have hA (n : ℕ) : ‖A (u n)‖ ≤ Real.sqrt R := by
    refine (norm_matrix_le_sqrt_norm_gram (A (u n))).trans (Real.sqrt_le_sqrt ?_)
    rw [crossoverPositiveConeCholeskyFactor_gram]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hR (Set.mem_range_self n)
  by_contra hBad
  obtain ⟨N,hN,hAvoid⟩ := not_tendsto_iff_exists_frequently_notMem.mp hBad
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hN
  have hBad' : ∃ᶠ n in atTop, ε ≤ dist ((A ∘ u) n) (A P) :=
    hAvoid.mono fun n hn ↦ le_of_not_gt fun h ↦ hn (hBall h)
  let S : Set M[k+1] := Metric.closedBall 0 (Real.sqrt R) ∩ {B | ε ≤ dist B (A P)}
  have hClosed : IsClosed S :=
    Metric.isClosed_closedBall.inter (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hBounded : Bornology.IsBounded S := Metric.isBounded_closedBall.subset Set.inter_subset_left
  have hFreq : ∃ᶠ n in atTop, (A ∘ u) n ∈ S := hBad'.mono fun n hn ↦
    ⟨by simpa only [Metric.mem_closedBall,dist_zero_right,Function.comp_apply] using hA n,hn⟩
  obtain ⟨B,hB,φ,hφ,hTo⟩ := tendsto_subseq_of_frequently_bounded hBounded hFreq
  have hB' : B ∈ closure S := hB
  rw [hClosed.closure_eq] at hB'
  have hSep : ε ≤ dist B (A P) := hB'.2
  let G (D : M[k+1]) := D*Dᴴ
  have hG : Continuous G := continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  have hGφ : G ∘ ((A ∘ u) ∘ φ) = (fun n ↦ (u n).val) ∘ φ :=
    funext fun n ↦ crossoverPositiveConeCholeskyFactor_gram k (u (φ n))
  have hGram : B*Bᴴ = P.val := by
    have hLim : Tendsto (G ∘ ((A ∘ u) ∘ φ)) atTop (𝓝 (G B)) :=
      hG.continuousAt.tendsto.comp hTo
    rw [hGφ] at hLim
    exact tendsto_nhds_unique hLim (hVal.comp hφ.tendsto_atTop)
  have hRow (i j : Fin (k+1)) : Continuous (fun D : M[k+1] ↦ D i j) := continuous_id.matrix_elem i j
  have hTr : B.IsLowerTriangular := by
    intro i j hij
    apply (isClosed_eq (hRow i j) continuous_const).mem_of_tendsto hTo
    exact Eventually.of_forall fun n ↦
      (crossoverCholeskyStateFromEndpoints_lower_and_diag k (e.symm (u (φ n)))).1 hij
  have hD (i : Fin (k+1)) : 0 ≤ (B i i).re ∧ (B i i).im = 0 := by
    have hRe := Complex.continuous_re.comp (hRow i i)
    have hIm := Complex.continuous_im.comp (hRow i i)
    apply ((isClosed_le continuous_const hRe).inter (isClosed_eq hIm continuous_const)).mem_of_tendsto hTo
    apply Eventually.of_forall
    intro n
    change 0 ≤ (A (u (φ n)) i i).re ∧ (A (u (φ n)) i i).im = 0
    have hh := (crossoverCholeskyStateFromEndpoints_lower_and_diag k (e.symm (u (φ n)))).2 i
    change A (u (φ n)) i i = _ at hh
    rw [hh,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨Real.exp_nonneg _,rfl⟩
  have hDet : B.det ≠ 0 := by
    intro hB₀
    apply ((Matrix.isUnit_iff_isUnit_det _).mp P.property.isUnit).ne_zero
    rw [← hGram,Matrix.det_mul,hB₀,zero_mul]
  have hDiag (i : Fin (k+1)) : 0 < B i i := by
    apply Complex.pos_iff.mpr
    obtain ⟨hR₀,hI₀⟩ := hD i
    refine ⟨lt_of_le_of_ne hR₀ ?_,hI₀.symm⟩
    intro hR'
    rw [Matrix.det_of_isLowerTriangular _ hTr] at hDet
    apply (Finset.prod_ne_zero_iff.mp hDet) i (Finset.mem_univ _)
    exact Complex.ext (hR'.symm.trans Complex.zero_re.symm) (hI₀.trans Complex.zero_im.symm)
  obtain ⟨p,hp⟩ := exists_crossoverCholeskyStateFromEndpoints_of_lower B hTr hDiag
  have hP : e p = P := by
    apply Subtype.ext
    rw [crossoverPositiveConeCholeskyChart_val,hp]
    exact hGram
  have hEq : B = A P := by
    have h := congrArg Prod.snd hp
    change (crossoverCholeskyStateFromEndpoints k p).2 = B at h
    have h' : e.symm P = p := e.symm_apply_eq.mpr hP.symm
    unfold A crossoverPositiveConeCholeskyFactor
    rw [h']
    exact h.symm
  rw [hEq,dist_self] at hSep
  exact (not_lt_of_ge hSep) hε

theorem continuous_crossoverPositiveConeCholeskyChart_symm (k : ℕ) :
    Continuous (crossoverPositiveConeCholeskyChart k).symm :=
  continuous_of_continuous_crossoverCholeskyEndpointMatrix k _
    (continuous_crossoverPositiveConeCholeskyFactor k)

def crossoverPositiveConeCholeskyHomeomorph (k : ℕ) : Y[k] ≃ₜ P[k+1] where
  toEquiv := (crossoverPositiveConeCholeskyChart k).toEquiv
  continuous_toFun := continuous_crossoverPositiveConeCholeskyChart k
  continuous_invFun := continuous_crossoverPositiveConeCholeskyChart_symm k

theorem continuous_crossoverFreeWeylConeTransition (k : ℕ) :
    Continuous (fun p : ℝ × P[k+1] ↦ crossoverFreeWeylConeTransition p.1 k p.2) := by
  let e := crossoverPositiveConeCholeskyChart k
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  have hChart : Continuous (fun p : ℝ × P[k+1] ↦
      (e.symm p.2,crossoverFreeCholeskyCoordinateLaw p.1 v k)) :=
    ((continuous_crossoverPositiveConeCholeskyChart_symm k).comp continuous_snd).prodMk
      ((continuous_crossoverFreeCholeskyCoordinateLaw v k).comp continuous_fst)
  simp_rw [crossoverFreeWeylConeTransition_eq,crossoverFreeCholeskyCoordinateTransition]
  exact (ProbabilityMeasure.continuous_map (continuous_crossoverPositiveConeCholeskyChart k)).comp
    ((continuous_probabilityMeasure_map_family (continuous_crossoverCholeskyEndpointLeftTranslate k)).comp hChart)

theorem continuous_integral_crossoverFreeWeylConeKernel (k : ℕ) (g : BoundedContinuousFunction P[k+1] ℝ) :
    Continuous (fun p : ℝ × P[k+1] ↦ ∫ q, g q ∂crossoverFreeWeylConeKernel p.1 k p.2) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
    (continuous_crossoverFreeWeylConeTransition k)

end NHBandPoisson
