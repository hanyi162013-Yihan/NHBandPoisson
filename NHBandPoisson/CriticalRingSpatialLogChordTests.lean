module

public import NHBandPoisson.CyclicAverageSparseNearPairLimit
public import NHBandPoisson.CriticalRingSpatialLogEdgeTests
public import NHBandPoisson.CriticalRingWindowDisjointLogMassChords
public import NHBandPoisson.WeakConvergenceVaryingReadout

/-! Spatial tests of log-mass differences over growing arcs converge
in mean square to their Gaussian average. The overlapping pairs
occupy a vanishing fraction of possible pairs of starting sites. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "γ" => (nearOriginRingMesoscopicGaussianProbability : Measure ℝ)

def ringSpatialLogChordAverage {L : ℕ} (W : ℝ) (b : Fin L) (H : unitInterval × ℝ → ℝ) (x : Fin L → ℝ) : ℝ :=
  ((L:ℝ)⁻¹)*(∑ j : Fin L, H (quadraticRingSiteTime j,ringScaledLogMassChord W j b x))

theorem measurable_ringSpatialLogChordAverage {L : ℕ} (W : ℝ) (b : Fin L) {H : unitInterval × ℝ → ℝ}
    (hH : Measurable H) : Measurable (ringSpatialLogChordAverage (L := L) W b H) :=
  (Finset.measurable_sum _ fun j _ ↦ hH.comp
    (measurable_const.prodMk (measurable_ringScaledLogMassChord _ j _))).const_mul _

theorem continuous_integral_spatialMesoscopicGaussianTest {H : unitInterval × ℝ → ℝ}
    (hH : Continuous H) {B : ℝ} (hB : ∀ p, |H p| ≤ B) :
    Continuous (fun t : unitInterval ↦ ∫ x, H (t,x) ∂γ) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ B)
    (Eventually.of_forall fun u ↦ (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB (u,x))
    (integrable_const _) (ae_of_all _ fun x ↦ (hH.comp (continuous_id.prodMk continuous_const)).tendsto t)

set_option maxHeartbeats 13000000 in
theorem tendsto_integral_sq_ringWindowSpatialLogChord_sub_gaussianTest
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hArc : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    {H : unitInterval × ℝ → ℝ} (hH : Continuous H)
    {B : ℝ} (hB : ∀ p, |H p| ≤ B) :
    let a : C(unitInterval, ℝ) := ⟨fun t ↦ ∫ z, H (t,z) ∂γ,continuous_integral_spatialMesoscopicGaussianTest hH hB⟩
    Tendsto (fun n ↦
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
        Measure (Fin (k n+1) → ℝ))
      ∫ x, (ringSpatialLogChordAverage ((m n+2:ℕ):ℝ) (b n) H x-unitIntervalPathMean a)^2 ∂P)
      atTop (𝓝 0) := by
  intro a
  let L (n : ℕ) := k n+1
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let μ (n : ℕ) := ringWindowPhysicalBlockMassProbability (m n+2) (L n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure (Fin (L n) → ℝ))
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure (Fin (L n) → ℝ)))
  let F (p : unitInterval × ℝ) := H p-a p.1
  let X (n : ℕ) (i : Fin (L n)) (x : Fin (L n) → ℝ) := F (quadraticRingSiteTime i,ringScaledLogMassChord (W n) i (b n) x)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (0,0))
  have ha (t : unitInterval) : |a t| ≤ B := abs_integral_le_bound_of_forall_abs_le γ (fun z ↦ hB (t,z))
  have hF : Continuous F := hH.sub (a.continuous.comp continuous_fst)
  have hFB (p : unitInterval × ℝ) : |F p| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hB p) (ha p.1)).trans_eq (by ring))
  have hX (n : ℕ) (i : Fin (L n)) : Measurable (X n i) := hF.measurable.comp
    (measurable_const.prodMk (measurable_ringScaledLogMassChord _ _ _))
  have hCenter (t : unitInterval) : ∫ x, F (t,x) ∂γ = 0 := by
    have hI : Integrable (fun x ↦ H (t,x)) γ := integrable_of_measurable_abs_le
      (hH.measurable.comp (measurable_const.prodMk measurable_id)) (fun x ↦ hB (t,x))
    change (∫ x, H (t,x)-a t ∂γ) = 0
    rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  let J (p : (unitInterval × unitInterval) × (ℝ × ℝ)) := F (p.1.1,p.2.1)*F (p.1.2,p.2.2)
  have hJ : Continuous J := (hF.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).mul (hF.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd)))
  have hJB (p : (unitInterval × unitInterval) × (ℝ × ℝ)) : |J p| ≤ (2*B)^2 := by
    change |F (p.1.1,p.2.1)*F (p.1.2,p.2.2)| ≤ (2*B)^2
    rw [abs_mul,pow_two]
    exact mul_le_mul (hFB _) (hFB _) (abs_nonneg _) (by positivity)
  let G : BoundedContinuousFunction ((unitInterval × unitInterval) × (ℝ × ℝ)) ℝ :=
    ⟨⟨J,hJ⟩,⟨2*(2*B)^2,fun p q ↦ by
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add (hJB p) (hJB q)).trans_eq (by ring))⟩⟩
  have hSeq (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) (i j : ∀ n, Fin (L (ψ n)))
      (hSep : ∀ᶠ n in atTop, (b (ψ n)).val ≤ (j n).val ∧ (b (ψ n)).val ≤ L (ψ n)-(j n).val) :
      Tendsto (fun n ↦ ∫ x, X (ψ n) (i n) x*X (ψ n) (i n+j n) x ∂P (ψ n)) atTop (𝓝 0) := by
    let t (n : ℕ) := (quadraticRingSiteTime (i n),quadraticRingSiteTime (i n+j n))
    apply tendsto_of_subseq_tendsto
    intro η hη
    obtain ⟨s,_,φ,hφ,hSite⟩ := (isCompact_univ : IsCompact (univ : Set (unitInterval × unitInterval))).isSeqCompact
      (x := t ∘ η) (fun _ ↦ mem_univ _)
    let θ := η ∘ φ
    let τ := ψ ∘ θ
    have hθ : Tendsto θ atTop atTop := hη.comp hφ.tendsto_atTop
    have hτ : Tendsto τ atTop atTop := hψ.comp hθ
    let Q := nearOriginRingMesoscopicGaussianProbability.prod nearOriginRingMesoscopicGaussianProbability
    let Y (n : ℕ) (x : Fin (L (τ n)) → ℝ) :=
      (ringScaledLogMassChord (W (τ n)) (i (θ n)) (b (τ n)) x,
        ringScaledLogMassChord (W (τ n)) (i (θ n)+j (θ n)) (b (τ n)) x)
    have hY (n : ℕ) : Measurable (Y n) :=
      (measurable_ringScaledLogMassChord _ _ _).prodMk (measurable_ringScaledLogMassChord _ _ _)
    have hDisjoint : ∀ᶠ n in atTop,
        Disjoint (ringArcBonds (i (θ n)) (b (τ n))) (ringArcBonds (i (θ n)+j (θ n)) (b (τ n))) :=
      (hθ.eventually hSep).mono fun n hn ↦ disjoint_ringArcBonds_of_separation
        (i (θ n)) (j (θ n)) (b (τ n)) hn.1 hn.2
    have hPair : Tendsto (fun n ↦ (μ (τ n)).map (Y n)) atTop (𝓝 Q) :=
      tendsto_ringWindowPhysicalScaledDisjointLogMassChords_near_origin
        (m ∘ τ) (k ∘ τ) (fun n ↦ hk (τ n)) (hWidth.comp hτ) hA₀ hA
        (hτ.eventually hLower) (hτ.eventually hUpper) (r ∘ τ) (fun n ↦ hr (τ n))
        (hRadius.comp hτ) (U ∘ τ) (fun n ↦ hU (τ n)) (fun n ↦ hSub (τ n)) (hτ.eventually hCount)
        (left ∘ τ) (fun n ↦ b (τ n)) (fun n ↦ i (θ n)) (fun n ↦ i (θ n)+j (θ n))
        (fun n ↦ hb (τ n)) (hArc.comp hτ) (hRate.comp hτ) hDisjoint
    have hPush := tendsto_probabilityMeasure_map_of_varying_readout hPair
      (fun n (p : ℝ × ℝ) ↦ (t (θ n),p)) (fun _ ↦ measurable_const.prodMk measurable_id)
      (fun p ↦ (s,p)) (continuous_const.prodMk continuous_id)
      (fun ξ hξ p q hp ↦ (hSite.comp hξ).prodMk_nhds hp)
    have hTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPush G
    have hMean : (∫ p, G p ∂(Q.map (fun p ↦ (s,p)) : Measure ((unitInterval × unitInterval) × (ℝ × ℝ)))) = 0 := by
      change (∫ p, G p ∂(Measure.prod γ γ).map (fun p ↦ (s,p))) = 0
      have hMeas : Measurable (fun p : ℝ × ℝ ↦ (s,p)) := measurable_const.prodMk measurable_id
      rw [integral_map hMeas.aemeasurable G.continuous.measurable.aestronglyMeasurable]
      change (∫ p : ℝ × ℝ, F (s.1,p.1)*F (s.2,p.2) ∂(Measure.prod γ γ)) = _
      rw [integral_prod_mul (μ := γ) (ν := γ) (fun x ↦ F (s.1,x)) (fun x ↦ F (s.2,x)),hCenter,hCenter,mul_zero]
    rw [hMean] at hTest
    refine ⟨φ,hTest.congr fun n ↦ ?_⟩
    let M (p : ℝ × ℝ) := (t (θ n),p)
    have hM : Measurable M := measurable_const.prodMk measurable_id
    change (∫ p, G p ∂((P (τ n)).map (Y n)).map M) = _
    rw [integral_map hM.aemeasurable G.continuous.measurable.aestronglyMeasurable]
    exact integral_map (hY n).aemeasurable (G.continuous.measurable.comp hM).aestronglyMeasurable
  have hLen : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ (b n).isLt.le) hArc
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hFrac : Tendsto (fun n ↦ ((b n).val:ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
    have h := hRate.div_const A₀
    rw [zero_div] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h
    filter_upwards [hLower] with n hn
    have hWL := (le_div_iff₀ (hW n)).mp hn
    rw [div_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (hW n) hA₀) (by rwa [mul_comm])
  have hAvg := tendsto_integral_sq_cyclicAverage_of_sparse_near_pair_integrals L (fun n ↦ (b n).val)
    (fun _ ↦ Nat.succ_pos _) hFrac P X hX (mul_nonneg (by norm_num) hB₀) (fun _ _ _ ↦ hFB _) hSeq
  let D (n : ℕ) := ringPathSiteMean (L n) a
  let S (n : ℕ) := ringSpatialLogChordAverage (L := L n) (W n) (b n) H
  have hEq (n : ℕ) (x : Fin (L n) → ℝ) :
      ((L n:ℝ)⁻¹)*(∑ i, X n i x) = S n x-D n := by
    simp only [X,F,S,D,ringSpatialLogChordAverage,ringPathSiteMean_apply,Finset.sum_sub_distrib,
      mul_sub,div_eq_inv_mul]
  simp_rw [hEq] at hAvg
  have hI (n : ℕ) : Integrable (fun x ↦ (S n x-D n)^2) (P n) := by
    have hD (x : Fin (L n) → ℝ) : |S n x-D n| ≤ 2*B := by
      rw [← hEq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hFB (quadraticRingSiteTime i,ringScaledLogMassChord (W n) i (b n) x)))
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k n))),one_mul]
    refine integrable_of_measurable_abs_le (M := (2*B)^2)
      (((measurable_ringSpatialLogChordAverage _ _ hH.measurable).sub_const _).pow_const 2) fun x ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs (S n x-D n)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD x) 2
  exact tendsto_integral_sq_of_movingCenter P S (fun _ ↦ measurable_ringSpatialLogChordAverage _ _ hH.measurable)
    (tendsto_ringPathSiteMean L (fun _ ↦ Nat.succ_pos _) hLen a) (Eventually.of_forall hI) hAvg

end NHBandPoisson
