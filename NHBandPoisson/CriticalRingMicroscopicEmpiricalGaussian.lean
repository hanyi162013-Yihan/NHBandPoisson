module

public import NHBandPoisson.CriticalRingWindowLogEdgePair
public import NHBandPoisson.CyclicAverageSecondMoment
public import NHBandPoisson.IndependentEmpiricalWeakLimit

/-! The empirical distribution of the microscopic log edges has
vanishing mean-square error against each bounded continuous test. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def ringScaledLogEdgeAverage {L : ℕ} (W : ℝ) (g : ℝ → ℝ) (x : Fin L → ℝ) : ℝ :=
  ((L:ℝ)⁻¹)*(∑ j : Fin L, g (ringScaledLogMassEdge W j x))

def ringScaledLogEdgeEmpiricalLaw (k : ℕ) (W : ℝ) (x : Fin (k+1) → ℝ) :
    ProbabilityMeasure ℝ :=
  empiricalObservationLaw (fun j ↦ ringScaledLogMassEdge W
    ⟨j%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ x) k

theorem integral_ringScaledLogEdgeEmpiricalLaw (k : ℕ) (W : ℝ) (x : Fin (k+1) → ℝ)
    (g : ℝ → ℝ) :
    (∫ z, g z ∂(ringScaledLogEdgeEmpiricalLaw k W x : Measure ℝ)) = ringScaledLogEdgeAverage W g x := by
  unfold ringScaledLogEdgeEmpiricalLaw ringScaledLogEdgeAverage
  rw [integral_empiricalObservationLaw,← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (⟨j.val%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k+1)) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [hj]

theorem abs_ringScaledLogEdgeAverage_le {L : ℕ} (hL : 0 < L) (W : ℝ)
    {g : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |g x| ≤ B) (x : Fin L → ℝ) :
    |ringScaledLogEdgeAverage W g x| ≤ B := by
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  unfold ringScaledLogEdgeAverage
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hL'.le)]
  calc
    _ ≤ ((L:ℝ)⁻¹)*(∑ j : Fin L, |g (ringScaledLogMassEdge W j x)|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hL'.le)
    _ ≤ ((L:ℝ)⁻¹)*(∑ _ : Fin L, B) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hB _) (inv_nonneg.mpr hL'.le)
    _ = B := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_assoc,inv_mul_cancel₀ hL'.ne',one_mul]

theorem measurable_ringScaledLogEdgeAverage {L : ℕ} (W : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (ringScaledLogEdgeAverage (L := L) W g) :=
  (Finset.measurable_sum _ fun j _ ↦ hg.comp (measurable_ringScaledLogMassEdge _ j)).const_mul _

theorem ringScaledLogEdgeAverage_sub_const {L : ℕ} (hL : 0 < L) (W : ℝ)
    (g : ℝ → ℝ) (a : ℝ) (x : Fin L → ℝ) :
    ringScaledLogEdgeAverage W g x-a = ringScaledLogEdgeAverage W (fun z ↦ g z-a) x := by
  unfold ringScaledLogEdgeAverage
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_sub,← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'),one_mul]

theorem integral_ringWindowLogEdgePair_shift
    (W L : ℕ) [NeZero L] (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    {g : ℝ → ℝ} (hg : Measurable g) (i j : Fin L) :
    let P := (ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))
    (∫ x, g (ringScaledLogMassEdge (W:ℝ) i x)*g (ringScaledLogMassEdge (W:ℝ) (i+j) x) ∂P) =
      ∫ x, g (ringScaledLogMassEdge (W:ℝ) 0 x)*g (ringScaledLogMassEdge (W:ℝ) j x) ∂P := by
  intro P
  let H (p : ℝ × ℝ) := g p.1*g p.2
  have hH : Measurable H := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hMap := congrArg ProbabilityMeasure.toMeasure
    (ringWindowPhysicalBlockMassProbability_map_scaledLogEdgePair_shift W L left hU i j)
  change P.map (ringScaledLogMassEdgePair (W:ℝ) i (i+j)) =
    P.map (ringScaledLogMassEdgePair (W:ℝ) 0 j) at hMap
  change (∫ x, H (ringScaledLogMassEdgePair (W:ℝ) i (i+j) x) ∂P) =
    ∫ x, H (ringScaledLogMassEdgePair (W:ℝ) 0 j x) ∂P
  rw [← integral_map (measurable_ringScaledLogMassEdgePair _ _ _).aemeasurable hH.aestronglyMeasurable,
    hMap,integral_map (measurable_ringScaledLogMassEdgePair _ _ _).aemeasurable hH.aestronglyMeasurable]

theorem integral_sq_ringScaledLogEdgeAverage_eq_pairAverage
    (W L : ℕ) [NeZero L] (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hGB : ∀ x, |g x| ≤ B) :
    let P := (ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))
    (∫ x, (ringScaledLogEdgeAverage (W:ℝ) g x)^2 ∂P) =
      ((L:ℝ)⁻¹)*(∑ j : Fin L, ∫ x, g (ringScaledLogMassEdge (W:ℝ) 0 x)*
        g (ringScaledLogMassEdge (W:ℝ) j x) ∂P) := by
  intro P
  let F (j : Fin L) (x : Fin L → ℝ) := g (ringScaledLogMassEdge (W:ℝ) j x)
  have hF (j : Fin L) : Measurable (F j) := hg.comp (measurable_ringScaledLogMassEdge _ _)
  apply integral_cyclicAverage_sq P F hF hB (fun _ _ ↦ hGB _)
  intro i j
  exact integral_ringWindowLogEdgePair_shift W L left hU hg i j

set_option maxHeartbeats 11000000 in
theorem tendsto_abs_pairAverage_ringWindowMicroscopicCenteredLogEdges
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (g : BoundedContinuousFunction ℝ ℝ) :
    let γ := centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal
    let a := ∫ z, g z ∂(γ : Measure ℝ)
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let L := k n+1
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) L (left n) (U n) : Measure (Fin L → ℝ))
      ((L:ℝ)⁻¹)*(∑ j : Fin L,
        |∫ x, (g (ringScaledLogMassEdge W 0 x)-a)*(g (ringScaledLogMassEdge W j x)-a) ∂P|))
      atTop (𝓝 0) := by
  intro γ a
  let L (n : ℕ) := k n+1
  let W (n : ℕ) := m n+2
  let P (n : ℕ) := (ringWindowPhysicalBlockMassProbability (W n) (L n) (left n) (U n) : Measure (Fin (L n) → ℝ))
  let f (x : ℝ) := g x-a
  let B := 2*‖g‖
  let V (n : ℕ) (j : Fin (L n)) := ∫ x, f (ringScaledLogMassEdge (W n:ℝ) 0 x)*
    f (ringScaledLogMassEdge (W n:ℝ) j x) ∂P n
  have hg (x : ℝ) : |g x| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
  have ha : |a| ≤ ‖g‖ := abs_integral_le_bound_of_forall_abs_le _ hg
  have hB : 0 ≤ B := by unfold B; positivity
  have hF (x : ℝ) : |f x| ≤ B :=
    (abs_sub _ _).trans ((add_le_add (hg x) ha).trans_eq (by dsimp [B]; ring))
  have hf : Continuous f := g.continuous.sub continuous_const
  have hHB (p : ℝ × ℝ) : |f p.1*f p.2| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hF _) (hF _) (abs_nonneg _) hB
  let H : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
    ⟨⟨fun p ↦ f p.1*f p.2,(hf.comp continuous_fst).mul (hf.comp continuous_snd)⟩,
      ⟨2*B^2,fun p q ↦ by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans ((add_le_add (hHB p) (hHB q)).trans_eq (by ring))⟩⟩
  have hMean : (∫ x, f x ∂(γ : Measure ℝ)) = 0 := by
    have hI : Integrable g (γ : Measure ℝ) := integrable_of_measurable_abs_le g.continuous.measurable hg
    change (∫ x, g x-a ∂(γ : Measure ℝ)) = 0
    rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have hG : (∫ p, H p ∂(γ.prod γ : Measure (ℝ × ℝ))) = 0 := by
    change (∫ p, f p.1*f p.2 ∂(γ : Measure ℝ).prod (γ : Measure ℝ)) = 0
    rw [integral_prod_mul _ _,hMean,zero_mul]
  have hV (n : ℕ) (j : Fin (L n)) : |V n j| ≤ B^2 :=
    abs_integral_le_bound_of_forall_abs_le (P n)
      (fun x ↦ hHB (ringScaledLogMassEdge (W n:ℝ) 0 x,ringScaledLogMassEdge (W n:ℝ) j x))
  have hSeq (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) (j : ∀ n, Fin (L (ψ n)))
      (hNear : Tendsto (fun n ↦ (j n).val) atTop atTop)
      (hFar : Tendsto (fun n ↦ L (ψ n)-(j n).val) atTop atTop) :
      Tendsto (fun n ↦ V (ψ n) (j n)) atTop (𝓝 0) := by
    have h := tendsto_ringWindowPhysicalScaledLogEdgePair_of_long_separation
      (m ∘ ψ) (k ∘ ψ) (fun n ↦ hk (ψ n)) (hK.comp hψ) (hWidth.comp hψ) hA₀
      (hψ.eventually hLower) (hψ.eventually hUpper) (r ∘ ψ) (fun n ↦ hr (ψ n))
      (hRadius.comp hψ) (U ∘ ψ) (fun n ↦ hU (ψ n)) (fun n ↦ hSub (ψ n)) (hψ.eventually hCount)
      (left ∘ ψ) (fun _ ↦ 0) j hNear hFar
    have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h H
    change Tendsto _ atTop (𝓝 (∫ p, H p ∂(γ.prod γ : Measure (ℝ × ℝ)))) at hT
    rw [hG] at hT
    refine hT.congr fun n ↦ ?_
    let E := ringScaledLogMassEdgePair (W (ψ n):ℝ) (0:Fin (L (ψ n))) (j n)
    have hE : Measurable E := measurable_ringScaledLogMassEdgePair _ _ _
    simp only [zero_add]
    change (∫ p, H p ∂(P (ψ n)).map E) = V (ψ n) (j n)
    rw [integral_map hE.aemeasurable H.continuous.measurable.aestronglyMeasurable]
    rfl
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hCast : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n ↦ hb.trans_le (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · intro ε hε
    obtain ⟨R,hUnif⟩ := exists_eventually_fin_separation_of_vanishing_far_selections L V hSeq (half_pos hε)
    have hErr : Tendsto (fun n ↦ B^2*((2*R:ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp hCast).const_mul (B^2*((2*R:ℕ):ℝ))
    filter_upwards [hUnif,hErr.eventually (Iio_mem_nhds (half_pos hε))] with n hn hErr'
    change ((L n:ℝ)⁻¹)*(∑ j, |V n j|) < ε
    have hAv := finAverage_le_of_separated_bound (Nat.succ_pos (k n)) R (fun j ↦ |V n j|)
      (sq_nonneg B) (half_pos hε).le (hV n) (fun j hj hj' ↦ (hn j hj hj').le)
    change B^2*((2*R:ℕ):ℝ)/(L n:ℝ) < ε/2 at hErr'
    exact hAv.trans_lt (by linarith only [hErr'])


theorem tendsto_integral_sq_ringWindowEmpiricalLogEdge_sub_gaussian
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (g : BoundedContinuousFunction ℝ ℝ) :
    let γ := centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal
    let a := ∫ z, g z ∂(γ : Measure ℝ)
    Tendsto (fun n ↦
      ∫ x, (ringScaledLogEdgeAverage ((m n+2:ℕ):ℝ) g x-a)^2
        ∂(ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
          Measure (Fin (k n+1) → ℝ))) atTop (𝓝 0) := by
  intro γ a
  let f (x : ℝ) := g x-a
  let B := 2*‖g‖
  have hg (x : ℝ) : |g x| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
  have ha : |a| ≤ ‖g‖ := abs_integral_le_bound_of_forall_abs_le (γ : Measure ℝ) hg
  have hB : 0 ≤ B := by unfold B; positivity
  have hF (x : ℝ) : |f x| ≤ B :=
    (abs_sub _ _).trans ((add_le_add (hg x) ha).trans_eq (by dsimp [B]; ring))
  have hf : Measurable f := g.continuous.measurable.sub_const _
  have h := tendsto_abs_pairAverage_ringWindowMicroscopicCenteredLogEdges
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount left g
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) h
  simp_rw [ringScaledLogEdgeAverage_sub_const (Nat.succ_pos (k n))]
  rw [integral_sq_ringScaledLogEdgeAverage_eq_pairAverage (m n+2) (k n+1) (left n) (hU n) hf hB hF]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ le_abs_self _) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem tendsto_measureReal_ringWindowEmpiricalLogEdge_sub_gaussian
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (g : BoundedContinuousFunction ℝ ℝ) {ε : ℝ} (hε : 0 < ε) :
    let γ := centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal
    let a := ∫ z, g z ∂(γ : Measure ℝ)
    Tendsto (fun n ↦
      (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
        Measure (Fin (k n+1) → ℝ)).real
          {x | ε < |(∫ z, g z ∂(ringScaledLogEdgeEmpiricalLaw (k n) ((m n+2:ℕ):ℝ) x :
            Measure ℝ))-a|}) atTop (𝓝 0) := by
  intro γ a
  let X (n : ℕ) (x : Fin (k n+1) → ℝ) := ringScaledLogEdgeAverage ((m n+2:ℕ):ℝ) g x-a
  let P (n : ℕ) := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
    Measure (Fin (k n+1) → ℝ))
  have hg (x : ℝ) : |g x| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
  have ha : |a| ≤ ‖g‖ := abs_integral_le_bound_of_forall_abs_le (γ : Measure ℝ) hg
  simp_rw [integral_ringScaledLogEdgeEmpiricalLaw]
  change Tendsto (fun n ↦ (P n).real {x | ε < |X n x|}) atTop (𝓝 0)
  have h := tendsto_integral_sq_ringWindowEmpiricalLogEdge_sub_gaussian
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount left g
  have hLim : Tendsto (fun n ↦ (∫ x, (X n x)^2 ∂P n)/ε^2) atTop (𝓝 0) := by
    simpa only [zero_div] using h.div_const (ε^2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hLim
  have hX : Measurable (X n) := (measurable_ringScaledLogEdgeAverage _ g.continuous.measurable).sub_const _
  have hI : Integrable (fun x ↦ (X n x)^2) (P n) := by
    apply integrable_of_measurable_abs_le (M := (2*‖g‖)^2) (hX.pow_const 2)
    intro x
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    have hB := (abs_sub _ _).trans (add_le_add
      (abs_ringScaledLogEdgeAverage_le (Nat.succ_pos (k n)) ((m n+2:ℕ):ℝ) hg x) ha)
    rw [← two_mul] at hB
    exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have hTail := mul_meas_ge_le_integral_of_nonneg (μ := P n) (ae_of_all _ fun x ↦ sq_nonneg (X n x))
    hI (ε^2)
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε)).trans hTail
  intro x hx
  change ε^2 ≤ (X n x)^2
  rw [← sq_abs (X n x)]
  exact pow_le_pow_left₀ hε.le (le_of_lt hx) 2

end NHBandPoisson
