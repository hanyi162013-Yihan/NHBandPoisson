module

public import CrossoverCountBulkFinite
public import PoissonColumnReduction

/-! Full uniform interpolation, Corollary 16.2. The bounded-aspect part
is unconditional. Any sequence violating uniformity must have aspect
tending to infinity, where the two laws have the same Poisson limit.
This argument uses only the full-range Laplace limit and the ring
one-point estimate in that regime. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

theorem tendsto_crossoverBandwidth_of_diverging_aspect
    (l k : ℕ→ℕ) (hA : Tendsto (fun n ↦ (l n+1:ℝ)/((1+k n:ℕ):ℝ)) atTop atTop) :
    Tendsto (fun n ↦ ((1+k n:ℕ):ℝ)/Real.sqrt (((1+k n)*(l n+1):ℕ):ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ poissonAspectRoot (1+k n) (l n+1)) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp hA).congr fun n ↦ ?_
    have he := poissonAspectRoot_sq (show 1≤1+k n by omega) (l n+1)
    rw [Nat.cast_add (l n),Nat.cast_one] at he
    simp only [Function.comp_apply,← he,Real.sqrt_sq (poissonAspectRoot_pos (by omega : 1≤1+k n)
      (by omega : 1≤l n+1)).le]
  simpa only [Function.comp_def,poissonAspectRoot,inv_div] using tendsto_inv_atTop_zero.comp h

set_option maxHeartbeats 2100000 in
theorem eventually_crossoverCountApprox_infinite_limit
    (hLap : PoissonFullRangeLaplace) (hRing : PoissonNearOnePoint)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/((1+k n:ℕ):ℝ)) atTop atTop)
    (a : ℕ→ℂ) (ha : ∀ n,a n∈bulk δ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,CrossoverCountApprox B hB (l n) (k n) (a n) ε := by
  let W n := 1+k n
  let L n := l n+1
  let s n := crossoverEffectiveTime (l n) (k n) (a n)
  have hs (n) : 0<s n := crossoverEffectiveTime_pos_of_bulk hδ (ha n) _ _
  have ht : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hA
    have hd : 0<1-‖a n‖^2 := by
      have h : ‖a n‖^2≤1-δ := ha n
      linarith
    apply (le_div_iff₀ hd).mpr
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
  have hW : ∀ n,1≤W n := fun n ↦ by unfold W; omega
  have hL : ∀ n,1≤L n := fun n ↦ Nat.succ_pos _
  have hGrow : Tendsto W atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hk
  have hScale := tendsto_crossoverBandwidth_of_diverging_aspect l k hA
  have he (n) : Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ))=Real.sqrt ((W n*L n:ℕ):ℝ) := by
    unfold W L
    rw [Nat.mul_comm,Nat.cast_mul,Nat.cast_add (l n),Nat.cast_one]
  let P n := crossoverBulkSpectralLaw (l n) (k n) (a n)
  let Q n := crossoverFiniteTimeLaw (s n)
  have hP : Tendsto P atTop (𝓝 piInversePlanarPoissonLaw) := by
    unfold P crossoverBulkSpectralLaw
    simp_rw [he]
    exact tendsto_sqrtSizePoisson_fullRange hLap growingWidthBulkDensityRate hδ hδ' hW hL ha hGrow hScale
  have hQeq (n : ℕ) : Q n=crossoverCenterPointProcessLaw (hs n) := dite_eq_left (hs n)
  have hQ : Tendsto Q atTop (𝓝 piInversePlanarPoissonLaw) :=
    (tendsto_crossoverCenterPointProcessLaw_poisson_of_fullRange hLap growingWidthBulkDensityRate s hs ht).congr
      (fun n ↦ (hQeq n).symm)
  let μ (p : ProbabilityMeasure PlanarVagueMeasure) := (crossoverCountReadoutLaw p B hB:Measure V)
  let p : Ioi (0:ℝ) := ⟨Real.pi⁻¹,inv_pos.mpr Real.pi_pos⟩
  have hM : crossoverCountFirstMoment (μ piInversePlanarPoissonLaw)=
      ∑ i,ENNReal.ofReal (volume.real (B i)*Real.pi⁻¹) := crossoverCountFirstMoment_piInverse hB hb
  refine eventually_exists_crossoverCountCoupling_of_firstMoments (fun n ↦ μ (P n))
    (fun n ↦ μ (Q n)) (μ piInversePlanarPoissonLaw) ?_
    (tendsto_countAtom_of_proportionalPoisson p hP hB hb hNull ?_)
    (tendsto_countAtom_of_proportionalPoisson p hQ hB hb hNull ?_) ?_ ?_ hε
  · rw [hM]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  · exact fun n i ↦ ae_scaledBand_windowMass_eq_count _ _ (hB i)
  · intro n i
    rw [hQeq]
    exact ((isCrossoverCenterPointProcessLaw (hs n)).ae_windowMass_eq_count
      (hs n) (hB i) (hb i)).mono fun _ h ↦ h.symm
  · rw [hM]
    unfold μ P crossoverBulkSpectralLaw
    simp_rw [he,crossoverCountFirstMoment_scaledBand]
    exact tendsto_finsetSum _ fun i _ ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (poisson_expanded_sqrtSize_windowMean hRing hδ hδ' hW hL hScale hGrow ha (hB i) (hb i))
  · rw [hM]
    unfold μ Q
    simp_rw [crossoverCountFirstMoment_finiteTime _ hB hb]
    exact tendsto_const_nhds

theorem eventually_uniform_crossoverCountApprox_of_fullRange
    (hLap : PoissonFullRangeLaplace) (hRing : PoissonNearOnePoint)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (l k : ℕ→ℕ) (hLen : ∀ᶠ n in atTop,3≤l n+1) (hk : Tendsto k atTop atTop)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ a∈bulk δ,CrossoverCountApprox B hB (l n) (k n) a ε := by
  classical
  by_contra hNo
  obtain ⟨φ,hφ,hh⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNo)
  push Not at hh
  choose a ha hBad using hh
  have hA : Tendsto (fun n ↦ (l (φ n)+1:ℝ)/((1+k (φ n):ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro S
    filter_upwards [hφ.eventually (eventually_uniform_crossoverCountApprox_bounded
      hδ hδ'.le l k hLen hk hB hb S hε)] with n hn
    exact le_of_not_gt fun h ↦ hBad n (hn _ (ha n) h.le)
  obtain ⟨n,hn⟩ := (eventually_crossoverCountApprox_infinite_limit hLap hRing hδ hδ'
    (l ∘ φ) (k ∘ φ) (hk.comp hφ) hA a ha hB hb hNull hε).exists
  exact hBad n hn

/-- The uniform matrix statement in Corollary 16.2 at all aspect ratios,
with the analytic inputs of the expanded Poisson theorem explicit. -/
theorem eventually_uniform_crossoverCountApprox_of_paper_inputs
    (hRing : PoissonColumnOnePoint finiteRingDensity)
    (hPath : PoissonColumnOnePoint finiteOpenDensity)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hDecay : PoissonNearColumnDecay) (hTail : PoissonOpenDerivativeTail)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (l k : ℕ→ℕ) (hLen : ∀ᶠ n in atTop,3≤l n+1) (hk : Tendsto k atTop atTop)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ a∈bulk δ,CrossoverCountApprox B hB (l n) (k n) a ε :=
  eventually_uniform_crossoverCountApprox_of_fullRange
    (poisson_column_laplace (poisson_column_estimates_of_paper_inputs hRing hPath hMultiple hDecay hTail))
    (poissonNearOnePoint_of_column hRing) hδ hδ' l k hLen hk hB hb hNull hε

end NHBandPoisson
