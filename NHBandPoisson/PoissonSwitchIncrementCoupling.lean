module

public import NHBandPoisson.PoissonClippedSwitchBlockSumCoupling
public import NHBandPoisson.PoissonTrimmedSwitchCount

/-! Disjoint macroscopic intervals admit simultaneous approximations
by independent finite Poisson restrictions. The centered normalized
error in each component tends to zero in square mean. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw)

def poissonSwitchTrimStarts (a b r : ℝ) (j : Fin (poissonSwitchTrimUnits a b r)) : ℝ :=
  poissonSwitchTrimStart a r+(j.val:ℝ)

def poissonSwitchTrimIntensity (a b r : ℝ) : Measure ℂ :=
  volume.restrict (poissonUnitBlockDisk (poissonSwitchTrimStarts a b r) (Real.sqrt r))

instance (a b r : ℝ) : IsFiniteMeasure (poissonSwitchTrimIntensity a b r) := by
  constructor
  rw [poissonSwitchTrimIntensity,Measure.restrict_apply_univ]
  exact FinitePlanarPoisson.boundedWindow_volume_lt_top (isBounded_poissonUnitBlockDisk _ _)

def poissonClippedTrimmedSwitchCountScaled (a b r : ℝ) (q : FinitePlanarPoisson.State) : ℝ :=
  (Real.sqrt r)⁻¹*clippedPoissonSwitchBlock (poissonSwitchTrimStarts a b r) (Real.sqrt r) ⌊Real.sqrt r⌋₊ q

theorem measurable_poissonClippedTrimmedSwitchCountScaled (a b r : ℝ) :
    Measurable (poissonClippedTrimmedSwitchCountScaled a b r) :=
  (measurable_clippedPoissonSwitchBlock _ _ _).const_mul _

theorem memLp_poissonClippedTrimmedSwitchCountScaled_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → FinitePlanarPoisson.State} (hf : Measurable f) (a b r : ℝ) :
    MemLp (poissonClippedTrimmedSwitchCountScaled a b r ∘ f) 2 μ := by
  have hBlock : MemLp (clippedPoissonSwitchBlock (poissonSwitchTrimStarts a b r)
      (Real.sqrt r) ⌊Real.sqrt r⌋₊ ∘ f) 2 μ := by
    apply (memLp_const ((poissonSwitchTrimUnits a b r:ℝ)*(⌊Real.sqrt r⌋₊:ℝ))).mono'
      ((measurable_clippedPoissonSwitchBlock _ _ _).comp hf).aestronglyMeasurable
    apply ae_of_all
    intro p
    have h := clippedPoissonSwitchBlock_mem_Icc (poissonSwitchTrimStarts a b r) (Real.sqrt r) ⌊Real.sqrt r⌋₊ (f p)
    rw [Function.comp_apply,Real.norm_of_nonneg h.1]
    simpa only [Fintype.card_fin] using h.2
  exact hBlock.const_mul _

set_option maxHeartbeats 6000000 in
theorem exists_poissonSwitchIncrementCouplings {I : Type} [Fintype I] (a b : I → ℝ)
    (hA : ∀ i, 0 ≤ a i) (hAB : ∀ i, a i ≤ b i)
    (hSep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (r : ℕ → ℝ) (hR₀ : ∀ n, 0 ≤ r n) (hR : Tendsto r atTop atTop) :
    ∃ P : ℕ → Measure (State × (I → FinitePlanarPoisson.State)),
      (∀ n, (P n).map Prod.fst = law) ∧
      (∀ n, (P n).map Prod.snd = Measure.pi (fun i ↦ stateLaw (poissonSwitchTrimIntensity (a i) (b i) (r n)))) ∧
      ∀ i, Tendsto (fun n ↦ Var[fun p ↦ poissonSwitchIncrementScaled (a i) (b i) (r n) p.1 -
        poissonClippedTrimmedSwitchCountScaled (a i) (b i) (r n) (p.2 i);P n]) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := exists_poissonClippedSwitchBlockSumCoupling
  have hDisk (n : ℕ) : ∀ i j, i ≠ j →
      ∀ k : Fin (poissonSwitchTrimUnits (a i) (b i) (r n)),
        ∀ l : Fin (poissonSwitchTrimUnits (a j) (b j) (r n)),
      2*(Real.sqrt (r n)+2) ≤ dist (poissonSwitchTrimStarts (a i) (b i) (r n) k)
        (poissonSwitchTrimStarts (a j) (b j) (r n) l) := by
    intro i j hij k l
    rcases hSep i j hij with h | h
    · exact poissonSwitchTrimDisk_distance_ge h (hR₀ n) k l
    · rw [dist_comm]
      exact poissonSwitchTrimDisk_distance_ge h (hR₀ n) l k
  have hLoc (n : ℕ) := h (J:=fun i ↦ Fin (poissonSwitchTrimUnits (a i) (b i) (r n)))
    (fun i ↦ poissonSwitchTrimStarts (a i) (b i) (r n)) (Real.sqrt_nonneg _) (hDisk n) ⌊Real.sqrt (r n)⌋₊
  choose P hP hQ hClipped using hLoc
  refine ⟨P,hP,hQ,?_⟩
  intro i
  let π (n : ℕ) : MeasurePreserving Prod.fst (P n) law := ⟨measurable_fst,hP n⟩
  have (n : ℕ) : IsProbabilityMeasure (P n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hP n ▸ inferInstance)
  let X (n : ℕ) (p : State × (I → FinitePlanarPoisson.State)) :=
    poissonSwitchIncrementScaled (a i) (b i) (r n) p.1
  let T (n : ℕ) (p : State × (I → FinitePlanarPoisson.State)) :=
    poissonTrimmedSwitchCountScaled (a i) (b i) (r n) p.1
  let Y (n : ℕ) (p : State × (I → FinitePlanarPoisson.State)) :=
    poissonClippedTrimmedSwitchCountScaled (a i) (b i) (r n) (p.2 i)
  have hX n : MemLp (X n) 2 (P n) :=
    ((memLp_poissonSwitchCountRealBetween (mul_nonneg (hA i) (hR₀ n))
      (mul_le_mul_of_nonneg_right (hAB i) (hR₀ n))).const_mul _).comp_measurePreserving (π n)
  have hT n : MemLp (T n) 2 (P n) :=
    (memLp_poissonTrimmedSwitchCountScaled _ _ _).comp_measurePreserving (π n)
  have hY n : MemLp (Y n) 2 (P n) :=
    memLp_poissonClippedTrimmedSwitchCountScaled_comp ((measurable_pi_apply i).comp measurable_snd) _ _ _
  have hTrim : Tendsto (fun n ↦ Var[X n-T n;P n]) atTop (𝓝 0) := by
    have hV (n : ℕ) : Var[X n-T n;P n] = Var[poissonSwitchIncrementScaled (a i) (b i) (r n) -
        poissonTrimmedSwitchCountScaled (a i) (b i) (r n);law] := by
      change Var[(poissonSwitchIncrementScaled (a i) (b i) (r n) -
        poissonTrimmedSwitchCountScaled (a i) (b i) (r n)) ∘ Prod.fst;P n] = _
      have hm := (measurable_poissonSwitchIncrementScaled (a i) (b i) (r n)).sub
        (measurable_poissonTrimmedSwitchCountScaled (a i) (b i) (r n))
      rw [← variance_map hm.aemeasurable measurable_fst.aemeasurable,hP n]
    simp_rw [hV]
    exact (tendsto_variance_poissonSwitchIncrementScaled_sub_trimmed (hA i) (hAB i)).comp hR
  let d := b i-a i
  let U (s : ℝ) := C*Real.exp (-(⌊Real.sqrt s⌋₊:ℝ)/64)+
    (⌊Real.sqrt s⌋₊:ℝ)^2*Real.exp (-(Real.pi*(Real.sqrt s)^2))
  have hTY : Tendsto (fun n ↦ Var[T n-Y n;P n]) atTop (𝓝 0) := by
    have hU : Tendsto (fun n ↦ d^2*(r n*U (r n))) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_apply,U] using
        ((tendsto_poissonSwitchTrim_clippedError hC.le).comp hR).const_mul (d^2)
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ variance_nonneg _ _) _ hU
    filter_upwards [hR.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    let a₀ := poissonSwitchTrimStarts (a i) (b i) (r n)
    let F (p : State × (I → FinitePlanarPoisson.State)) :=
      (∑ k, (poissonUnitSwitchCount (a₀ k) p.1:ℝ))-
        clippedPoissonSwitchBlock a₀ (Real.sqrt (r n)) ⌊Real.sqrt (r n)⌋₊ (p.2 i)
    let m := poissonSwitchTrimUnits (a i) (b i) (r n)
    have he : T n-Y n = fun p ↦ (Real.sqrt (r n))⁻¹ * F p := by
      funext p
      simp only [T,Y,F,a₀,poissonTrimmedSwitchCountScaled,poissonClippedTrimmedSwitchCountScaled,
        poissonSwitchTrimStarts,Pi.sub_apply,mul_sub]
    have hF : Var[F;P n] ≤ (m:ℝ)^2*U (r n) := by
      simpa only [F,a₀,m,Fintype.card_fin,U] using hClipped n i
    have hM : (m:ℝ) ≤ d*r n := poissonSwitchTrimUnits_cast_le (hAB i) (hR₀ n)
    have hU₀ : 0 ≤ U (r n) := by unfold U; positivity
    have hM₂ := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ) ≤ m) hM 2
    rw [he,variance_const_mul,inv_pow,Real.sq_sqrt (hR₀ n)]
    calc
      _ ≤ (r n)⁻¹*((d*r n)^2*U (r n)) := mul_le_mul_of_nonneg_left
        (hF.trans (mul_le_mul_of_nonneg_right hM₂ hU₀)) (inv_nonneg.mpr hn.le)
      _ = _ := by field_simp [hn.ne']
  have hU : Tendsto (fun n ↦ 2*(Var[X n-T n;P n]+Var[T n-Y n;P n])) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hTrim.add hTY).const_mul (2:ℝ)
  apply squeeze_zero (fun _ ↦ variance_nonneg _ _) (fun n ↦ ?_) hU
  change Var[X n-Y n;P n] ≤ _
  have he : X n-Y n = (X n-T n)+(T n-Y n) := by abel
  rw [he]
  exact variance_add_le_two_mul_add ((hX n).sub (hT n)) ((hT n).sub (hY n))

end NHBandPoisson.PlanarPoissonSample
