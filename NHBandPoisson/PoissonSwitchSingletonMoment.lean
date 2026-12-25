module

public import NHBandPoisson.FourProductMomentComparison
public import NHBandPoisson.PoissonClippedSwitchBlockCoupling
public import NHBandPoisson.PoissonUnitSwitchHigherMoments

/-! A separated centered count has a small mixed moment against
three other centered counts, even when those three overlap. -/

@[expose] public noncomputable section

open Function MeasureTheory Metric
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson.PlanarPoissonSample

private theorem integral_two_block_mul {Ω Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    {P : Measure Ω} {ν : Fin 2 → Measure Q} [∀ i, IsProbabilityMeasure (ν i)]
    {q : Ω → Fin 2 → Q} (hq : MeasurePreserving q P (Measure.pi ν))
    {f g : Q → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫ p, f (q p 0)*g (q p 1) ∂P) =
      (∫ p, f (q p 0) ∂P)*(∫ p, g (q p 1) ∂P) := by
  let e := MeasurableEquiv.piFinTwo (fun _ ↦ Q)
  have he : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (ν 1)) :=
    measurePreserving_piFinTwo ν
  have h := integral_map (μ:=P) (he.comp hq).measurable.aemeasurable
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable
  rw [(he.comp hq).map_eq] at h
  change (∫ p : Q × Q, f p.1*g p.2 ∂(ν 0).prod (ν 1)) = (∫ p, f (q p 0)*g (q p 1) ∂P) at h
  have h₀ := integral_map (μ:=P) ((measurePreserving_eval ν 0).comp hq).measurable.aemeasurable
    hf.aestronglyMeasurable
  have h₁ := integral_map (μ:=P) ((measurePreserving_eval ν 1).comp hq).measurable.aemeasurable
    hg.aestronglyMeasurable
  rw [((measurePreserving_eval ν 0).comp hq).map_eq] at h₀
  rw [((measurePreserving_eval ν 1).comp hq).map_eq] at h₁
  change _ = (∫ p, f (q p 0) ∂P) at h₀
  change _ = (∫ p, g (q p 1) ∂P) at h₁
  rw [← h,integral_prod_mul,h₀,h₁]

theorem memLp_centeredPoissonUnitSwitchCount (a : ℝ) :
    MemLp (centeredPoissonUnitSwitchCount a) 2 law :=
  (memLp_real_poissonUnitSwitchCount a).sub (memLp_const _)

set_option maxHeartbeats 5000000 in
theorem exists_abs_integral_centeredPoissonUnitSwitchCount_prod_le_of_separated :
    ∃ C > (0:ℝ), ∃ M > (0:ℝ), ∀ (d : ℕ) (_hd : 8 ≤ d) (a : ℝ) (b : Fin 3 → ℝ)
      (_hDist : ∀ j, (d:ℝ) ≤ dist a (b j)),
      |∫ p, ∏ i : Fin 4, centeredPoissonUnitSwitchCount (Fin.cases a b i) p ∂law| ≤
        Real.sqrt (C*Real.exp (-(d:ℝ)/64)+(d:ℝ)^2*Real.exp (-(Real.pi*((d:ℝ)/4)^2))) *
          (4*Real.sqrt (5^7*((1+d+4/Real.pi)^8+4*M))+(d+4/Real.pi)^3) := by
  obtain ⟨C,hC,hCouple⟩ := exists_poissonClippedSwitchBlocksCoupling
  obtain ⟨M,hM,hMom⟩ := exists_integral_abs_centeredPoissonUnitSwitchCount_pow_le 8
  refine ⟨C,hC,M,hM,fun d hd a b hDist ↦ ?_⟩
  let R := (d:ℝ)/4
  let c : Fin 2 → Fin 3 → ℝ := ![fun _ ↦ a,b]
  have hSep (i j : Fin 2) (hij : i ≠ j) (k l : Fin 3) : 2*(R+2) ≤ dist (c i k) (c j l) := by
    have h : 2*(R+2) ≤ (d:ℝ) := by
      have : (8:ℝ) ≤ d := by exact_mod_cast hd
      dsimp [R]
      linarith
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h.trans (hDist l)
    · exact h.trans (by rw [dist_comm]; exact hDist k)
    · exact (hij rfl).elim
  obtain ⟨P,hP,hQ,hErr⟩ := hCouple c (R:=R) (by unfold R; positivity) hSep d
  let ν (i : Fin 2) := FinitePlanarPoisson.stateLaw (volume.restrict (poissonUnitBlockDisk (c i) R))
  have (i : Fin 2) : IsFiniteMeasure ((volume : Measure ℂ).restrict (poissonUnitBlockDisk (c i) R)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isBounded_poissonUnitBlockDisk (c i) R).measure_lt_top⟩
  have (i : Fin 2) : IsProbabilityMeasure (ν i) := by unfold ν; infer_instance
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hP⟩
  let τ : MeasurePreserving Prod.snd P (Measure.pi ν) := ⟨measurable_snd,hQ⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hP ▸ inferInstance)
  let L := 4/Real.pi
  have hL : 0 ≤ L := by unfold L; positivity
  let Z (s : ℝ) (q : FinitePlanarPoisson.State) := clippedFiniteRestrictedUnitSwitchCount s R d q-L
  have hZ s : Measurable (Z s) := (measurable_clippedFiniteRestrictedUnitSwitchCount s R d).sub_const _
  have hZB (s : ℝ) (q : FinitePlanarPoisson.State) : |Z s q| ≤ d+L := by
    have h₀ : 0 ≤ clippedFiniteRestrictedUnitSwitchCount s R d q := by
      unfold clippedFiniteRestrictedUnitSwitchCount
      positivity
    have h₁ : clippedFiniteRestrictedUnitSwitchCount s R d q ≤ (d:ℝ) := by
      unfold clippedFiniteRestrictedUnitSwitchCount
      exact_mod_cast min_le_left _ _
    exact abs_le.mpr ⟨by unfold Z; linarith,by unfold Z; linarith⟩
  let t : Fin 4 → ℝ := Fin.cases a b
  let X (i : Fin 4) : State × (Fin 2 → FinitePlanarPoisson.State) → ℝ :=
    centeredPoissonUnitSwitchCount (t i) ∘ Prod.fst
  let Y : Fin 4 → State × (Fin 2 → FinitePlanarPoisson.State) → ℝ :=
    Fin.cases (fun p ↦ Z a (p.2 0)) (fun j p ↦ Z (b j) (p.2 1))
  have hX i : Measurable (X i) := (measurable_centeredPoissonUnitSwitchCount _).comp measurable_fst
  have hY i : Measurable (Y i) := Fin.cases
    ((hZ a).comp ((measurable_pi_apply 0).comp measurable_snd))
    (fun j ↦ (hZ (b j)).comp ((measurable_pi_apply 1).comp measurable_snd)) i
  have hYB i p : |Y i p| ≤ d+L := Fin.cases (hZB a (p.2 0)) (fun j ↦ hZB (b j) (p.2 1)) i
  have hX₈ i : Integrable (fun p ↦ |X i p|^8) P :=
    π.integrable_comp_of_integrable (integrable_abs_centeredPoissonUnitSwitchCount_pow 8 (t i))
  have hXM i : (∫ p, |X i p|^8 ∂P) ≤ M := by
    change (∫ p, |centeredPoissonUnitSwitchCount (t i) p.1|^8 ∂P) ≤ M
    have h := integral_map (μ:=P) π.measurable.aemeasurable
      (((continuous_abs.measurable.comp (measurable_centeredPoissonUnitSwitchCount (t i))).pow_const 8).aestronglyMeasurable)
    rw [hP] at h
    exact h.symm.trans_le (hMom (t i))
  have hDiff i : MemLp (X i-Y i) 2 P :=
    ((memLp_centeredPoissonUnitSwitchCount (t i)).comp_measurePreserving π).sub
      (MemLp.of_bound (hY i).aestronglyMeasurable (d+L)
        (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hYB i p))
  have hE i : (∫ p, (X i p-Y i p)^2 ∂P) ≤
      C*Real.exp (-(d:ℝ)/64)+(d:ℝ)^2*Real.exp (-(Real.pi*R^2)) := by
    induction i using Fin.cases with
    | zero =>
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p ↦ ?_))) (hErr 0 0)
      change (((poissonUnitSwitchCount a p.1:ℝ)-L)-
        (clippedFiniteRestrictedUnitSwitchCount a R d (p.2 0)-L))^2 =
        ((poissonUnitSwitchCount a p.1:ℝ)-clippedFiniteRestrictedUnitSwitchCount a R d (p.2 0))^2
      ring
    | succ j =>
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p ↦ ?_))) (hErr 1 j)
      change (((poissonUnitSwitchCount (b j) p.1:ℝ)-L)-
        (clippedFiniteRestrictedUnitSwitchCount (b j) R d (p.2 1)-L))^2 =
        ((poissonUnitSwitchCount (b j) p.1:ℝ)-clippedFiniteRestrictedUnitSwitchCount (b j) R d (p.2 1))^2
      ring
  have hMean : (∫ p, X 0 p ∂P) = 0 :=
    have h := integral_map (μ:=P) π.measurable.aemeasurable
      (measurable_centeredPoissonUnitSwitchCount a).aestronglyMeasurable
    by
      rw [hP] at h
      exact h.symm.trans (integral_centeredPoissonUnitSwitchCount a)
  have hFac : (∫ p, ∏ i, Y i p ∂P) = (∫ p, Y 0 p ∂P)*(∫ p, ∏ j : Fin 3, Y j.succ p ∂P) := by
    simp only [Fin.prod_univ_succ]
    change (∫ p, Z a (p.2 0)*(∏ j : Fin 3, Z (b j) (p.2 1)) ∂P) =
      (∫ p, Z a (p.2 0) ∂P)*(∫ p, ∏ j : Fin 3, Z (b j) (p.2 1) ∂P)
    exact integral_two_block_mul τ (hZ a) (Finset.measurable_fun_prod _ (fun j _ ↦ hZ (b j)))
  have h := abs_integral_four_product_le_of_singleton_factorization hX hY hX₈ hDiff
    (add_nonneg (Nat.cast_nonneg _) hL) (fun i ↦ ae_of_all _ (hYB i)) hXM hE hMean hFac
  have hPull := integral_map (μ:=P) π.measurable.aemeasurable
    (Finset.measurable_fun_prod Finset.univ (fun i _ ↦ measurable_centeredPoissonUnitSwitchCount (t i))).aestronglyMeasurable
  rw [hP] at hPull
  change _ = (∫ p, ∏ i, X i p ∂P) at hPull
  rw [← hPull] at h
  simpa only [R,L,t,add_assoc] using h

end NHBandPoisson.PlanarPoissonSample
