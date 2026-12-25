module

public import CrossoverCountFiniteTime
public import PoissonExpandedCounts
public import NHBandPoisson.CrossoverDiskFactorialTest

/-! Finite-time interpolation in Corollary 16.2. The first factorial
density controls the matrix count first moment on any bounded window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 1700000 in
theorem tendsto_crossoverBulkOnePoint_finiteTime
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (l k : ℕ→ℕ) (hLen : ∀ᶠ n in atTop,3≤l n+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0≤τ)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/((1+k n:ℕ):ℝ)) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ n,a n∈bulk δ) {a₀ : ℂ} (ha₀ : a₀∈bulk δ) (hLim : Tendsto a atTop (𝓝 a₀))
    {R : ℝ} (hR : 0<R) :
    TendstoUniformlyOn (fun n ↦ crossoverBulkFiniteFactorialDensity (l n) (k n) 1 (a n))
      (fun _ ↦ Real.pi⁻¹) atTop (closedBall 0 R) := by
  have hw := tendsto_atTop_mono (fun n ↦ Nat.le_add_left (k n) 1) hk
  rcases hτ.eq_or_lt with hzero | hpos
  · subst τ
    obtain ⟨C,η,W₀,hC,hη,H⟩ := theorem1_5_ringGinibreCorrelationEstimate hδ hδ' hR.le 1 one_pos
    have herr : Tendsto (fun n ↦ ginibreCorrelationErrorScale (1+k n) (l n+1)) atTop (𝓝 0) := by
      have h := hA.sqrt
      rw [Real.sqrt_zero] at h
      exact h.congr fun n ↦ by
        rw [ginibreCorrelationErrorScale_eq_sqrt_ratio (by omega : 0<1+k n)]
        simp only [Nat.cast_add,Nat.cast_one]
    have hh := herr.const_mul C
    rw [mul_zero] at hh
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hLen,hw.eventually_ge_atTop W₀,hA.eventually_lt_const hη,hh.eventually_lt_const hε]
      with n hn hn' hr he x hx
    have hr' : ((l n+1:ℕ):ℝ)/(1+k n:ℕ)≤η := by
      simpa only [Nat.cast_add,Nat.cast_one] using hr.le
    have hu := H hn hn' hr' _ (ha n) x (by simpa only [mem_closedBall,dist_zero_right] using hx)
    have hV : squaredVandermonde x=1 := by simp [squaredVandermonde,Matrix.vandermonde]
    rw [ginibreFactorialDensity_one,hV,mul_one] at hu
    rw [dist_comm,Real.dist_eq]
    exact hu.trans_lt he
  · have ha₁ : ‖a₀‖<1 := by
      change ‖a₀‖^2≤1-δ at ha₀
      nlinarith
    have hW : Tendsto (fun n ↦ ((1+k n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hw
    have hl' : Tendsto (fun n ↦ (l n:ℝ)+1) atTop atTop :=
      (hA.pos_mul_atTop hpos hW).congr fun n ↦ div_mul_cancel₀ _ (by positivity)
    have hl : Tendsto l atTop atTop := by
      apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
      exact (tendsto_atTop_add_const_right atTop (-1) hl').congr fun n ↦ by ring
    have hf := (critical_crossover_throughout_bulk hpos l k hl hk hA a a₀ ha₁ hLim).1 0
    have h := (tendstoLocallyUniformly_iff_forall_isCompact.mp hf) _ (isCompact_closedBall 0 R)
    simpa only [show (0+1:ℕ)=1 from rfl,funext (crossoverCenterCanonicalFactorialDensity_rankOne
      (div_pos hpos (show 0<1-‖a₀‖^2 by nlinarith [norm_nonneg a₀])))] using h

set_option maxHeartbeats 1600000 in
theorem tendsto_crossoverBulkCountMean_of_onePoint
    (l k : ℕ→ℕ) (a : ℕ→ℂ)
    (hD : ∀ R>0,TendstoUniformlyOn
      (fun n ↦ crossoverBulkFiniteFactorialDensity (l n) (k n) 1 (a n))
      (fun _ ↦ Real.pi⁻¹) atTop (closedBall 0 R))
    {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Tendsto (fun n ↦ ENNReal.ofReal (∫ A,(scaledBandWindowCount (Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ)))
      (a n) B A:ℝ) ∂matrixLaw (1+k n) (l n+1))) atTop (𝓝 (ENNReal.ofReal (volume.real B*Real.pi⁻¹))) := by
  let D n := crossoverBulkFiniteFactorialDensity (l n) (k n) 1 (a n)
  let Q := windowTupleSet B 1
  have hQ : MeasurableSet Q := measurableSet_windowTupleSet hB _
  have hVol : volume Q=volume B := by
    change Measure.pi (fun _ : Fin 1 ↦ (volume:Measure ℂ)) (univ.pi (fun _ ↦ B))=_
    rw [Measure.pi_pi,Fin.prod_univ_one]
  have hFin : volume B≠∞ := ne_top_of_le_ne_top hb.isCompact_closure.measure_lt_top.ne
    (measure_mono subset_closure)
  obtain ⟨R,hR,hBR⟩ := hb.subset_ball_lt 0 (0:ℂ)
  have hSub : Q⊆closedBall 0 R := by
    rw [← windowTupleSet_closedBall_eq hR.le]
    exact fun _ hx i hi ↦ ball_subset_closedBall (hBR (hx i hi))
  have he (n : ℕ) : ENNReal.ofReal (∫ A,(scaledBandWindowCount (Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ)))
      (a n) B A:ℝ) ∂matrixLaw (1+k n) (l n+1))=
        ∫⁻ x in Q,ENNReal.ofReal (D n x) := by
    have h := bandSpectralFactorialIntensity_windowTupleSet_eq_count (matrixLaw (1+k n) (l n+1))
      (Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ))) (a n) hB 1
    rw [bandSpectralFactorialIntensity_eq_withDensity_crossoverBulk (l n) (k n) 1 (a n) (by omega),
      withDensity_apply _ hQ] at h
    simpa only [Nat.descFactorial_one] using h.symm
  have he' : ENNReal.ofReal (volume.real B*Real.pi⁻¹)=∫⁻ _x in Q,ENNReal.ofReal (Real.pi⁻¹) := by
    rw [lintegral_const,Measure.restrict_apply_univ,hVol,ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal hFin,mul_comm]
  simp_rw [he,he']
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal (Real.pi⁻¹+1))
    (Eventually.of_forall fun n ↦ (measurable_crossoverBulkFiniteFactorialDensity _ _ _ _).ennreal_ofReal)
    ?_ ?_ ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hD R hR) 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem hQ] with x hx
    have h := hn x (hSub hx)
    rw [dist_comm,Real.dist_eq,abs_lt] at h
    exact ENNReal.ofReal_le_ofReal (by unfold D; linarith)
  · rw [lintegral_const,Measure.restrict_apply_univ,hVol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin
  · filter_upwards [ae_restrict_mem hQ] with x hx
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hD R hR).tendsto_at (hSub hx))

end NHBandPoisson
