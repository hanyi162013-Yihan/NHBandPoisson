module

public import NHBandPoisson.PlanarPoissonBorelWindowCounts

/-! The probability of fewer than a fixed number of microscopic
eigenvalues in a disk has an explicit Poisson radial limit. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

noncomputable def radialCountBelowProbability {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) (k : ℕ) (r : ℝ) : ℝ :=
  μ.real {A | scaledBandWindowCount s z (ball 0 r) A<k}

noncomputable def poissonRadialTail (k : ℕ) (r : ℝ) : ℝ :=
  let a := Real.pi*(max r 0)^2
  ∑ j∈Finset.range k,Real.exp (-a)*a^j/(j.factorial:ℝ)

theorem poissonRadialTail_nonneg (k : ℕ) (r : ℝ) : 0≤poissonRadialTail k r := by
  unfold poissonRadialTail
  exact Finset.sum_nonneg fun j _ ↦ by positivity

theorem continuous_poissonRadialTail (k : ℕ) : Continuous (poissonRadialTail k) := by
  let a (r : ℝ) := Real.pi*(max r 0)^2
  have hA : Continuous a := ((continuous_id.max continuous_const).pow 2).const_mul _
  exact continuous_finsetSum _ fun j _ ↦
    ((Real.continuous_exp.comp hA.neg).mul (hA.pow j)).div_const _

theorem tendsto_poissonRadialTail_atTop_zero (k : ℕ) : Tendsto (poissonRadialTail k) atTop (𝓝 0) := by
  let a (r : ℝ) := Real.pi*(max r 0)^2
  have hA : Tendsto a atTop atTop := by
    have h := (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_mul_atTop Real.pi_pos
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    simp only [a,max_eq_left hr]
  have h (j : ℕ) : Tendsto (fun r ↦ Real.exp (-(a r))*(a r)^j/(j.factorial:ℝ)) atTop (𝓝 0) := by
    have hj := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hA
    simpa only [Function.comp_apply,mul_comm,zero_div] using hj.div_const (j.factorial:ℝ)
  change Tendsto (fun r ↦ ∑ j∈Finset.range k,Real.exp (-(a r))*(a r)^j/(j.factorial:ℝ)) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range k) (fun j _ ↦ h j)

private theorem radialCountBelowProbability_eq_countLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (z : ℂ) (k : ℕ) (r : ℝ) :
    (scaledBandWindowCountVectorLaw μ s z (fun (_ : Fin 1) ↦ ball (0:ℂ) r)).real
      {m | m 0<k}=radialCountBelowProbability μ s z k r := by
  let B (_ : Fin 1) := ball (0:ℂ) r
  let T : Set (Fin 1→ℕ) := {m | m 0<k}
  have hT : MeasurableSet T := T.to_countable.measurableSet
  have hM : Measurable (fun (A : BandMatrix W L) i ↦ scaledBandWindowCount s z (B i) A) :=
    measurable_scaledBandWindowCountVector s z (fun _ ↦ measurableSet_ball)
  rw [scaledBandWindowCountVectorLaw,measureReal_def,Measure.map_apply hM hT]
  rfl

private theorem borelWindowCountVectorLaw_radialBelow (k : ℕ) (r : ℝ) :
    (PlanarPoissonSample.borelWindowCountVectorLaw (fun (_ : Fin 1) ↦ ball (0:ℂ) r)).real
      {m | m 0<k}=poissonRadialTail k r := by
  let B (_ : Fin 1) := ball (0:ℂ) r
  let T : Set (Fin 1→ℕ) := {m | m 0<k}
  have hDis : ∀ i j : Fin 1,i≠j → volume (B i∩B j)=0 :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have hT : T=univ.pi (fun _ : Fin 1 ↦ Iio k) := by
    ext m
    constructor
    · intro hm i hi
      obtain rfl : i=0 := Subsingleton.elim _ _
      exact hm
    · intro hm
      exact hm 0 (mem_univ _)
  change (PlanarPoissonSample.borelWindowCountVectorLaw B).real T=_
  rw [PlanarPoissonSample.borelWindowCountVectorLaw_eq_product
    (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball) hDis,
    planarPoissonWindowCountVectorLaw,measureReal_def,hT,Measure.pi_pi,Fin.prod_univ_one]
  let α := (volume (ball (0:ℂ) r)).toNNReal
  change (poissonMeasure α).real (Iio k)=_
  have he : Iio k=(Finset.range k:Set ℕ) := by ext n; simp
  rw [he,← sum_measureReal_singleton (μ:=poissonMeasure α)]
  have hα : (α:ℝ)=Real.pi*(max r 0)^2 := by
    change (volume (ball (0:ℂ) r)).toReal=_
    rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal',ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  unfold poissonRadialTail
  simp_rw [poissonMeasure_real_singleton,hα]

theorem radialCountBelowProbability_tendstoUniformlyOn
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) {ν : ℕ→ℂ→ℝ}
    (h : BulkPoissonBorelWindowCountVariationLimit M ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (k : ℕ) (r : ℝ) :
    TendstoUniformlyOn (fun n z ↦ radialCountBelowProbability (M (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)) z k r) (fun _ ↦ poissonRadialTail k r)
      atTop (bulk δ) := by
  let B (_ : Fin 1) := ball (0:ℂ) r
  let T : Set (Fin 1→ℕ) := {m | m 0<k}
  have h0 := h δ hδ hδ' W L hW hL hN hScale 1 B (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0 ε hε] with n hn z hz
  have hr := hn (z,T) (show (z,T)∈bulk δ×ˢuniv from ⟨hz,mem_univ _⟩)
  simpa only [B,T,radialCountBelowProbability_eq_countLaw,borelWindowCountVectorLaw_radialBelow] using hr

end NHBandPoisson
