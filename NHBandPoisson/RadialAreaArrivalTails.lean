module

public import NHBandPoisson.RadialAreaCountLimit
public import NHBandPoisson.UniformRadialTail

/-! Arrival tails on the radial area scale have the unit-rate Poisson
formula, uniformly over all nonnegative thresholds and bulk centers. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology BigOperators

namespace NHBandPoisson

theorem radialArea_scaled (s : ℝ) (w : ℂ) :
    radialArea ((s:ℂ)*w)=Real.pi*s^2*‖w‖^2 := by
  rw [radialArea,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]

theorem radialArea_preimage_Iio {t : ℝ} (ht : 0≤t) :
    radialArea ⁻¹' Iio t=ball (0:ℂ) (Real.sqrt (t/Real.pi)) := by
  ext z
  change radialArea z<t ↔ z∈ball (0:ℂ) _
  rw [mem_ball,dist_zero_right,radialArea,mul_comm,← lt_div_iff₀ Real.pi_pos]
  simpa only [Real.sq_sqrt (div_nonneg ht Real.pi_pos.le)] using
    (sq_lt_sq₀ (norm_nonneg z) (Real.sqrt_nonneg (t/Real.pi)))

def radialAreaArrivalTailProbability {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) (k : ℕ) (t : ℝ) : ℝ :=
  μ.real {A | scaledBandWindowCount s z (radialArea ⁻¹' Iio t) A<k}

def unitPoissonArrivalTail (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j∈Finset.range k,Real.exp (-t)*t^j/(j.factorial:ℝ)

theorem unitPoissonArrivalTail_one (t : ℝ) :
    unitPoissonArrivalTail 1 t=Real.exp (-t) := by
  simp [unitPoissonArrivalTail]

theorem poissonRadialTail_sqrt_div_pi (k : ℕ) {t : ℝ} (ht : 0≤t) :
    poissonRadialTail k (Real.sqrt (t/Real.pi))=unitPoissonArrivalTail k t := by
  have h : Real.pi*(max (Real.sqrt (t/Real.pi)) 0)^2=t := by
    rw [max_eq_left (Real.sqrt_nonneg _),Real.sq_sqrt (div_nonneg ht Real.pi_pos.le),mul_comm,
      div_mul_cancel₀ t Real.pi_ne_zero]
  unfold poissonRadialTail unitPoissonArrivalTail
  rw [h]

def BulkRadialAreaArrivalTailLimit (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ k : ℕ,TendstoUniformlyOn (fun n (p : ℂ×ℝ) ↦ radialAreaArrivalTailProbability (μ (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 k p.2)
      (fun p ↦ unitPoissonArrivalTail k p.2) atTop (bulk δ×ˢIci 0)

theorem bulkRadialAreaArrivalTailLimit_of_radial
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} {ν : ℕ → ℂ → ℝ}
    (h : BulkPoissonRadialCountLimit μ ν) : BulkRadialAreaArrivalTailLimit μ ν := by
  intro δ hδ hδ' W L hW hL hN hScale k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h δ hδ hδ' W L hW hL hN hScale k) ε hε] with n hn p hp
  have ht : 0≤p.2 := hp.2
  have hNear := hn (p.1,Real.sqrt (p.2/Real.pi)) ⟨hp.1,Real.sqrt_nonneg _⟩
  rw [poissonRadialTail_sqrt_div_pi k ht] at hNear
  change dist (unitPoissonArrivalTail k p.2) (radialAreaArrivalTailProbability (μ (W n) (L n)) _ p.1 k p.2)<ε
  unfold radialAreaArrivalTailProbability
  rw [radialArea_preimage_Iio ht]
  exact hNear

end NHBandPoisson
