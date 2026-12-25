module

public import NHBandPoisson.BorelWindowBoundaryPoissonRate

/-! The fourth-root Poisson rate for windows with a linear frontier
area bound, and in particular for rotated rectangles. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

def BulkRegularWindowPoissonQuarterRootRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    (I : Type*) [Fintype I] : Prop :=
  ∀ δ R P : ℝ,0<δ → δ<1 → 0<R → 0≤P → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (B : I→Set ℂ),
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) →
        (∀ i,∀ r∈Ioc (0:ℝ) 1,volume.real (thickening r (frontier (B i)))≤P*r) →
        ∀ S : Set (I→ℕ),
        let N := W n*L n
        let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
        |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z B).real S-
          (borelWindowCountVectorLaw B).real S|≤C*poissonBandwidthRatio (W n) N^(1/4:ℝ)

theorem bulkRegularWindowPoissonQuarterRootRate_of_boundary
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} {I : Type*} [Fintype I]
    (hBoundary : BulkBorelWindowBoundaryPoissonRate μ I) :
    BulkRegularWindowPoissonQuarterRootRate μ I := by
  intro δ R P hδ hδ' hR hP
  obtain ⟨C,hC,hRate⟩ := hBoundary δ R hδ hδ' hR
  let m : ℝ := Fintype.card I
  have hm : 0≤m := Nat.cast_nonneg _
  refine ⟨C*(1+m*P),by positivity,?_⟩
  intro W L hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hRate W L hW hL hN hScale,
    eventually_singleCutBandwidthRatio_le_poissonQuarterRoot W L hN hScale,
    hLog.eventually_ge_atTop 1,hN.eventually_ge_atTop 1] with n hn hnRate hLog₁ hN₁ z hz B hB hBR hLinear S N s
  let r := (N:ℝ)⁻¹
  let β := poissonBandwidthRatio (W n) N^(1/4:ℝ)
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN₁
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans_le hNr)
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hNr
  have hrβ : r≤β := (inv_size_le_singleCutBandwidthRatio (hW n) hLog₁).trans hnRate
  have hSum : (∑ i,volume.real (thickening r (frontier (B i))))≤(m*P)*β := by
    calc
      _≤∑ _i : I,P*r := Finset.sum_le_sum fun i _ ↦ hLinear i r ⟨hr,hr₁⟩
      _=m*(P*r) := by unfold m; rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _≤_ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hrβ (mul_nonneg hm hP)
  refine (hn z hz B hB hBR S).trans ?_
  change C*((∑ i,volume.real (thickening r (frontier (B i))))+β)≤C*(1+m*P)*β
  exact (mul_le_mul_of_nonneg_left (add_le_add hSum le_rfl) hC.le).trans_eq (by ring)

def BulkRotatedRectanglePoissonQuarterRootRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    (I : Type*) [Fintype I] : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (φ : I→Circle) (a b c d : I→ℝ),
        (∀ i,-R≤a i ∧ a i≤b i ∧ b i≤R ∧ -R≤c i ∧ c i≤d i ∧ d i≤R) →
        ∀ S : Set (I→ℕ),
        let N := W n*L n
        let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
        let B := fun i ↦ (rotation (φ i)) ⁻¹' planarRectangle (a i) (b i) (c i) (d i)
        |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z B).real S-
          (borelWindowCountVectorLaw B).real S|≤C*poissonBandwidthRatio (W n) N^(1/4:ℝ)

theorem bulkRotatedRectanglePoissonQuarterRootRate_of_regular
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} {I : Type*} [Fintype I]
    (hRegular : BulkRegularWindowPoissonQuarterRootRate μ I) :
    BulkRotatedRectanglePoissonQuarterRootRate μ I := by
  intro δ R hδ hδ' hR
  obtain ⟨C,hC,hRate⟩ := hRegular δ (2*R) (16*(R+1)) hδ hδ' (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [hRate W L hW hL hN hScale] with n hn z hz φ a b c d hSide S N s B
  have hB (i : I) : MeasurableSet (B i) :=
    (measurableSet_planarRectangle _ _ _ _).preimage (rotation (φ i)).continuous.measurable
  have hBR (i : I) : B i⊆closedBall (0:ℂ) (2*R) := by
    obtain ⟨ha,_,hb,hc,_,hd⟩ := hSide i
    exact rotatedRectangle_subset_closedBall ha hb hc hd
  have hP (i : I) (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) :
      volume.real (thickening r (frontier (B i)))≤16*(R+1)*r := by
    obtain ⟨ha,hab,hb,hc,hcd,hd⟩ := hSide i
    refine (volumeReal_thickening_frontier_rotatedRectangle_le (φ i) hab hcd hr.1.le).trans ?_
    calc
      _≤4*r*(4*R+4) := mul_le_mul_of_nonneg_left (by linarith only [ha,hb,hc,hd,hr.2])
        (mul_nonneg (by norm_num) hr.1.le)
      _=_ := by ring
  exact hn z hz B hB hBR hP S

end NHBandPoisson
