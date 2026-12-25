module

public import NHBandPoisson.CrossoverArcRegularSpatialFactor
public import NHBandPoisson.CrossoverArcSpatialMultiplierUniform
public import NHBandPoisson.CrossoverArcCenterRegularReferenceClip

/-! Under the centered Gibbs law the physical spatial weight can be replaced
by its occupation limit inside a signed winding sum against uniformly
square-integrable tests. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace NHBandPoisson

local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

def crossoverArcCenterSpatialWeight {l : ℕ} (ρ : ℝ) (k : ℕ) (m : ℤ) (A : Finset (Fin (l+1)))
    (a : Fin (l+1)→ℂ) (ε w : ℂ) : Ω[l]→ℂ :=
  let W := (k+1:ℝ)
  (crossoverArcCenterRegularReferenceChart W m ρ).indicator fun z ↦
    crossoverArcGaugedSpatialMultiplier k A a ε w z.1.val
      (fun i ↦ crossoverRankOneScalarReference 0 W z.2 i+crossoverRankOneWindingMean (l+1) m)

theorem measurable_crossoverArcCenterSpatialWeight {l : ℕ} (hl : 3≤l+1) (ρ : ℝ) (k : ℕ) (m : ℤ)
    (A : Finset (Fin (l+1))) (a : Fin (l+1)→ℂ) (ε w : ℂ) :
    Measurable (crossoverArcCenterSpatialWeight ρ k m A a ε w) := by
  let W := (k+1:ℝ)
  have hb : Measurable (fun z : Ω[l] ↦ z.1.val) := measurable_subtype_coe.comp measurable_fst
  have hy : Continuous (fun z : Ω[l] ↦ fun i ↦
      crossoverRankOneScalarReference 0 W z.2 i+crossoverRankOneWindingMean (l+1) m) :=
    continuous_pi fun i ↦ (((continuous_apply i).comp (continuous_crossoverRankOneScalarReference 0 W)).comp continuous_snd).add_const _
  have hp : Measurable (fun t : Fin (l+1)→ℝ ↦ crossoverArcSpatialBlockPinAction (k+1) (fun i ↦ ε*a i) t) := by
    unfold crossoverArcSpatialBlockPinAction crossoverRankOneAverageMass
    fun_prop
  exact (measurable_crossoverArcPhysicalSpatialMultiplier hl k _ _ _
    ((hp.comp (measurable_crossoverArcPhysicalMassShares.comp hb)).add_const _) hb hy.measurable).indicator
      (measurableSet_crossoverArcCenterRegularReferenceChart W m ρ)

theorem exists_tendsto_crossoverArcCenterSpatialWeight_sub_occupation
    (l k : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (A : ∀ n,Finset (Fin (l n+1))) (a : ∀ n,Fin (l n+1)→ℂ) (ε : ℕ→ℂ) (w : ℂ)
    {B d : ℝ} (hd : Tendsto (fun n ↦ ((A n).card:ℝ)/(l n+1:ℝ)) atTop (𝓝 d))
    (hcal : ∀ᶠ n in atTop,(k n+1:ℝ)*(l n+1:ℝ)*‖ε n‖^2=1 ∧ ∀ i,‖a n i‖≤B) :
    ∃ r>0, ∀ ρ∈Ioc 0 r, ∀ (Q : ∀ n,ℤ→Ω[l n]→ℂ) (K : ℝ),
      let W (n : ℕ) : ℝ := k n+1
      let hW (n : ℕ) : 0<W n := by positivity
      let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
      let T n := 3*((l n+1:ℝ)/W n)/2
      let M n m := crossoverArcCenterSpatialWeight ρ (k n) m (A n) (a n) (ε n) w
      let E := Complex.exp ((d*‖w‖^2:ℝ):ℂ)
      (∀ᶠ n in atTop, ∀ m, MemLp (Q n m) 2 (μ n) ∧ (∫ z,‖Q n m z‖^2 ∂μ n)≤K) →
      Tendsto (fun n ↦
        (∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ z,Q n m z*M n m z ∂μ n))-
        (∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ z,Q n m z*E ∂μ n))) atTop (𝓝 0) := by
  have hctrl : ∀ᶠ n in atTop, 3≤l n+1 ∧ (l n+1:ℝ)≤(τ+1)*(k n+1:ℝ) ∧
      (k n+1:ℝ)*(l n+1:ℝ)*‖ε n‖^2=1 ∧ ∀ i,‖a n i‖≤B := by
    filter_upwards [hRatio.eventually_le_const (lt_add_one τ),hcal] with n hn hc
    exact ⟨hl n,(div_le_iff₀ (by positivity)).mp hn,hc⟩
  have H := fun e (he : 0<e) ↦ exists_eventually_norm_crossoverArcGaugedSpatialMultiplier_sub_le
    l k hk (τ+1) A a ε w hd hctrl he
  obtain ⟨r,hr,Hr⟩ := H 1 zero_lt_one
  refine ⟨r,hr,?_⟩
  intro ρ hρ Q K W hW μ T M E hQ
  let R := ‖E‖+1
  have hR : 0<R := by unfold R; positivity
  have hER : ‖E‖≤R := le_add_of_nonneg_right zero_le_one
  have hProb n : IsProbabilityMeasure (μ n) := by unfold μ; infer_instance
  have hFin n : IsFiniteMeasure (μ n) := by unfold μ; infer_instance
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono
    (fun n ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))) (tendsto_natCast_atTop_atTop.comp hk)
  have hM n m := (measurable_crossoverArcCenterSpatialWeight (hl n) ρ (k n) m (A n) (a n) (ε n) w).aestronglyMeasurable (μ:=μ n)
  let y n (m : ℤ) (z : Ω[l n]) (i : Fin (l n+1)) :=
    crossoverRankOneScalarReference 0 (W n) z.2 i+crossoverRankOneWindingMean (l n+1) m
  have hMeq n m (z : Ω[l n]) : M n m z=(crossoverArcCenterRegularReferenceChart (W n) m ρ).indicator
      (fun x ↦ crossoverArcGaugedSpatialMultiplier (k n) (A n) (a n) (ε n) w x.1.val (y n m x)) z := rfl
  have hstep n m (z : Ω[l n]) {v s : ℝ} (hv : v≤s) (hz : z∈crossoverArcCenterRegularReferenceChart (W n) m v) (i) :
      |z.1.val i|≤s ∧ |y n m z i|≤s :=
    ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans ((hz i).trans hv),
     (le_add_of_nonneg_left (abs_nonneg _)).trans ((hz i).trans hv)⟩
  have hBound : ∀ᶠ n in atTop, ∀ m z, ‖M n m z‖≤R := by
    filter_upwards [Hr] with n hn m z
    by_cases hz : z∈crossoverArcCenterRegularReferenceChart (W n) m ρ
    · have hb := hn z.1.val (y n m z) z.1.property (hstep n m z hρ.2 hz)
      simp only [hMeq,indicator_of_mem hz]
      exact (norm_le_norm_sub_add _ E).trans ((add_le_add hb (le_refl ‖E‖)).trans_eq (add_comm _ _))
    · simpa only [hMeq,indicator_of_notMem hz,norm_zero] using hR.le
  have hlim := tendsto_crossoverArcWeightedWindingClip_sub μ hProb T (show 0<3*τ/2 by positivity)
    ((hRatio.const_mul 3).div_const 2) hR M (fun _ _ _ ↦ E) Q hM (fun _ _ ↦ aestronglyMeasurable_const) hQ (by
      intro m
      apply tendsto_crossoverArcWeightedDeterminantClip_sub_of_good μ hFin (C:=1) zero_le_one hR
        (fun n ↦ (probReal_univ (μ:=μ n)).le) _ _ _ (fun n ↦ hM n m) (fun _ ↦ aestronglyMeasurable_const) _ (hQ.mono fun n hn ↦ hn m)
      intro η hη e he
      obtain ⟨s,hs,Hs⟩ := H e he
      let t := min s ρ
      filter_upwards [Hs,eventually_measureReal_crossoverArcCenterRegularReferenceChart_compl_le l
        (fun n ↦ by have := hl n; omega) hL W hW hWidth hτ hRatio m (lt_min hs hρ.1) hη] with n hn hp
      refine ⟨_,measurableSet_crossoverArcCenterRegularReferenceChart (W n) m t,hp,?_⟩
      intro z hz
      have hzρ : z∈crossoverArcCenterRegularReferenceChart (W n) m ρ := fun i ↦ (hz i).trans (min_le_right _ _)
      change ‖M n m z-E‖≤e
      simp only [hMeq,indicator_of_mem hzρ]
      exact hn z.1.val (y n m z) z.1.property (hstep n m z (min_le_left _ _) hz))
  apply hlim.congr'
  filter_upwards [hBound] with n hn
  simp only [crossoverArcDeterminantClip_eq_self hR hER,crossoverArcDeterminantClip_eq_self hR (hn _ _)]

end NHBandPoisson
