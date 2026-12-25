module

public import NHBandPoisson.CrossoverArcLatticePartition
public import NHBandPoisson.CrossoverContinuumPalmCofactorLocalization

/-! Continuum step marks and their exact sampled half-open supports,
with circular separation for the trimmed cores. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverArcStepMark (S : Set ℝ) : ℝ→ℂ := S.indicator (fun _ ↦ 1)

theorem measurable_crossoverArcStepMark {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (crossoverArcStepMark S) := measurable_const.indicator hS

theorem norm_crossoverArcStepMark_le_one (S : Set ℝ) (x : ℝ) :
    ‖crossoverArcStepMark S x‖≤1 := by
  by_cases h : x∈S <;> simp [crossoverArcStepMark,h]

theorem continuousAt_crossoverArcStepMark {S : Set ℝ} {x : ℝ} (hx : x∉frontier S) :
    ContinuousAt (crossoverArcStepMark S) x := by
  by_cases h : x∈interior S
  · have hN : ∀ᶠ y in 𝓝 x, y∈S := mem_interior_iff_mem_nhds.mp h
    have he : crossoverArcStepMark S=ᶠ[𝓝 x] fun _ ↦ 1 :=
      hN.mono (fun _ hy ↦ indicator_of_mem hy _)
    exact continuous_const.continuousAt.congr_of_eventuallyEq he
  · have hClosure : x∉closure S := fun hx' ↦ hx ⟨hx',h⟩
    have hI : x∈interior Sᶜ := by rw [interior_compl]; exact hClosure
    have hN : ∀ᶠ y in 𝓝 x, y∉S := mem_interior_iff_mem_nhds.mp hI
    have he : crossoverArcStepMark S=ᶠ[𝓝 x] fun _ ↦ 0 :=
      hN.mono (fun _ hy ↦ indicator_of_notMem hy _)
    exact continuous_const.continuousAt.congr_of_eventuallyEq he

theorem ae_continuousAt_crossoverArcStepMark {S T : Set ℝ} (hS : (frontier S).Countable) :
    ∀ᵐ x ∂(volume:Measure ℝ).restrict T,ContinuousAt (crossoverArcStepMark S) x := by
  have h : ∀ᵐ x ∂(volume:Measure ℝ), x∉frontier S := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hS.measure_zero volume
  exact ae_restrict_of_ae (h.mono (fun _ ↦ continuousAt_crossoverArcStepMark))

theorem eventually_exists_crossoverArcStepMark_nonzero_on_mesh
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) {S : Set ℝ}
    {a b : ℝ} (ha : 0≤a) (hb : b≤1) (hab : a<b) (hS : Ioo a b⊆S) :
    ∀ᶠ n in atTop,∃ i : Fin (l n+1),crossoverArcStepMark S (quadraticRingSiteTime i)≠0 := by
  let t : unitInterval := ⟨(a+b)/2,by linarith,by linarith⟩
  let j (n : ℕ) := quadraticRingLowerSite (l n+1) (Nat.zero_lt_succ _) t
  have hL : Tendsto (fun n ↦ (l n+1:ℝ)) atTop atTop := tendsto_atTop_mono
    (fun _ ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))) (tendsto_natCast_atTop_atTop.comp hl)
  have hε := tendsto_inv_atTop_zero.comp hL
  have ht : Tendsto (fun n ↦ (quadraticRingSiteTime (j n):ℝ)) atTop (𝓝 (t:ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hε
    have hn := dist_quadraticRingLowerSiteTime_le (l n+1) (Nat.zero_lt_succ _) t
    change dist (quadraticRingSiteTime (j n):ℝ) (t:ℝ)≤((l n+1:ℕ):ℝ)⁻¹ at hn
    change dist (quadraticRingSiteTime (j n):ℝ) (t:ℝ)≤((l n:ℝ)+1)⁻¹
    exact_mod_cast hn
  have hIn : (t:ℝ)∈Ioo a b := ⟨by change a<(a+b)/2; linarith,by change (a+b)/2<b; linarith⟩
  filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hIn)] with n hn
  exact ⟨j n,by simp [crossoverArcStepMark,hS hn]⟩

theorem mem_crossoverArcLatticePartition_iff_time {L q : ℕ} (hq : 0 < q)
    (j : Fin q) (i : Fin L) :
    i∈crossoverArcLatticePartition L q j ↔
      (quadraticRingSiteTime i:ℝ)∈Ico (j.val/(q:ℝ)) ((j.val+1)/(q:ℝ)) := by
  have hL : 0 < L := Nat.zero_lt_of_lt i.isLt
  have hLr : 0<(L:ℝ) := by exact_mod_cast hL
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  rw [mem_crossoverArcLatticePartition_iff hL]
  change j.val * L ≤ i.val * q ∧ i.val * q < (j.val+1)*L ↔
      (j.val:ℝ)/(q:ℝ) ≤ (i.val:ℝ)/(L:ℝ) ∧ (i.val:ℝ)/(L:ℝ) < ((j.val:ℝ)+1)/(q:ℝ)
  rw [div_le_div_iff₀ hqr hLr,div_lt_div_iff₀ hLr hqr]
  exact_mod_cast Iff.rfl

private theorem norm_unitAddCircle_coe_of_mem_unitInterval (x : ℝ)
    (hx : x∈Icc (0:ℝ) 1) : ‖(x:A)‖=min x (1-x) := by
  rcases lt_or_eq_of_le hx.2 with h|h
  · rw [norm_crossoverRankOneMarkTimeIco,crossoverRankOneMarkTimeIco_coe_of_mem_Ico ⟨hx.1,h⟩]
  · rw [h,AddCircle.coe_period,norm_zero,sub_self,min_eq_right zero_le_one]

theorem dist_unitAddCircle_coe_eq_of_mem_unitInterval (x y : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    dist (x:A) (y:A)=min |x-y| (1-|x-y|) := by
  rcases le_total y x with h|h
  · rw [dist_eq_norm,← AddCircle.coe_sub,abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_unitAddCircle_coe_of_mem_unitInterval _ ⟨sub_nonneg.mpr h,by linarith only [hx.2,hy.1]⟩
  · rw [dist_comm,dist_eq_norm,← AddCircle.coe_sub,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_unitAddCircle_coe_of_mem_unitInterval _ ⟨sub_nonneg.mpr h,by linarith only [hy.2,hx.1]⟩

theorem crossoverArcTrimmedCore_dist_from_middle_compl
    {a b r x y : ℝ} (ha : 0≤a) (hb : b≤1) (hr : 0≤r)
    (hx : x∈Icc (a+2*r) (b-2*r)) (hy : y∈Icc (0:ℝ) 1)
    (hOutside : y∉Ico (a+r) (b-r)) :
    r≤dist (x:A) (y:A) := by
  have hx₀ : x∈Icc (0:ℝ) 1 := ⟨by linarith only [hx.1,ha,hr],by linarith only [hx.2,hb,hr]⟩
  rw [dist_unitAddCircle_coe_eq_of_mem_unitInterval x y hx₀ hy]
  refine le_min ?_ ?_
  · by_cases h : y<a+r
    · exact (by linarith only [h,hx.1] : r≤x-y).trans (le_abs_self _)
    · have hh : b-r≤y := le_of_not_gt (fun hy' ↦ hOutside ⟨le_of_not_gt h,hy'⟩)
      simpa only [abs_sub_comm] using (by linarith only [hh,hx.2] : r≤y-x).trans (le_abs_self (y-x))
  · rw [le_sub_comm,abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,ha,hb,hr]

end NHBandPoisson
