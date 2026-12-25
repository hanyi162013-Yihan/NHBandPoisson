module

public import NHBandPoisson.CrossoverArcSpatialMultiplierUniform
public import NHBandPoisson.CrossoverArcCutMarkIntegral
public import NHBandPoisson.QuadraticRingInterpolatedMarginals

/-! The closed interval mark on the ring mesh is the initial segment through
the lower mesh site. Its occupation fraction converges also at both endpoints. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace NHBandPoisson

def crossoverArcDiscreteInterval (l : ℕ) (d : unitInterval) : Finset (Fin (l+1)) :=
  Finset.Iic (quadraticRingLowerSite (l+1) (Nat.zero_lt_succ _) d)

theorem mem_crossoverArcDiscreteInterval_iff {l : ℕ} (d : unitInterval) (i : Fin (l+1)) :
    i∈crossoverArcDiscreteInterval l d ↔ (quadraticRingSiteTime i:ℝ)≤d := by
  have hL : 0<((l+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
  have hx : 0≤((l+1:ℕ):ℝ)*(d:ℝ) := mul_nonneg hL.le d.property.1
  change i∈Finset.Iic _ ↔ (i.val:ℝ)/((l+1:ℕ):ℝ)≤(d:ℝ)
  rw [Finset.mem_Iic,div_le_iff₀ hL,mul_comm (d:ℝ)]
  change i.val≤min ⌊((l+1:ℕ):ℝ)*(d:ℝ)⌋₊ (l+1-1) ↔ _
  have hi : i.val≤l+1-1 := by omega
  rw [le_min_iff,and_iff_left hi,Nat.le_floor_iff hx]

theorem crossoverArcIntervalMark_mesh_eq {l : ℕ} (d : unitInterval) (i : Fin (l+1)) :
    crossoverArcIntervalMark d (quadraticRingSiteTime i)=if i∈crossoverArcDiscreteInterval l d then 1 else 0 := by
  by_cases h : i∈crossoverArcDiscreteInterval l d
  · have ht := (mem_crossoverArcDiscreteInterval_iff d i).mp h
    simp [crossoverArcIntervalMark,h,show (quadraticRingSiteTime i:ℝ)∈Icc (0:ℝ) d from ⟨(quadraticRingSiteTime i).property.1,ht⟩]
  · have ht := mt (mem_crossoverArcDiscreteInterval_iff d i).mpr h
    simp [crossoverArcIntervalMark,h,ht]

theorem tendsto_card_crossoverArcDiscreteInterval_div (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (d : unitInterval) :
    Tendsto (fun n ↦ ((crossoverArcDiscreteInterval (l n) d).card:ℝ)/(l n+1:ℝ)) atTop (𝓝 (d:ℝ)) := by
  let L (n : ℕ) : ℝ := l n+1
  let i n := quadraticRingLowerSite (l n+1) (Nat.zero_lt_succ _) d
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun n ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))) (tendsto_natCast_atTop_atTop.comp hl)
  have hε := tendsto_inv_atTop_zero.comp hL
  have ht : Tendsto (fun n ↦ (quadraticRingSiteTime (i n):ℝ)) atTop (𝓝 (d:ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hε
    intro n
    have hb := dist_quadraticRingLowerSiteTime_le (l n+1) (Nat.zero_lt_succ _) d
    change dist (quadraticRingSiteTime (i n):ℝ) (d:ℝ) ≤ ((l n+1:ℕ):ℝ)⁻¹ at hb
    simpa only [Function.comp_apply,L,Nat.cast_add_one] using hb
  apply (show Tendsto (fun n ↦ (quadraticRingSiteTime (i n):ℝ)+(L n)⁻¹) atTop (𝓝 (d:ℝ)) by simpa using ht.add hε).congr
  intro n
  simp only [crossoverArcDiscreteInterval,Fin.card_Iic,Nat.cast_add_one,add_div,one_div]
  simp [quadraticRingSiteTime,i,L]

end NHBandPoisson
