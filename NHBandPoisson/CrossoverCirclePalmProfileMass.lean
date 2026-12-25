module

public import NHBandPoisson.CrossoverCirclePalmSeparation

/-! The circle tail is the mass of the original rank-one continuum
Palm profile on the displacement event. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local notation "π₀" => projIcc (0:ℝ) 1 zero_le_one
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

private theorem crossoverRankOneMarkTime_zero : crossoverRankOneMarkTime (0:A)=1 := by
  apply Subtype.ext
  have h := crossoverRankOneMarkTime_coe_of_mem_Ioc
    (s:=1) (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  rwa [AddCircle.coe_period] at h

private theorem crossoverRankOneMarkTimeIco_zero : crossoverRankOneMarkTimeIco (0:A)=0 := by
  apply Subtype.ext
  have h := crossoverRankOneMarkTimeIco_coe_of_mem_Ico
    (s:=0) (show (0:ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  rwa [AddCircle.coe_zero] at h

theorem unitIntervalBridgeCovarianceKernel_crossoverRankOneMarkTimes (p q : A) :
    unitIntervalBridgeCovarianceKernel (crossoverRankOneMarkTime p) (crossoverRankOneMarkTime q) =
      unitIntervalBridgeCovarianceKernel (crossoverRankOneMarkTimeIco p) (crossoverRankOneMarkTimeIco q) := by
  by_cases hp : p=0
  · subst p
    rw [crossoverRankOneMarkTime_zero,crossoverRankOneMarkTimeIco_zero]
    change unitIntervalBridgeCovarianceKernel (1:ℝ) (crossoverRankOneMarkTime q) =
      unitIntervalBridgeCovarianceKernel 0 (crossoverRankOneMarkTimeIco q)
    simp only [unitIntervalBridgeCovarianceKernel,
      min_eq_right (crossoverRankOneMarkTime q).property.2,
      min_eq_left (crossoverRankOneMarkTimeIco q).property.1,one_mul,zero_mul,sub_self]
  · rw [crossoverRankOneMarkTime_eq_of_nonzero hp]
    by_cases hq : q=0
    · subst q
      rw [crossoverRankOneMarkTime_zero,crossoverRankOneMarkTimeIco_zero]
      change unitIntervalBridgeCovarianceKernel (crossoverRankOneMarkTimeIco p) 1 =
        unitIntervalBridgeCovarianceKernel (crossoverRankOneMarkTimeIco p) 0
      simp only [unitIntervalBridgeCovarianceKernel,
        min_eq_left (crossoverRankOneMarkTimeIco p).property.2,
        min_eq_right (crossoverRankOneMarkTimeIco p).property.1,mul_one,mul_zero,sub_self]
    · rw [crossoverRankOneMarkTime_eq_of_nonzero hq]

theorem crossoverBridgeDrift_crossoverRankOneMarkTimes (T : ℝ) (p q : A) :
    crossoverBridgeDrift T (crossoverRankOneMarkTime p) (crossoverRankOneMarkTime q) =
      crossoverBridgeDrift T (crossoverRankOneMarkTimeIco p) (crossoverRankOneMarkTimeIco q) := by
  ext u
  change T*(unitIntervalBridgeCovarianceKernel u (crossoverRankOneMarkTime p)-
      unitIntervalBridgeCovarianceKernel u (crossoverRankOneMarkTime q)) =
    T*(unitIntervalBridgeCovarianceKernel u (crossoverRankOneMarkTimeIco p)-
      unitIntervalBridgeCovarianceKernel u (crossoverRankOneMarkTimeIco q))
  have he (s : A) : unitIntervalBridgeCovarianceKernel u (crossoverRankOneMarkTime s) =
      unitIntervalBridgeCovarianceKernel u (crossoverRankOneMarkTimeIco s) := by
    by_cases hs : s=0
    · subst s
      rw [crossoverRankOneMarkTime_zero,crossoverRankOneMarkTimeIco_zero]
      change unitIntervalBridgeCovarianceKernel (u:ℝ) 1=unitIntervalBridgeCovarianceKernel (u:ℝ) 0
      simp only [unitIntervalBridgeCovarianceKernel,min_eq_left u.property.2,
        min_eq_right u.property.1,mul_one,mul_zero,sub_self]
    · rw [crossoverRankOneMarkTime_eq_of_nonzero hs]
  rw [he p,he q]

theorem unitIntervalPathMean_eq_integral_crossoverRankOneMarkTimeIco (f : P) :
    unitIntervalPathMean f = ∫ x : A,f (crossoverRankOneMarkTimeIco x) ∂H := by
  rw [unitIntervalPathMean_eq_integral,AddCircle.integral_haarAddCircle,inv_one,one_smul,
    ← AddCircle.integral_preimage (1:ℝ) 0]
  change (∫ x in Icc (0:ℝ) 1,f (π₀ x)) =
    ∫ x in Ioc (0:ℝ) (0+1),f (crossoverRankOneMarkTimeIco (x:A))
  rw [zero_add,integral_Icc_eq_integral_Ico,← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  apply congrArg f
  apply Subtype.ext
  rw [projIcc_of_mem _ (show x∈Icc (0:ℝ) 1 from ⟨hx.1,hx.2.le⟩),
    crossoverRankOneMarkTimeIco_coe_of_mem_Ico hx]

theorem crossoverCirclePalmTail_eq_profileMass (T b : ℝ) (f : P) (p q : A) :
    crossoverCirclePalmTail T b f p q = ∫ x : A,
      if (crossoverRankOneMarkTimeIco (x-p):ℝ)∈Icc b (1-b) then
        crossoverRankOnePalmProfile T (f,(p,q)) (crossoverRankOneMarkTimeIco x) else 0 ∂H := by
  let S := f+crossoverBridgeDrift T (crossoverRankOneMarkTimeIco p) (crossoverRankOneMarkTimeIco q)
  let G := exponentialPath 1 S
  let N := ∫ x : A,crossoverCirclePalmDensity T f p q x ∂H
  have hG (x : A) : G (crossoverRankOneMarkTimeIco x)=crossoverCirclePalmDensity T f p q x := by
    rw [exponentialPath_apply,one_mul]
    rfl
  have hN : unitIntervalPathMean G=N := by
    rw [unitIntervalPathMean_eq_integral_crossoverRankOneMarkTimeIco]
    simp_rw [hG]
    rfl
  have hD (x : A) : crossoverRankOnePalmProfile T (f,(p,q)) (crossoverRankOneMarkTimeIco x) =
      N⁻¹*crossoverCirclePalmDensity T f p q x := by
    unfold crossoverRankOnePalmProfile
    rw [crossoverBridgeDrift_crossoverRankOneMarkTimes]
    change (unitIntervalPathMean G)⁻¹*G (crossoverRankOneMarkTimeIco x)=_
    rw [hN,hG]
  change (∫ x : A,if (crossoverRankOneMarkTimeIco (x-p):ℝ)∈Icc b (1-b) then
    crossoverCirclePalmDensity T f p q x else 0 ∂H)/N=_
  rw [div_eq_inv_mul,← integral_const_mul]
  simp_rw [hD]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  dsimp only
  split <;> simp

end NHBandPoisson
