module

public import NHBandPoisson.CrossoverBulkWishartEntryMoments
public import NHBandPoisson.GinibreNormalCompressionCore
public import Mathlib.Algebra.Order.Chebyshev

/-! Centered Wishart entry moments control the actual radial matrix
energy. No clipping is needed for these polynomial moments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "I" => Bool×(Fin k×Fin k)

private def wishartChartEntry (i : I) (S : M) : ℝ :=
  crossoverWishartCenteredEntry i.1 i.2.1 i.2.2 S

private theorem sum_sq_wishartChartEntry (S : M) :
    (∑ i : I,(wishartChartEntry i S)^2)=ginibreComplexFrobeniusSq (S-1) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold ginibreComplexFrobeniusSq
  simp only [wishartChartEntry,crossoverWishartCenteredEntry,ite_false,ite_true,
    Bool.false_eq_true,Fintype.sum_prod_type]
  symm
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ j, ‖(S-1) i j‖^2) =
        ∑ i,∑ j,(((S-1) i j).re^2+((S-1) i j).im^2) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.sq_norm,Complex.normSq_apply]
          ring
    _ = _ := by simp only [Finset.sum_add_distrib,add_comm]

private theorem norm_sq_wishartChart_le (S : M) :
    ‖S-1‖^2≤∑ i : I,(wishartChartEntry i S)^2 := by
  rw [sum_sq_wishartChartEntry]
  exact sq_norm_ginibreL2Operator_le_frobenius _

private theorem norm_fourth_wishartChart_le (S : M) :
    ‖S-1‖^4≤(Fintype.card I:ℝ)*∑ i : I,(wishartChartEntry i S)^4 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_wishartChart_le S) 2).trans ?_
  simpa only [Finset.card_univ,pow_mul] using
    sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : I ↦ (wishartChartEntry i S)^2)

set_option maxHeartbeats 3500000 in
theorem integrable_and_integral_crossoverBulkWishartChartEnergy
    (r : ℕ) (p : ℕ) (hp : p=2 ∨ p=4) :
    let W := ((r+1:ℕ):ℝ)
    let μ := ginibreScaledWishartLaw W (r+1) k
    let C := if p=2 then 10*(Fintype.card I:ℝ) else 1224*(Fintype.card I:ℝ)^2
    Integrable (fun S : M ↦ ‖S-1‖^p) μ ∧
      (∫ S : M,‖S-1‖^p ∂μ)≤C/(Real.sqrt W)^p := by
  intro W μ C
  let d : ℝ := Fintype.card I
  let c : ℝ := if p=2 then 1 else d
  let e : ℝ := if p=2 then 10 else 1224
  let a (S : M) := ∑ i : I,(wishartChartEntry i S)^p
  have hc : 0≤c := by unfold c d; split_ifs <;> positivity
  have hEntry (i : I) : Integrable (fun S : M ↦ (wishartChartEntry i S)^p) μ ∧
      (∫ S,(wishartChartEntry i S)^p ∂μ)≤e/(Real.sqrt W)^p := by
    obtain ⟨_,_,h₂,h₂',h₄,h₄'⟩ := integrable_and_integral_crossoverWishartCenteredEntry_moments r i.1 i.2.1 i.2.2
    have hW : 0≤W := Nat.cast_nonneg _
    rcases hp with rfl|rfl
    · simpa only [wishartChartEntry,e,ite_true,Real.sq_sqrt hW] using And.intro h₂ h₂'
    · have hs : (Real.sqrt W)^4=W^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hW]
      simpa only [wishartChartEntry,e,ite_false,show (4:ℕ) ≠ 2 by decide,hs] using And.intro h₄ h₄'
  have ha : Integrable a μ := integrable_finsetSum _ fun i _ ↦ (hEntry i).1
  have hBound (S : M) : ‖S-1‖^p≤c*a S := by
    rcases hp with rfl|rfl
    · simpa only [a,c,ite_true,one_mul] using norm_sq_wishartChart_le S
    · simpa only [a,c,d,ite_false,show (4:ℕ) ≠ 2 by decide] using norm_fourth_wishartChart_le S
  have hm : Measurable (fun S : M ↦ ‖S-1‖^p) :=
    (((measurable_id : Measurable (fun S : M ↦ S)).sub_const (1:M)).norm).pow_const p
  have hI : Integrable (fun S : M ↦ ‖S-1‖^p) μ :=
    (ha.const_mul c).mono' hm.aestronglyMeasurable (ae_of_all _ fun S ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hBound S)
  refine ⟨hI,(integral_mono hI (ha.const_mul c) hBound).trans ?_⟩
  change (∫ S,c*a S ∂μ)≤_
  rw [integral_const_mul]
  unfold a
  rw [integral_finsetSum _ (fun i _ ↦ (hEntry i).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hEntry i).2) hc).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rcases hp with rfl|rfl <;> simp only [c,d,e,C,ite_true,ite_false,show (4:ℕ) ≠ 2 by decide] <;> ring


theorem integrable_and_integral_crossoverBulkWishartFieldChartEnergy
    (r l p : ℕ) (hp : p=2 ∨ p=4) :
    let W := ((r+1:ℕ):ℝ)
    let η := ginibreScaledWishartLaw W (r+1) k
    let μ := Measure.pi (fun _ : Fin (l+1) ↦ η)
    let C := if p=2 then 10*(Fintype.card I:ℝ) else 1224*(Fintype.card I:ℝ)^2
    let E (S : Fin (l+1)→M) := ∑ i,‖S i-1‖^p
    Integrable E μ ∧ (∫ S,E S ∂μ)≤C*((l+1:ℕ):ℝ)/(Real.sqrt W)^p := by
  intro W η μ C E
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreScaledWishartLaw_self k (r+1)
  let f (S : M) := ‖S-1‖^p
  have hF : Measurable f :=
    (((measurable_id : Measurable (fun S : M ↦ S)).sub_const (1:M)).norm).pow_const p
  obtain ⟨hI,hB⟩ := integrable_and_integral_crossoverBulkWishartChartEnergy (k:=k) r p hp
  have hEval (i : Fin (l+1)) : MeasurePreserving (fun S : Fin (l+1)→M ↦ S i) μ η :=
    measurePreserving_eval _ i
  have hSite (i : Fin (l+1)) : Integrable (fun S : Fin (l+1)→M ↦ f (S i)) μ :=
    (hEval i).integrable_comp_of_integrable hI
  have hBound (i : Fin (l+1)) : (∫ S,f (S i) ∂μ)≤C/(Real.sqrt W)^p := by
    have h := integral_map (μ:=μ) (hEval i).measurable.aemeasurable hF.aestronglyMeasurable
    rw [(hEval i).map_eq] at h
    exact h.symm.trans_le hB
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hSite i),?_⟩
  change (∫ S,∑ i,f (S i) ∂μ)≤_
  rw [integral_finsetSum _ (fun i _ ↦ hSite i)]
  refine (Finset.sum_le_sum fun i _ ↦ hBound i).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end NHBandPoisson
