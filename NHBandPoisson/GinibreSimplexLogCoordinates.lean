module

public import NHBandPoisson.GinibreOrbitalInterlacingChart
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exponentiating log shares relative to one coordinate parametrizes the open simplex. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)

def ginibreSimplexExpTotal (x : V) : ℝ := 1+∑ i, Real.exp (x i)

def ginibreSimplexExpChart (x : V) : V := fun i ↦ Real.exp (x i)/ginibreSimplexExpTotal x

theorem ginibreSimplexExpTotal_pos (x : V) : 0 < ginibreSimplexExpTotal x :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

theorem ginibreSimplexExpChart_pos (x : V) (i : Fin n) : 0 < ginibreSimplexExpChart x i :=
  div_pos (Real.exp_pos _) (ginibreSimplexExpTotal_pos _)

theorem one_sub_sum_ginibreSimplexExpChart (x : V) :
    1-(∑ i, ginibreSimplexExpChart x i)=(ginibreSimplexExpTotal x)⁻¹ := by
  unfold ginibreSimplexExpChart
  rw [← Finset.sum_div]
  have ht := (ginibreSimplexExpTotal_pos x).ne'
  field_simp [ht]
  unfold ginibreSimplexExpTotal
  ring

theorem ginibreSimplexExpChart_mem (x : V) : ginibreSimplexExpChart x ∈ ginibreOpenSimplex n := by
  refine ⟨ginibreSimplexExpChart_pos x,sub_pos.mp ?_⟩
  rw [one_sub_sum_ginibreSimplexExpChart]
  exact inv_pos.mpr (ginibreSimplexExpTotal_pos x)

def ginibreSimplexLogChart (p : V) : V := fun i ↦ Real.log (p i/(1-∑ j, p j))

theorem ginibreSimplexLogChart_exp (x : V) :
    ginibreSimplexLogChart (ginibreSimplexExpChart x) = x := by
  funext i
  rw [ginibreSimplexLogChart,one_sub_sum_ginibreSimplexExpChart,
    ginibreSimplexExpChart,div_eq_mul_inv _ (_⁻¹),inv_inv,div_mul_cancel₀ _ (ginibreSimplexExpTotal_pos x).ne',
    Real.log_exp]

theorem ginibreSimplexExpChart_log (p : V) (hp : p ∈ ginibreOpenSimplex n) :
    ginibreSimplexExpChart (ginibreSimplexLogChart p)=p := by
  have hp' : (∀ i, 0<p i) ∧ ∑ i, p i<1 := hp
  let t := 1-∑ i, p i
  have ht : 0<t := sub_pos.mpr hp'.2
  have hExp (i : Fin n) : Real.exp (ginibreSimplexLogChart p i)=p i/t :=
    Real.exp_log (div_pos (hp'.1 i) ht)
  have hTot : ginibreSimplexExpTotal (ginibreSimplexLogChart p)=t⁻¹ := by
    rw [ginibreSimplexExpTotal]
    simp_rw [hExp]
    rw [← Finset.sum_div]
    field_simp [ht.ne']
    unfold t
    ring
  funext i
  rw [ginibreSimplexExpChart,hTot,hExp,div_eq_mul_inv _ (_⁻¹),inv_inv,div_mul_cancel₀ _ ht.ne']

theorem injective_ginibreSimplexExpChart : Function.Injective (ginibreSimplexExpChart (n:=n)) :=
  Function.LeftInverse.injective ginibreSimplexLogChart_exp

theorem image_ginibreSimplexExpChart :
    ginibreSimplexExpChart '' (univ : Set V) = ginibreOpenSimplex n := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,_,rfl⟩
    exact ginibreSimplexExpChart_mem x
  · intro p hp
    exact ⟨ginibreSimplexLogChart p,mem_univ _,ginibreSimplexExpChart_log p hp⟩

end NHBandPoisson
