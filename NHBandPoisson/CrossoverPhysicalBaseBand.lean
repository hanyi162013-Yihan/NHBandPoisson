module

public import NHBandPoisson.CrossoverFlatInverseRowNorm
public import NHBandPoisson.GinibrePeriodicSparseNorm

/-! Local perturbations of the physical augmented base control its
row-sum norm with a factor independent of the ring length. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Matrix.Norms.Operator Topology

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "P" => Fin k×Fin k
local notation "I" => J×P
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "S" => Matrix (I⊕I) (I⊕I) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem norm_crossoverPhysicalAugmented_sub_flat_le_band (g h R : J→M) (u : J→U) (a : ℂ)
    {ε : ℝ} (hε : 0≤ε) :
    let D := ginibreRingGaugedAugmented g h R u a-ginibreRingGaugedAugmentedFlat l k a
    (∀ i j,‖D i j‖≤ε) → ‖D‖≤6*(k:ℝ)^2*ε := by
  intro D hD
  have hN : 0≤6*(k:ℝ)^2*ε := by positivity
  apply crossover_linftyNorm_le_of_row_sums _ hN
  intro i
  let t₀ := ginibreRingAugmentedSite (k:=k) i
  have hBand (j : I⊕I) (hj : 1<cyclicBlockDistance t₀ (ginibreRingAugmentedSite (k:=k) j)) :
      D i j=0 := by
    change ginibreRingGaugedAugmented g h R u a i j-ginibreRingGaugedAugmentedFlat l k a i j=0
    rw [ginibreBandedWithin_ringGaugedAugmented g h R u a i j hj,
      show ginibreRingGaugedAugmentedFlat l k a i j=0 from
        ginibreBandedWithin_ringGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ) • (1:M)) (fun _ ↦ (1:U)) a i j hj,
      sub_self]
  rw [Fintype.sum_sum_type]
  have hSum (f : I→I⊕I) (hf : ∀ j,ginibreRingAugmentedSite (k:=k) (f j)=j.1) :
      (∑ j,‖D i (f j)‖)≤3*(k:ℝ)^2*ε := by
    have h := sum_ginibrePeriodicBandWeights_le («J»:=P) t₀ 1 (fun j ↦ ‖D i (f j)‖) hε
      (fun j ↦ hD i (f j)) (fun j hj ↦ by rw [hBand (f j) (by rwa [hf j]),norm_zero])
    norm_num [Fintype.card_prod,Fintype.card_fin] at h
    simpa only [pow_two] using h
  exact (add_le_add (hSum Sum.inl fun _ ↦ rfl) (hSum Sum.inr fun _ ↦ rfl)).trans_eq (by ring)

theorem tendsto_norm_crossoverPhysicalAugmented_sub_flat_of_uniform_entry
    (l : ℕ→ℕ) (a : ℕ→ℂ)
    (g h R : ∀ n,Fin (l n+1)→M) (u : ∀ n,Fin (l n+1)→U) (ε : ℕ→ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hε₀ : ∀ᶠ n in atTop,0≤ε n) :
    let D n := ginibreRingGaugedAugmented (g n) (h n) (R n) (u n) (a n)-
      ginibreRingGaugedAugmentedFlat (l n) k (a n)
    (∀ᶠ n in atTop,∀ i j,‖D n i j‖≤ε n) → Tendsto (fun n ↦ ‖D n‖) atTop (𝓝 0) := by
  intro D hD
  refine squeeze_zero' (g:=fun n ↦ 6*(k:ℝ)^2*ε n) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [hε₀,hD] with n hn hD
    exact norm_crossoverPhysicalAugmented_sub_flat_le_band (g n) (h n) (R n) (u n) (a n) hn hD
  · simpa only [mul_zero] using hε.const_mul (6*(k:ℝ)^2)

end NHBandPoisson
