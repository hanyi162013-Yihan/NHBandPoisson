module

public import NHBandPoisson.RingDiskCountPoissonRate
public import NHBandPoisson.UnfoldedRingDensityRate

/-! A finite-size version of the periodic Poisson count limit with all
three errors bounded in terms of the model parameters. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

/-- For disjoint unfolded disks, the error is controlled by the collar
fraction, the path count moments, and the finite reference-ring density.
The bound is uniform over bulk centers, disk positions within the specified
radius, and all events of the count vector. -/
def BulkRingDiskPoissonRate (I : Type*) [Fintype I] : Prop :=
  ∀ δ p : ℝ,0<δ → δ<1 → 0≤p →
    ∃ c>0,∃ C≥0,∃ D≥0,∃ A>0,∃ α>0,∃ a>0,∃ b>0,∃ M : ℕ,
      ∀ W L : ℕ,0<W → 6≤L →
      let N : ℝ := ((W*L:ℕ):ℝ)
      let k := poissonPathBlocks (W*L)
      let h := poissonCollarBlocks a W (W*L)
      let q := (W:ℝ)*(k:ℝ)/N
      2*h+2*h<L → 2*h≤k → k≤L → M≤2*h →
      ∀ {R : ℝ},0<R → R*Real.sqrt (q/c)≤δ/16 →
      let area := Real.pi*R^2/c
      let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*N)))
      let η := (A*(W:ℝ)^636*(Real.exp (-α*(L:ℝ)/W)+2*Real.exp (-α*(k:ℝ)/W))+
        (992*Real.exp 24/3)*C*(8/δ)*(R*Real.sqrt (q/c)))/c
      ∀ (u : I→ℂ) (r : I→ℝ),(∀ i,0≤r i) → (∀ i,‖u i‖+r i≤R) →
        (Pairwise fun i j ↦ Disjoint (ball (u i) (r i)) (ball (u j) (r j))) →
        ∀ z∈bulk δ,∀ S : Set (I→ℕ),
        let s := Real.sqrt (N*bulkMeanDensityLimit W z)
        let B := fun i ↦ ball (u i) (r i)
        let V := ∑ i,Real.pi*(r i)^2
        |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S-
          (planarPoissonWindowCountVectorLaw B).real S|≤
          2*((8*C/c)*V*((h:ℝ)/(k:ℝ))+(Fintype.card I:ℝ)*b*N^(-p))+
          2*(C*area)^2*q+2*D*area*χ+η*V

set_option maxHeartbeats 1500000 in
theorem bulkRingDiskPoissonRate_of_bulkLower {I : Type*} [Fintype I]
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkRingDiskPoissonRate I := by
  intro δ p hδ hδ' hp
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B₀,hB₀,D,hD,M₀,hUpper,hOpen,hHits⟩ :=
    exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨A,hA,α,hα,hDensity⟩ := exists_unfoldedRingDensity_rate_of_reference hδ hδ' hc hC
  obtain ⟨a₀,ha₀,b,hb,hRate⟩ := exists_ringDiskCountPoisson_rate (I:=I)
    hδ hδ'.le hp (R₀:=1) zero_lt_one hc hC hD hOpen hHits
  let a := max a₀ B₀
  let M := max M₀ 6
  refine ⟨c,hc,C,hC,D,hD,A,hA,α,hα,a,ha₀.trans_le (le_max_left _ _),b,hb,M,?_⟩
  intro W L hW hL N k h q hhL hhk hkL hM R hR hSmall area χ η u r hr hGeom hDis z hz S s B V
  have hL₀ : 0<L := (by decide : 0<6).trans_le hL
  have hh : 0<h := poissonCollarBlocks_pos a W (W*L)
  have hk : 0<k := (by omega : 0<2*h).trans_le hhk
  have hM₀ : M₀≤2*h := (le_max_left _ _).trans hM
  have hk₆ : 6≤k := ((le_max_right M₀ 6).trans hM).trans hhk
  have hN₀ : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL₀
  have hN₁ : 1≤N := by
    change (1:ℝ)≤((W*L:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hL₀)
  have hlog : a*(W:ℝ)*Real.log N≤((h-1:ℕ):ℝ) :=
    poissonCollarBlocks_log_le a W (W*L)
  have hCoeff : 0≤(W:ℝ)*Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN₁)
  have hlog₀ : a₀*(W:ℝ)*Real.log N≤((h-1:ℕ):ℝ) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left a₀ B₀) hCoeff).trans (by simpa only [mul_assoc] using hlog)
  have hlogW : Real.log (2*(W:ℝ))≤Real.log N := by
    apply Real.log_le_log (by positivity)
    change (2*(W:ℝ))≤((W*L:ℕ):ℝ)
    rw [Nat.cast_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((by decide : 2≤6).trans hL)) (Nat.cast_nonneg _)
  have hRef : B₀*(W:ℝ)*Real.log (2*(W:ℝ))≤(k:ℝ) := by
    calc
      _≤B₀*(W:ℝ)*Real.log N := mul_le_mul_of_nonneg_left hlogW (by positivity)
      _≤a*(W:ℝ)*Real.log N := by
        rw [mul_assoc B₀,mul_assoc a]
        exact mul_le_mul_of_nonneg_right (le_max_right a₀ B₀) hCoeff
      _≤(h-1:ℕ) := hlog
      _≤(k:ℝ) := by exact_mod_cast (show h-1≤k by omega)
  have hν : c≤bulkMeanDensityLimit W z := hLower W (Nat.succ_le_iff.mpr hW) z hz
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le hν))
  have hT : 1≤Real.sqrt ((W*k:ℕ):ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hk))
  have hRatio : R/s≤δ/16 := by
    calc
      _≤R*(Real.sqrt ((W*k:ℕ):ℝ)/s) := by
        rw [div_eq_mul_inv,div_eq_mul_inv (Real.sqrt _)]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (inv_nonneg.mpr hs.le) hT) hR.le
      _≤R*Real.sqrt (q/c) := mul_le_mul_of_nonneg_left
        (sqrt_referenceSize_div_unfoldingScale_le hW hL₀ k hc hν) hR.le
      _≤_ := hSmall
  have hR₀ : R/s≤1 := by linarith
  have hRδ : R/s≤δ/8 := by linarith
  obtain ⟨P,hP,hSizes,_⟩ := OpenPathPartition.exists_lengthControlledPartition hk hkL
  have hρ : ∀ v∈ball (0:ℂ) R,|unfoldedRingDensity W L z v-1|≤η := by
    intro v hv
    exact hDensity W L k hW hL hk₆ (hUpper W k hW hk₆ hRef) z hz hν R hR.le
      hSmall v (ball_subset_closedBall hv)
  exact hRate P ((by decide : 3≤6).trans hL) hW hk hh hhL hP (fun i ↦ (hSizes i).le)
    hhk hM₀ hlog₀ hz hν hR hR₀ hRδ u r hr hGeom hDis hρ S

end NHBandPoisson
