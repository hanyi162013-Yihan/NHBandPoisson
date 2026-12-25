module

public import NHBandPoisson.UniformWindowFamilyPoissonRate
public import NHBandPoisson.OpenPoissonQuarterRootRate

/-! The one-seam comparison uses the same union of boundary
neighborhoods for an arbitrarily large finite family of windows. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

universe u

def BulkCutPairUniformWindowFamilyRate (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∃ C≥0,∃ D>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop → SingleCutBandwidthScale W L →
      ∀ R>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ (I : Type u) [Fintype I],∀ B : I→Set ℂ,
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) → ∀ S : Set (I→ℕ),
        let N := W n*L n
        let s := Real.sqrt ((N:ℝ)*ν (W n) z)
        |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-
          (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S|≤
          C*volume.real (windowFrontierUnion (N:ℝ)⁻¹ B)+
            D*volume.real (closedBall (0:ℂ) R)*singleCutBandwidthRatio (W n) N

set_option maxHeartbeats 1500000 in
theorem bulkCutPairUniformWindowFamilyRate_of_bulkLower {ν : ℕ→ℂ→ℝ}
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    BulkCutPairUniformWindowFamilyRate.{u} ν := by
  intro δ hδ hδ'
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  obtain ⟨A,hA,b,hb,hGap⟩ := exists_cutPair_unfoldedDiskGap_rate hδ hδ' (p:=3) (by norm_num) hc hν
  obtain ⟨C,hC,hMass⟩ := exists_cutPair_unfoldedWindow_pairMean_upper hδ hδ' hc hν
  let D := (A+b)/Real.pi
  refine ⟨C,hC,D,by unfold D; positivity,?_⟩
  intro W L hW hL hN hScale R hR
  let N (n : ℕ) := W n*L n
  have hLog : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hGap W L hW hL hN hScale (R+1) (by positivity),
    hMass W L hW hL hN hScale (R+1) (by positivity),hLog.eventually_ge_atTop 1] with n hG hM hLog₁
  intro z hz I _ B hB hBR S N' s
  let μ := matrixLaw (W n) (L n)
  let r := (N n:ℝ)⁻¹
  let V := closedBall (0:ℂ) R
  let T := windowFrontierUnion r B
  let β := singleCutBandwidthRatio (W n) (N n)
  let Δ := A*r^2*β+b*(N n:ℝ)^(-(3:ℝ))
  let X (A' : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A' j-z)
  let Y (A' : BandMatrix (W n) (L n)) := X (cutPeriodicWrap A')
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N n:ℝ) := by
    change (0:ℝ)<((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW₀ hL₀
  have hN₁ : 1≤(N n:ℝ) := by
    change (1:ℝ)≤((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW₀ hL₀)
  have hr : 0<r := inv_pos.mpr hN₀
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hN₁
  have hT : MeasurableSet T := (isOpen_windowFrontierUnion r B).measurableSet
  have hTR := windowFrontierUnion_subset_closedBall_add_one hr₁ hBR
  have hVFin : volume V≠∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hCut := measurePreserving_cutPeriodicWrap (W n) (L n)
  have hY : Measurable Y := hX.comp hCut.measurable
  have hDiff (w : ℂ) (hw : w∈V) :
      (∫ A',|configurationDiskCount (X A') w r-configurationDiskCount (Y A') w r| ∂μ)≤Δ :=
    hG z hz w r hr.le (add_le_add (by simpa only [V,mem_closedBall,dist_zero_right] using hw) hr₁)
  have hComp := abs_windowCountVectorLaw_sub_le_of_diskComparison μ hX hY hB measurableSet_closedBall
    hT hVFin hBR hr (fun i w hw ↦ mem_window_iff_in_ball_outside_windowFrontierUnion hr hw i) hDiff S
  have hPoissonOpen : scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B =
      μ.map (fun A i ↦ finitePointWindowCount (Y A) (B i)) := by
    unfold scaledBandWindowCountVectorLaw
    rw [← hCut.map_eq,Measure.map_map (measurable_scaledBandWindowCountVector s z hB) hCut.measurable]
    rfl
  rw [hPoissonOpen]
  refine hComp.trans (add_le_add ?_ ?_)
  · have hx (A' : BandMatrix (W n) (L n)) :
        (∑ j,T.indicator (fun _ : ℂ ↦ (1:ℝ)) (X A' j))=(scaledBandWindowCount s z T A':ℝ) :=
      (scaledBandWindowCount_cast_eq_sum s z T A').symm
    have hy (A' : BandMatrix (W n) (L n)) :
        (∑ j,T.indicator (fun _ : ℂ ↦ (1:ℝ)) (Y A' j))=(scaledBandWindowCount s z T (cutPeriodicWrap A'):ℝ) :=
      hx (cutPeriodicWrap A')
    simp only [hx,hy]
    exact hM z hz T hT hTR
  · have hInv : r≤β := inv_size_le_singleCutBandwidthRatio (hW n) hLog₁
    have hΔ' : (Real.pi*r^2)⁻¹*Δ=(A/Real.pi)*β+(b/Real.pi)*r := by
      unfold Δ
      rw [show r=(N n:ℝ)⁻¹ from rfl,Real.rpow_neg hN₀.le,Real.rpow_ofNat]
      field_simp [Real.pi_ne_zero,hN₀.ne']
    rw [show (Real.pi*r^2)⁻¹*(volume.real V*Δ)=volume.real V*((Real.pi*r^2)⁻¹*Δ) by ring,hΔ']
    exact ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv (by positivity))) measureReal_nonneg)).trans_eq
      (by
        change volume.real V*((A/Real.pi)*β+(b/Real.pi)*β)=
          ((A+b)/Real.pi)*volume.real V*β
        ring)

theorem bulkOpenUniformWindowFamilyPoissonRate_of_periodic_and_cut
    (hRing : BulkUniformWindowFamilyPoissonRate.{u} matrixLaw)
    (hCut : BulkCutPairUniformWindowFamilyRate.{u} bulkMeanDensityLimit) :
    BulkUniformWindowFamilyPoissonRate.{u} openMatrixLaw := by
  intro δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨H,hH,hRing⟩ := hRing δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨C,hC,D,hD,hCut⟩ := hCut δ hδ hδ'
  let V := volume.real (closedBall (0:ℂ) R)
  let K := H+C+D*V
  have hV : 0≤V := measureReal_nonneg
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hRing,hCut W L hW hL hN (singleCutBandwidthScale_of_poisson hN hScale) R hR,
    eventually_singleCutBandwidthRatio_le_poissonQuarterRoot W L hN hScale,hN.eventually_ge_atTop 1] with
    n hnRing hnCut hnScale hnN
  intro z hz I _ B hB hBR S N s
  let a := (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S
  let b := (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S
  let d := (PlanarPoissonSample.borelWindowCountVectorLaw B).real S
  let F := volume.real (windowFrontierUnion (N:ℝ)⁻¹ B)
  let γ := poissonBandwidthRatio (W n) N^(1/4:ℝ)
  have hF : 0≤F := measureReal_nonneg
  have hγ : 0≤γ := Real.rpow_nonneg (poissonBandwidthRatio_nonneg _ hnN) _
  have hRing' : |a-d|≤H*(F+γ) := hnRing z hz I B hB hBR S
  have hCut' : |a-b|≤C*F+(D*V)*γ :=
    (hnCut z hz I B hB hBR S).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnScale (mul_nonneg hD.le hV)))
  rw [abs_sub_comm a b] at hCut'
  change |b-d|≤K*(F+γ)
  refine ((abs_sub_le b a d).trans (add_le_add hCut' hRing')).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (show C+H≤K by unfold K; linarith [mul_nonneg hD.le hV]) hF
  have h2 := mul_le_mul_of_nonneg_right (show D*V+H≤K by unfold K; linarith) hγ
  linarith only [h1,h2,show K*(F+γ)=K*F+K*γ by ring,
    show C*F+(D*V)*γ+H*(F+γ)=(C+H)*F+(D*V+H)*γ by ring]

end NHBandPoisson
