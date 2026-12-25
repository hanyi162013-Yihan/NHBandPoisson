module

public import NHBandPoisson.BulkRingDiskPoissonRate
public import NHBandPoisson.PoissonQuarterRootScale

/-! The periodic joint count error in disjoint disks is bounded by
a constant times the fourth root of the bandwidth ratio. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology BigOperators

namespace NHBandPoisson

def BulkDiskQuarterRootRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) (I : Type*) [Fintype I] : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (u : I→ℂ) (r : I→ℝ),
        (∀ i,0≤r i) → (∀ i,‖u i‖+r i≤R) →
        (Pairwise fun i j ↦ Disjoint (ball (u i) (r i)) (ball (u j) (r j))) →
        ∀ S : Set (I→ℕ),
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
        let B := fun i ↦ ball (u i) (r i)
        |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z B).real S-
          (planarPoissonWindowCountVectorLaw B).real S|≤
          C*poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ)

abbrev BulkRingDiskQuarterRootRate (I : Type*) [Fintype I] : Prop :=
  BulkDiskQuarterRootRate matrixLaw I

set_option maxHeartbeats 1400000 in
theorem bulkRingDiskQuarterRootRate_of_finite {I : Type*} [Fintype I]
    (hFinite : BulkRingDiskPoissonRate I) : BulkRingDiskQuarterRootRate I := by
  intro δ R hδ hδ' hR
  obtain ⟨c,hc,C,hC,D,hD,A,hA,α,hα,a,ha,b,hb,M,hFinite⟩ := hFinite δ 1 hδ hδ' zero_le_one
  let V₀ := (Fintype.card I:ℝ)*(Real.pi*R^2)
  let area := Real.pi*R^2/c
  let E := (3*A+(992*Real.exp 24/3)*C*(8/δ)*(R*Real.sqrt (2/c)))/c
  let H := (8*C/c)*V₀*(a+2)+(Fintype.card I:ℝ)*b
  let G := 4*(C*area)^2+4*D*area*Real.sqrt (R/Real.sqrt c)
  let J := 1+2*H+G+E*V₀
  have hV₀ : 0≤V₀ := by unfold V₀; positivity
  have hE : 0≤E := by unfold E; positivity
  have hH : 0≤H := by unfold H; positivity
  have hG : 0≤G := by unfold G area; positivity
  have hJ : 0<J := by unfold J; positivity
  refine ⟨J,hJ,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [eventually_poissonQuarterRoot_conditions ha hα hδ (c:=c) R M W L hW hL hN hScale] with n hn
  obtain ⟨hL₆,hN₄,hLog,hCollar,hMin,hMax,hM,hβ,hαβ,hSmall⟩ := hn
  intro z hz u r hr hGeom hDis S s B
  let N := W n*L n
  let k := poissonPathBlocks N
  let h := poissonCollarBlocks a (W n) N
  let β := poissonBandwidthRatio (W n) N
  let γ := Real.sqrt (Real.sqrt β)
  let q := (W n:ℝ)*(k:ℝ)/(N:ℝ)
  let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*(N:ℝ))))
  let η := (A*(W n:ℝ)^636*(Real.exp (-α*(L n:ℝ)/W n)+2*Real.exp (-α*(k:ℝ)/W n))+
    (992*Real.exp 24/3)*C*(8/δ)*(R*Real.sqrt (q/c)))/c
  let V := ∑ i,Real.pi*(r i)^2
  have hV : V≤V₀ := by
    calc
      _≤∑ _i : I,Real.pi*R^2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i)
          ((le_add_of_nonneg_left (norm_nonneg _)).trans (hGeom i)) 2) Real.pi_pos.le
      _=_ := by unfold V₀; rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hV' : 0≤V := by unfold V; positivity
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<6).trans_le hL₆
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg (W n) ((by decide : 1≤4).trans hN₄)
  have hγ₀ : 0≤γ := Real.sqrt_nonneg _
  obtain ⟨hHK,hq,hχ,hInv,_,hη⟩ := poissonErrors_le_bandwidthQuarterRoot ha.le hα hc hC hA.le
    hδ hR.le hR.le hW₀ hL₀ hN₄ hLog hMax hβ hαβ
  have hCut : (8*C/c)*V*((h:ℝ)/(k:ℝ))+(Fintype.card I:ℝ)*b*(N:ℝ)⁻¹≤H*γ := by
    have he : (8*C/c)*V*((h:ℝ)/(k:ℝ))≤(8*C/c)*V₀*((a+2)*γ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hV (by positivity)) hHK (by positivity) (by positivity)
    exact (add_le_add he (mul_le_mul_of_nonneg_left hInv (by positivity))).trans_eq (by unfold H; ring)
  have hMoments : 2*(C*area)^2*q+2*D*area*χ≤G*γ :=
    (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
      (mul_le_mul_of_nonneg_left hχ (by unfold area; positivity))).trans_eq (by unfold G; ring)
  have hDensity : η*V≤(E*V₀)*γ :=
    (mul_le_mul hη hV hV' (mul_nonneg hE hγ₀)).trans_eq (by ring)
  have hErr := hFinite (W n) (L n) hW₀ hL₆ hCollar hMin hMax hM hR hSmall u r hr hGeom hDis z hz S
  change |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-
      (planarPoissonWindowCountVectorLaw B).real S|≤
      2*((8*C/c)*V*((h:ℝ)/(k:ℝ))+(Fintype.card I:ℝ)*b*(N:ℝ)^(-(1:ℝ)))+
      2*(C*area)^2*q+2*D*area*χ+η*V at hErr
  rw [Real.rpow_neg_one] at hErr
  rw [← sqrt_sqrt_eq_rpow_quarter hβ₀]
  change _≤J*γ
  refine hErr.trans ?_
  have hCoeff : J*γ=γ+2*(H*γ)+G*γ+(E*V₀)*γ := by unfold J; ring
  linarith only [hCut,hMoments,hDensity,hγ₀,hCoeff]

end NHBandPoisson
