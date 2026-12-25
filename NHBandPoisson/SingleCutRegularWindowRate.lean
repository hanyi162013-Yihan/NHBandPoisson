module

public import NHBandPoisson.SingleCutWindowBoundaryCountRate

/-! A uniform rate for windows with a linear area bound on the
neighborhoods of their frontiers. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology BigOperators

namespace NHBandPoisson

def BulkCutPairRegularWindowCountRate (I : Type*) [Fintype I] (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ R P : ℝ,0<δ → δ<1 → 0<R → 0≤P → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop → SingleCutBandwidthScale W L →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (B : I→Set ℂ),
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) →
        (∀ i,∀ r∈Ioc (0:ℝ) 1,volume.real (thickening r (frontier (B i)))≤P*r) →
        ∀ S : Set (I→ℕ),
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
        |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-
          (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S|≤
          C*singleCutBandwidthRatio (W n) (W n*L n)

set_option maxHeartbeats 1100000 in
theorem bulkCutPairRegularWindowCountRate_of_boundaryRate {I : Type*} [Fintype I] {ν : ℕ→ℂ→ℝ}
    (hBoundary : BulkCutPairBorelWindowBoundaryRate I ν) :
    BulkCutPairRegularWindowCountRate I ν := by
  intro δ R P hδ hδ' hR hP
  obtain ⟨C,hC,D,hD,hBoundary⟩ := hBoundary δ hδ hδ'
  let V := volume.real (closedBall (0:ℂ) R)
  let k : ℝ := Fintype.card I
  let J := 1+C*k*P+D*k*V
  have hV : 0≤V := measureReal_nonneg
  have hk : 0≤k := Nat.cast_nonneg _
  have hJ : 0<J := by unfold J; positivity
  refine ⟨J,hJ,?_⟩
  intro W L hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hBoundary W L hW hL hN hScale R hR,hLog.eventually_ge_atTop 1,
    hN.eventually_ge_atTop 1] with n hn hLog₁ hN₁ z hz B hB hBR hP' S
  intro s
  let N := W n*L n
  let r := (N:ℝ)⁻¹
  let β := singleCutBandwidthRatio (W n) N
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN₁
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans_le hNr)
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hNr
  have hInv : r≤β := inv_size_le_singleCutBandwidthRatio (hW n) hLog₁
  have hβ : 0≤β := hr.le.trans hInv
  have hFront : (∑ i,volume.real (thickening r (frontier (B i))))≤k*(P*r) := by
    calc
      _≤∑ _i : I,P*r := Finset.sum_le_sum fun i _ ↦ hP' i r ⟨hr,hr₁⟩
      _=_ := by unfold k; rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hAreas : (∑ i,volume.real (B i))≤k*V := by
    calc
      _≤∑ _i : I,V := Finset.sum_le_sum fun i _ ↦
        measureReal_mono (hBR i) (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
      _=_ := by unfold k; rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he := hn z hz B hB hBR S
  change _≤J*β
  refine he.trans ?_
  change C*(∑ i,volume.real (thickening r (frontier (B i))))+
    D*(∑ i,volume.real (B i))*β≤J*β
  calc
    _≤C*(k*(P*r))+D*(k*V)*β :=
      add_le_add (mul_le_mul_of_nonneg_left hFront hC)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAreas hD.le) hβ)
    _≤(C*k*P)*β+D*(k*V)*β := by
      rw [show C*(k*(P*r))=(C*k*P)*r by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hInv (by positivity)) le_rfl
    _≤_ := by unfold J; nlinarith only [hβ]

end NHBandPoisson
