module

public import NHBandPoisson.CrossoverBulkRetainedRadialRatio
public import NHBandPoisson.CrossoverBulkPhysicalBorderMeasurable
public import NHBandPoisson.CrossoverClippedInsertionMean

/-! The exact radial determinant ratio can be inserted as a bounded
mark that agrees with the ratio on the retained chart eventually. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "E[" l "," Ω "]" => (J[l]→M)×(Ω×(Fin l→X))

def crossoverBulkPhysicalShiftedRadialDeterminant {Ω : Type*}
    (anchor : Ω→U) (Z : Ω→V[l]) (a : ℂ) (f : F→ℂ) (z : E[l,Ω]) : ℂ :=
  let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm z.2.2
  let y := ginibreClosedHeightReadout (anchor z.2.1) (crossoverCompactDecodedChartIncrements (Z z.2.1))
  (ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x)
    (fun i ↦ z.1 i-ginibreRingRadialShift f y i) y a).det

theorem measurable_crossoverBulkPhysicalShiftedRadialDeterminant
    {Ω : Type*} [MeasurableSpace Ω] {anchor : Ω→U} {Z : Ω→V[l]}
    (ha : Measurable anchor) (hZ : Measurable Z) (a : ℂ) (f : F→ℂ) :
    Measurable (crossoverBulkPhysicalShiftedRadialDeterminant anchor Z a f) := by
  let x (z : E[l,Ω]) := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm z.2.2
  let y (z : E[l,Ω]) := ginibreClosedHeightReadout (anchor z.2.1)
    (crossoverCompactDecodedChartIncrements (Z z.2.1))
  let R (z : E[l,Ω]) (i : J[l]) := z.1 i-ginibreRingRadialShift f (y z) i
  have hx : Measurable x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm.measurable.comp
    (measurable_snd.comp measurable_snd)
  have hy : Measurable y := (measurable_ginibreClosedHeightReadout l).comp
    ((ha.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_crossoverCompactDecodedChartIncrements.comp (hZ.comp (measurable_fst.comp measurable_snd))))
  have hR : Measurable R := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).sub ((measurable_ginibreRingRadialShift f i).comp hy)
  exact (continuous_id.matrix_det.measurable.comp (measurable_ginibreRingAugmented_physical a hx hR hy).2)

set_option maxHeartbeats 4700000 in
theorem exists_crossoverBulkRetainedRadialCorrection_mark_movingOffsets
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : ℕ→F→ℂ) (hd : ∀ n,(Matrix.diagonal (d n)).trace=0)
    {Q : ℝ} (hQ : 0≤Q) (hNorm : ∀ n,‖Matrix.diagonal (d n)‖≤Q)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ}
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (anchor : ∀ n,Ω n→U) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    (hAnchor : ∀ n,Measurable (anchor n)) (hZ : ∀ n,Measurable (Z n)) :
    let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let G n := crossoverBulkPhysicalShiftedRadialDeterminant (anchor n) (Z n) (a n)
    let z n (i : F) := a n+(σ n:ℂ)*d n i
    let R (n : ℕ) (x : E[l n,Ω n]) := G n (z n) x/G n (fun _ ↦ a n) x
    (∀ n,MeasurableSet (Cut n)) →
    ∃ g : ∀ n,E[l n,Ω n]→ℂ, (∀ n,Measurable (g n)) ∧ (∀ n x,‖g n x‖≤2) ∧
      (∀ e>0,∀ᶠ n in atTop,∀ x,‖g n x-1‖≤e) ∧
      ∀ᶠ n in atTop,∀ x∈Cut n,IsUnit (G n (z n) x) ∧ IsUnit (G n (fun _ ↦ a n) x) ∧
        g n x=R n x := by
  classical
  intro Cut σ G z R hCut
  let g (n : ℕ) (x : E[l n,Ω n]) :=
    if x∈Cut n then crossoverComplexClip 2 (by norm_num) (R n x) else 1
  have hM n : Measurable (g n) := by
    refine Measurable.ite (hCut n) ?_ measurable_const
    apply (crossoverComplexClip 2 (by norm_num)).continuous.measurable.comp
    exact (measurable_crossoverBulkPhysicalShiftedRadialDeterminant (hAnchor n) (hZ n) _ _).div
      (measurable_crossoverBulkPhysicalShiftedRadialDeterminant (hAnchor n) (hZ n) _ _)
  have hB n x : ‖g n x‖≤2 := by
    unfold g
    split
    · exact norm_crossoverComplexClip_le_radius (by norm_num) _
    · rw [norm_one]
      norm_num
  have hNear e (he : 0<e) : ∀ᶠ n in atTop,∀ x∈Cut n,
      IsUnit (G n (fun _ ↦ a n) x) ∧ IsUnit (G n (z n) x) ∧ ‖R n x-1‖<e :=
    eventually_crossoverBulkRetainedRadialCorrection_near_one_movingOffsets l hl hSize a hδ ha d hd hQ hNorm W hW hRatio
      anchor Z b hb₀ hb he
  have hOn : ∀ᶠ n in atTop,∀ x∈Cut n,IsUnit (G n (z n) x) ∧ IsUnit (G n (fun _ ↦ a n) x) ∧
      g n x=R n x := by
    filter_upwards [hNear 1 zero_lt_one] with n hn x hx
    obtain ⟨hG₀,hG',hR⟩ := hn x hx
    have hNR : ‖R n x‖≤2 := by
      calc
        ‖R n x‖ = ‖(R n x-1)+1‖ := by rw [sub_add_cancel]
        _ ≤ ‖R n x-1‖+‖(1:ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith only [hR]
    refine ⟨hG',hG₀,?_⟩
    rw [show g n x=crossoverComplexClip 2 (by norm_num) (R n x) from ite_eq_left hx]
    exact crossoverComplexClip_eq_self_of_norm_le _ hNR
  refine ⟨g,hM,hB,?_,hOn⟩
  intro e he
  filter_upwards [hNear e he,hOn] with n hn hOn' x
  by_cases hx : x∈Cut n
  · rw [(hOn' x hx).2.2]
    exact (hn x hx).2.2.le
  · rw [show g n x=1 from ite_eq_right hx,sub_self,norm_zero]
    exact he.le

set_option maxHeartbeats 4700000 in
theorem exists_crossoverBulkRetainedRadialCorrection_mark
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ}
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (anchor : ∀ n,Ω n→U) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    (hAnchor : ∀ n,Measurable (anchor n)) (hZ : ∀ n,Measurable (Z n)) :
    let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let G n := crossoverBulkPhysicalShiftedRadialDeterminant (anchor n) (Z n) (a n)
    let z n (i : F) := a n+(σ n:ℂ)*d i
    let R (n : ℕ) (x : E[l n,Ω n]) := G n (z n) x/G n (fun _ ↦ a n) x
    (∀ n,MeasurableSet (Cut n)) →
    ∃ g : ∀ n,E[l n,Ω n]→ℂ, (∀ n,Measurable (g n)) ∧ (∀ n x,‖g n x‖≤2) ∧
      (∀ e>0,∀ᶠ n in atTop,∀ x,‖g n x-1‖≤e) ∧
      ∀ᶠ n in atTop,∀ x∈Cut n,IsUnit (G n (z n) x) ∧ IsUnit (G n (fun _ ↦ a n) x) ∧
        g n x=R n x :=
  exists_crossoverBulkRetainedRadialCorrection_mark_movingOffsets l hl hSize a hδ ha (fun _ ↦ d) (fun _ ↦ hd)
    (norm_nonneg _) (fun _ ↦ le_rfl) W hW hRatio anchor Z b hb₀ hb hAnchor hZ

end NHBandPoisson
