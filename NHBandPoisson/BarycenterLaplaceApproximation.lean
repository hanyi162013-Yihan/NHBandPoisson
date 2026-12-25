module

public import NHBandPoisson.BarycenterPieceTestApproximation
public import NHBandPoisson.PeriodicPartitionWindowMassLimit
public import NHBandPoisson.PoissonWindowRareEventMass

/-! The Laplace expectation of the continuous mark can be compared with
a physical-piece Laplace expectation using only the first window moment. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix CompactlySupported

namespace NHBandPoisson

theorem integral_abs_sub_le_of_ae_le_off
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G K : Ω→ℝ} (hF : Measurable F) (hG : Measurable G) (hK : Measurable K)
    (hKF : Integrable K μ) (hK₀ : ∀ x,0≤K x)
    (hFb : ∀ x,F x∈Icc (0:ℝ) 1) (hGb : ∀ x,G x∈Icc (0:ℝ) 1)
    (S : Set Ω) (hS : ∀ᵐ x ∂μ,x∈S → |F x-G x|≤K x) :
    (∫ x,|F x-G x| ∂μ)≤(∫ x,K x ∂μ)+μ.real Sᶜ := by
  let D := {x | K x < |F x-G x|}
  have hD : MeasurableSet D := measurableSet_lt hK (continuous_abs.measurable.comp (hF.sub hG))
  have hInt : Integrable (D.indicator (1:Ω→ℝ)) μ := (integrable_const _).indicator hD
  calc
    _ ≤ ∫ x,K x+D.indicator (1:Ω→ℝ) x ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg (F x-G x)) (hKF.add hInt)
      apply ae_of_all
      intro x
      change |F x-G x|≤K x+D.indicator (1:Ω→ℝ) x
      by_cases hx : x∈D
      · rw [indicator_of_mem hx,Pi.one_apply]
        apply le_trans _ (le_add_of_nonneg_left (hK₀ x))
        exact abs_le.mpr ⟨by linarith only [(hFb x).1,(hGb x).2],
          by linarith only [(hFb x).2,(hGb x).1]⟩
      · rw [indicator_of_notMem hx,add_zero]
        exact le_of_not_gt hx
    _ = (∫ x,K x ∂μ)+μ.real D := by rw [integral_add hKF hInt,integral_indicator_one hD]
    _ ≤ _ := by
      have hDS : μ D≤μ Sᶜ := by
        apply measure_mono_ae
        filter_upwards [hS] with x hx hDx
        exact fun hSx ↦ (not_lt_of_ge (hx hSx)) hDx
      exact add_le_add le_rfl (ENNReal.toReal_mono (measure_ne_top μ _) hDS)

theorem abs_integral_sub_le_integral_abs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G : Ω→ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFb : ∀ x,F x∈Icc (0:ℝ) 1) (hGb : ∀ x,G x∈Icc (0:ℝ) 1) :
    |(∫ x,F x ∂μ)-(∫ x,G x ∂μ)|≤∫ x,|F x-G x| ∂μ := by
  have hFD : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hFb x).1]; exact (hFb x).2)
  have hGD : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hGb x).1]; exact (hGb x).2)
  rw [← integral_sub hFD hGD]
  exact abs_integral_le_integral_abs

theorem abs_integral_sub_le_of_ae_le_off
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G K : Ω→ℝ} (hF : Measurable F) (hG : Measurable G) (hK : Measurable K)
    (hKF : Integrable K μ) (hK₀ : ∀ x,0≤K x)
    (hFb : ∀ x,F x∈Icc (0:ℝ) 1) (hGb : ∀ x,G x∈Icc (0:ℝ) 1)
    (S : Set Ω) (hS : ∀ᵐ x ∂μ,x∈S → |F x-G x|≤K x) :
    |(∫ x,F x ∂μ)-(∫ x,G x ∂μ)|≤(∫ x,K x ∂μ)+μ.real Sᶜ := by
  exact (abs_integral_sub_le_integral_abs μ hF hG hFb hGb).trans
    (integral_abs_sub_le_of_ae_le_off μ hF hG hK hKF hK₀ hFb hGb S hS)

variable {W L : ℕ} {I : Type*} [Fintype I]

def periodicBarycenterLaplace (s : ℝ) (z : ℂ) (B : Set ℂ)
    (fR fL : ℂ×ℝ→ℝ) (A : BandMatrix W L) : ℝ :=
  Real.exp (-periodicBarycenterEnergy s z B fR fL A)

def physicalPieceLaplace (gR gL : I→ C_c(ℂ,ℝ)) (q : PhysicalLeafView I→PlanarVagueMeasure) : ℝ :=
  Real.exp (-physicalPieceTestEnergy gR gL q)

theorem physicalPieceLaplace_mem_unitInterval {gR gL : I→ C_c(ℂ,ℝ)}
    (hR : ∀ i,0≤gR i) (hL : ∀ i,0≤gL i) (q : PhysicalLeafView I→PlanarVagueMeasure) :
    physicalPieceLaplace gR gL q∈Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (physicalPieceTestEnergy_nonneg hR hL q))⟩

theorem continuous_physicalPieceLaplace (gR gL : I→ C_c(ℂ,ℝ)) :
    Continuous (physicalPieceLaplace gR gL) :=
  (continuous_physicalPieceTestEnergy gR gL).neg.rexp

def physicalPieceLaplaceTest {gR gL : I→ C_c(ℂ,ℝ)} (hR : ∀ i,0≤gR i) (hL : ∀ i,0≤gL i) :
    BoundedContinuousFunction (PhysicalLeafView I→PlanarVagueMeasure) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨physicalPieceLaplace gR gL,continuous_physicalPieceLaplace gR gL⟩ 1
    (fun x y ↦ by
      change dist (physicalPieceLaplace gR gL x) (physicalPieceLaplace gR gL y)≤1
      have hx := physicalPieceLaplace_mem_unitInterval hR hL x
      have hy := physicalPieceLaplace_mem_unitInterval hR hL y
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩)

set_option maxHeartbeats 1400000 in
theorem abs_integral_periodicBarycenterLaplace_sub_pieceTests_le
    (P : OpenPathPartition L) (e : I≃P.Leaf) (hW : 0<W) (hL : 0<L)
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) {a : ℂ} (ha : a∉B)
    {ε ξ d : ℝ} (hξ : 0≤ξ)
    (u : I→ℝ) (hU : ∀ i,u i∈Icc (0:ℝ) 1)
    (hD : ∀ i,((P.leafLength (e i):ℝ)/(L:ℝ))+ε+
      |(P.leafStart (e i):ℝ)/(L:ℝ)-u i|≤d)
    (fR fL : C(ℂ×ℝ,ℝ)) (hfR : 0≤fR) (hfL : 0≤fL)
    (gR gL : I→ C_c(ℂ,ℝ)) (hgR : ∀ i,0≤gR i) (hgL : ∀ i,0≤gL i)
    (hGR : ∀ i,∀ w∈B,gR i w=fR (w,u i)) (hGL : ∀ i,∀ w∈B,gL i w=fL (w,u i))
    (hFR : ∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d → |fR (w,x)-fR (w,y)|≤ξ)
    (hFL : ∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d → |fL (w,x)-fL (w,y)|≤ξ) :
    let μ := matrixLaw W L
    |(∫ A,periodicBarycenterLaplace s z B fR fL A ∂μ)-
      (∫ A,physicalPieceLaplace gR gL (physicalLeafWindowObservation P e s z a B ε A) ∂μ)|≤
      (2*ξ)*(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ)+
      μ.real (partitionUnitEigenvectorsHighMassEvent P ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) ε)ᶜ := by
  intro μ
  let S := partitionUnitEigenvectorsHighMassEvent (W:=W) P ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) ε
  let F := periodicBarycenterLaplace (W:=W) (L:=L) s z B fR fL
  let G := physicalPieceLaplace gR gL ∘ physicalLeafWindowObservation (W:=W) P e s z a B ε
  let K (A : BandMatrix W L) := (2*ξ)*(scaledBandWindowCount s z B A:ℝ)
  have hI : Integrable K μ := (integrable_scaledBandWindowCount_real μ s z hB).const_mul _
  have hF : Measurable F := (measurable_periodicBarycenterEnergy s z hB
    fR.continuous.measurable fL.continuous.measurable).neg.exp
  have hG : Measurable G := (continuous_physicalPieceLaplace gR gL).measurable.comp
    (measurable_physicalLeafWindowObservation P e s z a hB ε)
  have h₀ (A : BandMatrix W L) := periodicBarycenterEnergy_nonneg s z B (fR:=fR) (fL:=fL) hfR hfL A
  have hFb (A : BandMatrix W L) : F A∈Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h₀ A))⟩
  have hGb (A : BandMatrix W L) : G A∈Icc (0:ℝ) 1 := physicalPieceLaplace_mem_unitInterval hgR hgL _
  have hK : Measurable K := by
    change Measurable (fun A : BandMatrix W L ↦ (2*ξ)*(scaledBandWindowCount s z B A:ℝ))
    exact ((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
      (measurable_scaledBandWindowCount s z hB)).const_mul _
  have hKS (A : BandMatrix W L) : 0≤K A := mul_nonneg (mul_nonneg zero_le_two hξ) (Nat.cast_nonneg _)
  change |(∫ A,F A ∂μ)-(∫ A,G A ∂μ)|≤_
  rw [← integral_const_mul]
  refine abs_integral_sub_le_of_ae_le_off μ hF hG hK hI hKS hFb hGb S ?_
  filter_upwards [ae_charpoly_separable (ℓ:=L) hW,ae_charpoly_adjoint_separable W L hW] with A hA hA' hAS
  apply (abs_exp_neg_sub_exp_neg_le (h₀ A) (physicalPieceTestEnergy_nonneg hgR hgL _)).trans
  exact abs_periodicBarycenterEnergy_sub_pieceTests_le P e hL s z ha A hA hA' hAS u hU hD
    fR fL gR gL hGR hGL hFR hFL

end NHBandPoisson
