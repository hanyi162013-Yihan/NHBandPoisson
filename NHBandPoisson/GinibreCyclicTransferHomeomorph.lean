module

public import NHBandPoisson.GinibreCyclicTransferRegularity
public import Mathlib.Topology.Homeomorph.Lemmas

/-! On a compact retained coordinate chart the injective cyclic
transfer has a continuous inverse on its image. -/

@[expose] public noncomputable section

open Set Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "V" => (Fin (l+1) × (Fin k × Fin k) → ℝ)

theorem isClosed_ginibreCyclicTransferDomain (r : ℝ) :
    IsClosed (ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r) := by
  have h : ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r =
      ⋂ i : Fin (l+1), {x : V | ‖ginibreCyclicCoordinateMatrix x i‖≤r} := by
    ext x
    simp [ginibreCyclicTransferDomain]
  rw [h]
  apply isClosed_iInter
  intro i
  exact isClosed_le
    (((ginibreHermitianCoordinateMap k).continuous.comp (ginibreAngularCoordinateSlice k i).continuous).norm)
    continuous_const

theorem isCompact_ginibreCyclicTransferDomain_of_subset {r a : ℝ} (ha : 0<a)
    (hBox : ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r ⊆ ginibreProductExponentialBox a) :
    IsCompact (ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r) := by
  apply (isCompact_closedBall (0:V) a).of_isClosed_subset (isClosed_ginibreCyclicTransferDomain r)
  intro x hx
  have hb := hBox hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg ha.le).mpr
  intro i
  have hi := hb i.1
  change ginibreAngularCoordinateSlice k i.1 x ∈ Metric.ball 0 a at hi
  rw [Metric.mem_ball,dist_zero_right] at hi
  exact (norm_le_pi_norm (ginibreAngularCoordinateSlice k i.1 x) i.2).trans hi.le

theorem exists_ginibreCyclicTransferHomeomorph (k₀ : ℕ) (hk : 0<k₀)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax, ∀ r : ℝ, r≤δ →
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k₀) prev β₀ β₁
      let S := ginibreCyclicTransferDomain (k:=k₀) (J:=Fin (l+1)) r
      ∃ e : S ≃ₜ T '' S, ∀ x : S, (e x).val=T x.val := by
  obtain ⟨δ,hδ,h⟩ := exists_ginibreCyclicCoordinateTransfer_regular (k:=k₀) hk hq₀ hq₁
    (show (0:ℝ)<1 by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro l q hq r hr prev β₀ β₁ T S
  have hSub : S⊆ginibreCyclicTransferDomain (k:=k₀) δ :=
    fun x hx i ↦ (hx i).trans hr
  obtain ⟨hInj,hDiff,hBox,_⟩ := h l q hq
  let e := Equiv.Set.imageOfInjOn T S (hInj.mono hSub)
  have hCont : ContinuousOn T S := by
    intro x hx
    exact (hDiff x (hSub hx)).continuousAt.continuousWithinAt
  have hC : Continuous e := (continuousOn_iff_continuous_domRestrict.mp hCont).subtype_mk
    (fun x ↦ mem_image_of_mem T x.property)
  let : CompactSpace S := isCompact_iff_compactSpace.mp
    (isCompact_ginibreCyclicTransferDomain_of_subset (show (0:ℝ)<1 by norm_num) (hSub.trans hBox))
  exact ⟨hC.homeoOfEquivCompactToT2,fun _ ↦ rfl⟩

end NHBandPoisson
