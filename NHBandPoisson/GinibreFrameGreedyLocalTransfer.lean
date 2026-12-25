module

public import NHBandPoisson.GinibreGreedyLocalTransfer
public import NHBandPoisson.GinibreFrameGreedyTransferTail

/-! A fixed chart bounds the one-site overshoot uniformly in the
number of sites. Thus all subinterval transfers inside a greedy piece
are bounded by a constant depending only on the chart and threshold. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "K" => GinibreHermitianComponent k
local notation "X" => HermitianMatrixCoordinates k

private theorem continuous_ginibreHermitianTangentOfComponents :
    Continuous (ginibreHermitianTangentOfComponents (k:=k)) := by
  apply Continuous.prodMk
  · exact continuous_pi (fun i ↦ continuous_apply (show K from Sum.inl i))
  · apply continuous_pi
    intro p
    let a (z : K → ℝ) := z (.inr (.inl p))/Real.sqrt 2
    let b (z : K → ℝ) := z (.inr (.inr p))/Real.sqrt 2
    have ha : Continuous a := (continuous_apply _).div_const _
    have hb : Continuous b := (continuous_apply _).div_const _
    change Continuous (fun z ↦ (⟨a z,b z⟩:ℂ))
    have h : (fun z ↦ (⟨a z,b z⟩:ℂ))=(fun z ↦ (a z:ℂ)+Complex.I*(b z:ℂ)) := by
      funext z
      apply Complex.ext <;> simp
    rw [h]
    exact (Complex.continuous_ofReal.comp ha).add (continuous_const.mul (Complex.continuous_ofReal.comp hb))

private theorem continuous_ginibreFrameTriangular_transferSize :
    Continuous (fun x : X ↦ ginibreMatrixTransferSize (ginibreFrameTriangular x)) := by
  have hA : Continuous (ginibreFrameTriangular (k:=k)) := continuous_ginibreFrameTriangular_allRanks
  have hI : Continuous (fun x : X ↦ (ginibreFrameTriangular x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    have hd : (ginibreFrameTriangular x).det≠0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ginibreFrameTriangular x)).ne_zero
    exact (hA.matrix_det.continuousAt.inv₀ hd).smul hA.matrix_adjugate.continuousAt
  unfold ginibreMatrixTransferSize
  exact continuous_const.max (hA.norm.max hI.norm)

theorem exists_ginibreFrameTriangular_transferSize_le_on_box (k : ℕ) {ε : ℝ} (hε : 0≤ε) :
    ∃ B : ℝ, 1≤B ∧ ∀ x : HermitianMatrixCoordinates k,
      (∀ p : GinibreHermitianComponent k, |ginibreHermitianTangentComponent x p|≤ε) →
      ginibreMatrixTransferSize (ginibreFrameTriangular x)≤B := by
  let Ω := GinibreHermitianComponent k → ℝ
  let S : Set Ω := {z | ∀ i, z i∈Set.Icc (-ε) ε}
  let f (z : Ω) := ginibreMatrixTransferSize (ginibreFrameTriangular (ginibreHermitianTangentOfComponents z))
  have h₀ : (0:Ω)∈S := by
    intro i
    change -ε≤0 ∧ 0≤ε
    exact ⟨by linarith,hε⟩
  have hS : IsCompact S := isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
  have hf : Continuous f := continuous_ginibreFrameTriangular_transferSize.comp
    continuous_ginibreHermitianTangentOfComponents
  obtain ⟨z,hz,hMax⟩ := hS.exists_isMaxOn ⟨0,h₀⟩ hf.continuousOn
  refine ⟨f z,one_le_ginibreMatrixTransferSize _,?_⟩
  intro x hx
  have hMem : ginibreHermitianTangentComponent x∈S := fun p ↦ abs_le.mp (hx p)
  have h := hMax hMem
  change ginibreMatrixTransferSize (ginibreFrameTriangular
    (ginibreHermitianTangentOfComponents (ginibreHermitianTangentComponent x)))≤f z at h
  rwa [ginibreHermitianTangentOfComponents_component] at h

theorem exists_ginibreFrameGreedyTransferWithin_le (k : ℕ) {ε τ : ℝ} (hε : 0≤ε) (hτ : 0≤τ) :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)),
      x∈ginibreFrameClippingBox ε →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      ∀ s∈ginibreGreedyIntervalPartition (ginibreFrameTangentIntervalTransferLog x) τ,
        ∀ {a b : Fin (n+2)}, s.val.1≤a → a≤b → b≤s.val.2 →
          ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val≤C := by
  obtain ⟨B,hB,hSite⟩ := exists_ginibreFrameTriangular_transferSize_le_on_box (k+1) hε
  refine ⟨(k+1:ℝ)*((k+1:ℝ)*Real.exp τ*B)^2,by positivity,?_⟩
  intro n x hx g s hs a b ha hab hb
  have hg (i : Fin (n+1)) : ginibreMatrixTransferSize (g i).val≤B :=
    hSite _ (fun p ↦ hx i p)
  exact ginibreGreedyIntervalTransferWithin_le g hτ hB hg hs ha hab hb

end NHBandPoisson
