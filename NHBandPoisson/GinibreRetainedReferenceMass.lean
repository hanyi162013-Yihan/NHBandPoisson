module

public import NHBandPoisson.GinibreRetainedPositiveFrameMass
public import NHBandPoisson.GinibreRetainedWishartMass

/-! The combined positive-frame and translated radial reference
measure has unit limiting mass on the retained domain. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_tendsto_ginibreRetainedReferenceMass {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (k : ℕ) {d : ℝ} (hd : 0<d) :
    ∃ ε₀>0, ∀ {ε : ℝ}, 0<ε → ε≤ε₀ →
      ∀ (l W : ℕ→ℕ) (q : ℕ→ℝ),
        (∀ᶠ n in atTop,3≤l n+1 ∧ 0≤q n ∧ q n≤1-δ) →
        Tendsto W atTop atTop →
        Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 0) →
        let μ n := (ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)).restrict
          (ginibreFrameClippingBox (k:=k) (n:=l n) ε)
        let ν n := (Measure.pi (fun _ : Fin (l n+1) ↦
          ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))).restrict
          (ginibreScalarWishartTube (k:=k) (l:=l n) d)
        Tendsto (fun n ↦ ((μ n).prod (ν n)).real univ) atTop (𝓝 1) := by
  obtain ⟨ε₀,hε₀,H⟩ :=
    exists_tendsto_ginibreFrameNormalizedTrueTangentMeasure_clippingBox_mass hδ hδ' k
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hε' l W q hBulk hW hRatio μ ν
  have hW' : ∀ᶠ n in atTop,0<W n := (tendsto_atTop.mp hW 1).mono fun _ h ↦ h
  have hμ : Tendsto (fun n ↦ (μ n).real univ) atTop (𝓝 1) := by
    apply (H hε hε' l W q hBulk hW hRatio).congr
    intro n
    unfold μ Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hν : Tendsto (fun n ↦ (ν n).real univ) atTop (𝓝 1) := by
    apply (tendsto_ginibreScalarWishartTube_mass k hd l W hW' hRatio).congr
    intro n
    unfold ν Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have h := hμ.mul hν
  rw [one_mul] at h
  refine h.congr (fun n ↦ ?_)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
  let _ : IsProbabilityMeasure (Measure.pi (fun _ : Fin (l n+1) ↦
      ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))) := inferInstance
  let _ : IsFiniteMeasure (ν n) := by unfold ν; infer_instance
  have hProd : (μ n).prod (ν n) univ=(μ n) univ*(ν n) univ := by
    rw [← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.real,hProd,ENNReal.toReal_mul]

end NHBandPoisson
