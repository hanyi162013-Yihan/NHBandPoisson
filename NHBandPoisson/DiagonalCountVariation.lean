module

public import NHBandPoisson.ProductProbabilityVariation

/-! Two count readouts that agree with high probability have a joint
total variation limit supported on the diagonal. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology

namespace NHBandPoisson

theorem tendstoUniformly_diagonalCopies_of_countAgreement
    {Z : Type*} [MeasurableSpace Z] [DiscreteMeasurableSpace Z] [Countable Z]
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    {F G : ∀ n,Ω n→Z} (hF : ∀ n,Measurable (F n)) (hG : ∀ n,Measurable (G n))
    (Q : Measure Z)
    (hAgree : Tendsto (fun n ↦ (μ n).real {x | F n x≠G n x}) atTop (𝓝 0))
    (hGlim : TendstoUniformly (fun n S ↦ ((μ n).map (G n)).real S) (fun S ↦ Q.real S) atTop) :
    TendstoUniformly (fun n S ↦ ((μ n).map (fun x ↦ (F n x,G n x))).real S)
      (fun S ↦ (Q.map (fun z ↦ (z,z))).real S) atTop := by
  let D (z : Z) := (z,z)
  have hD : Measurable D := measurable_id.prodMk measurable_id
  apply Metric.tendstoUniformly_iff.mpr
  intro η hη
  filter_upwards [(tendsto_order.mp hAgree).2 (η/2) (by positivity),
    Metric.tendstoUniformly_iff.mp hGlim (η/2) (by positivity)] with n hn hNear S
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  let T (x : Ω n) := (F n x,G n x)
  let a := ((μ n).map T).real S
  let b := ((μ n).map (D ∘ G n)).real S
  let c := (Q.map D).real S
  have ha : |a-b|<η/2 :=
    (abs_measureReal_map_sub_le_of_agree_outside (μ n) ((hF n).prodMk (hG n)) (hD.comp (hG n))
      hS (B:={x | F n x≠G n x}) (by
        intro x hx
        change (F n x,G n x)=(G n x,G n x)
        rw [not_not.mp hx])).trans_lt hn
  have hBC : dist c b<η/2 := by
    change dist ((Q.map D).real S) (((μ n).map (D ∘ G n)).real S)<_
    rw [← Measure.map_map hD (hG n),measureReal_def,measureReal_def,Measure.map_apply hD hS,
      Measure.map_apply hD hS,← measureReal_def,← measureReal_def]
    exact hNear (D ⁻¹' S)
  change dist c a<η
  rw [Real.dist_eq,abs_sub_comm] at hBC ⊢
  exact (abs_sub_le a b c).trans_lt (by linarith only [ha,hBC])

end NHBandPoisson
