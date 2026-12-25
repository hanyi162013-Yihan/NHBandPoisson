module

public import NHBandPoisson.GinibreSignedAngularTransport

/-! A single continuous density on the angular chart works for all
integrable product tests. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace NHBandPoisson

theorem exists_integral_ginibreSignedChart_product
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [HasOuterApproxClosed X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (E : Z→X) (D : Set Z) (A : Z→ℂ) (T : Y→X) (hT : Measurable T)
    (g : Y→ℂ) (hg : Measurable g) (hgI : Integrable g η)
    (hTest : ∀ mark : X→ℂ,ContinuousOn mark (E '' D) →
      ∃ f : X→ℂ,Continuous f ∧ f.support⊆E '' D ∧
        (∀ z∈D,f (E z)=A z*mark (E z)) ∧
        (∫ x,f x ∂μ)=∫ y,g y*mark (T y) ∂η) :
    ∃ f : X→ℂ,Continuous f ∧ f.support⊆E '' D ∧ (∀ z∈D,f (E z)=A z) ∧
      ∀ {S : Type*} [MeasurableSpace S] (ν : Measure S) [SFinite ν],
        ∀ F : S×X→ℂ, Measurable F →
        Integrable (fun y : S×Y ↦ g y.2*F (y.1,T y.2)) (ν.prod η) →
        Integrable (fun x : S×X ↦ f x.2*F x) (ν.prod μ) ∧
        (∫ x : S×X,f x.2*F x ∂ν.prod μ)=∫ y : S×Y,g y.2*F (y.1,T y.2) ∂ν.prod η := by
  obtain ⟨f,hf,hfS,hfD,_⟩ := hTest (fun _ ↦ 1) continuousOn_const
  have hA (z : Z) (hz : z∈D) : f (E z)=A z := by simpa only [mul_one] using hfD z hz
  refine ⟨f,hf,hfS,hA,?_⟩
  have hfI : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEq (φ : X→ᵇℝ) :
      (∫ x,f x*(φ x:ℂ) ∂μ)=∫ y,g y*(φ (T y):ℂ) ∂η := by
    let mark (x : X) := (φ x:ℂ)
    have hm : Continuous mark := Complex.continuous_ofReal.comp φ.continuous
    obtain ⟨v,_,hvS,hvD,hv⟩ := hTest mark hm.continuousOn
    have he (x : X) : f x*mark x=v x := by
      by_cases h : x∈E '' D
      · obtain ⟨z,hz,rfl⟩ := h
        rw [hA z hz,hvD z hz]
      · rw [Function.support_subset_iff'.mp hfS x h,Function.support_subset_iff'.mp hvS x h,zero_mul]
    calc
      _ = ∫ x,v x ∂μ := integral_congr_ae (ae_of_all _ he)
      _ = _ := hv
  intro S _ ν _ F hF hFη
  exact integral_ginibre_complexWeight_prod_transport μ η ν T hT f g hf.measurable hg hfI hgI
    hEq F hF hFη

end NHBandPoisson
