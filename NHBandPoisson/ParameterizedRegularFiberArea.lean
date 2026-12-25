module

public import NHBandPoisson.RegularFiberArea
public import NHBandPoisson.LinearMapBlockTriangular
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Joint area formula when the free coordinates are carried along
unchanged. The parameter and the fiber can therefore be integrated together. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace NHBandPoisson

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [BorelSpace P]

/-- The joint multiplicity of a parameterized pivot solve is measurable.
The absolute determinant is the derivative only in the pivot chart directions. -/
theorem parameterized_regular_fiber_area (μ : Measure (E × P)) [IsAddHaarMeasure μ]
    {f : E × P → E} {s : Set (E × P)} {Df : E × P → E × P →L[ℝ] E}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, HasStrictFDerivAt f (Df z) z)
    (hd : ∀ z ∈ s, ((Df z).comp (ContinuousLinearMap.inl ℝ E P)).det ≠ 0)
    (g : E × P → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun y : E × P ↦
      ∑' z : {z : E | (z,y.2) ∈ s ∧ f (z,y.2) = y.1}, g (z,y.2)) ∧
    (∫⁻ y : E × P,
      (∑' z : {z : E | (z,y.2) ∈ s ∧ f (z,y.2) = y.1}, g (z,y.2)) ∂μ) =
      ∫⁻ z in s, ENNReal.ofReal |((Df z).comp (ContinuousLinearMap.inl ℝ E P)).det| * g z ∂μ := by
  classical
  let H (x : E × P) := (f x,x.2)
  let D (x : E × P) := (Df x).prod (ContinuousLinearMap.snd ℝ E P)
  have hH (x : E × P) (hx : x ∈ s) : HasStrictFDerivAt H (D x) x :=
    (hf x hx).prodMk (ContinuousLinearMap.snd ℝ E P).hasStrictFDerivAt
  have hD (x : E × P) : (D x).det = ((Df x).comp (ContinuousLinearMap.inl ℝ E P)).det :=
    det_of_snd_eq (D x).toLinearMap (fun _ ↦ rfl)
  have hReg (x : E × P) (hx : x ∈ s) : (D x).det ≠ 0 := (hD x).trans_ne (hd x hx)
  have hEq (y : E × P) :
      (∑' x : {x : E × P | x ∈ s ∧ H x = y}, g x) =
        ∑' x : {x : E | (x,y.2) ∈ s ∧ f (x,y.2) = y.1}, g (x,y.2) := by
    let fromSlice (z : {x : E | (x,y.2) ∈ s ∧ f (x,y.2) = y.1}) :
        {x : E × P | x ∈ s ∧ H x = y} :=
      ⟨(z,y.2),z.property.1,Prod.ext z.property.2 rfl⟩
    have hinj : Function.Injective fromSlice :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun u : {x : E × P | x ∈ s ∧ H x = y} ↦ u.val.1) h)
    have hsurj : Function.Surjective fromSlice := by
      rintro ⟨⟨x,b⟩,hx,hxy⟩
      have hb : b = y.2 := congrArg Prod.snd hxy
      subst b
      exact ⟨⟨x,hx,congrArg Prod.fst hxy⟩,rfl⟩
    let e := Equiv.ofBijective fromSlice ⟨hinj,hsurj⟩
    exact (e.tsum_eq (fun x ↦ g x)).symm
  obtain ⟨hm,he⟩ := regular_fiber_area μ hs hH hReg g hg
  simp_rw [hEq,hD] at hm he
  exact ⟨hm,he⟩

end NHBandPoisson
