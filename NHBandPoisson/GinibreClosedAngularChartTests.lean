module

public import NHBandPoisson.GinibreClosedAngularComplexChangeOfVariables
public import Mathlib.Topology.Piecewise

/-! A chart weight supported in the interiors of the source and target
images extends by zero to a continuous test on each closed fiber. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

private theorem ginibre_exists_continuous_chart_extension
    {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace F] [Zero F] {s : Set X} (hs : IsCompact s)
    {e : X → Y} (he : ContinuousOn e s) (hInj : InjOn e s)
    {f : X → F} (hf : ContinuousOn f s)
    (hInterior : ∀ x∈s, f x≠0 → e x∈interior (e '' s)) :
    ∃ g : Y → F, Continuous g ∧ g.support⊆e '' s ∧ ∀ x∈s, g (e x)=f x := by
  classical
  let A := e '' s
  let e₀ := Equiv.Set.imageOfInjOn e s hInj
  have he₀ : Continuous e₀ := (continuousOn_iff_continuous_domRestrict.mp he).subtype_mk
    (fun x ↦ mem_image_of_mem e x.property)
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let E := he₀.homeoOfEquivCompactToT2
  let F₀ (y : A) := f (E.symm y).val
  have hF₀ : Continuous F₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp E.symm.continuous
  let g (y : Y) := if hy : y∈A then F₀ ⟨y,hy⟩ else 0
  have hOn (x : X) (hx : x∈s) : g (e x)=f x := by
    have hy : e x∈A := ⟨x,hx,rfl⟩
    have heq : (⟨e x,hy⟩ : A)=E ⟨x,hx⟩ := rfl
    change (if hh : e x∈A then F₀ ⟨e x,hh⟩ else 0)=f x
    rw [dite_eq_left hy]
    dsimp only [F₀]
    rw [heq,E.symm_apply_apply]
  have hSupp : g.support⊆A := by
    intro y hy
    by_contra hn
    exact hy (dite_eq_right hn)
  have hSupp' : g.support⊆interior A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hSupp hy
    exact hInterior x hx (hOn x hx ▸ hy)
  have hA : IsClosed A := (hs.image_of_continuousOn he).isClosed
  have hGOn : ContinuousOn g A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply hF₀.congr
    intro y
    change F₀ y=(if hy : y.val∈A then F₀ ⟨y.val,hy⟩ else 0)
    rw [dite_eq_left y.property]
  have hGOff : ContinuousOn g (interior A)ᶜ := by
    exact continuousOn_const.congr (fun y hy ↦ Function.support_subset_iff'.mp hSupp' y hy)
  have hg : Continuous g := by
    rw [← continuousOn_univ]
    have hu : A ∪ (interior A)ᶜ = univ :=
      eq_univ_of_forall fun y ↦ by
        by_cases hy : y∈interior A
        · exact Or.inl (interior_subset hy)
        · exact Or.inr hy
    rw [← hu]
    exact hGOn.union_of_isClosed hGOff hA isOpen_interior.isClosed_compl
  exact ⟨g,hg,hSupp,hOn⟩

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 3000000 in
theorem exists_ginibreClosedAngularChartTests (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
      let J := ginibreCyclicHaarJacobian (k:=k) prev β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) δ
      ∀ s : Set (Fin (l+1) × (Fin k × Fin k) → ℝ), IsCompact s → s⊆S →
      ContinuousOn T s → ContinuousOn J s → (∀ x∈s, 0<J x) →
      InjOn E s → InjOn (E ∘ T) s →
      ∀ f : (Fin (l+1) × (Fin k × Fin k) → ℝ) → ℂ, ContinuousOn f s →
      (∀ x∈s, f x≠0 → E x∈interior (E '' s) ∧ E (T x)∈interior (E '' (T '' s))) →
      ∃ F G : (Fin (l+1) → G[k]) → ℂ, Continuous F ∧ Continuous G ∧
        F.support⊆E '' s ∧ G.support⊆E '' (T '' s) ∧
        (∀ x∈s, F (E x)=f x ∧ G (E (T x))=f x/(J x:ℂ)) ∧
        (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
        ∫ x : Fin l → G[k], G (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k]) := by
  obtain ⟨δ,hδ,hCov⟩ := exists_ginibreClosedAngularComplexChangeOfVariables k hk hq₀ hq₁
  refine ⟨δ,hδ,?_⟩
  intro l q hq prev β₀ β₁ T J E S s hs hSub hT hJ hPos hE hET f hf hInterior
  have hCE : Continuous E := continuous_ginibreProductExponential
  obtain ⟨F,hF,hSF,hFOn⟩ := ginibre_exists_continuous_chart_extension hs hCE.continuousOn hE hf
    (fun x hx hn ↦ (hInterior x hx hn).1)
  let g x := f x/(J x:ℂ)
  have hg : ContinuousOn g s :=
    hf.div (Complex.continuous_ofReal.comp_continuousOn hJ)
      (fun x hx ↦ Complex.ofReal_ne_zero.mpr (hPos x hx).ne')
  have he : (E ∘ T) '' s=E '' (T '' s) := (Set.image_image E T s).symm
  have hIn (x : Fin (l+1) × (Fin k × Fin k) → ℝ) (hx : x∈s) (hn : g x≠0) :
      (E ∘ T) x∈interior ((E ∘ T) '' s) := by
    rw [he]
    exact (hInterior x hx (fun h ↦ hn (by simp [g,h]))).2
  obtain ⟨G,hG,hSG,hGOn⟩ := ginibre_exists_continuous_chart_extension hs
    (hCE.comp_continuousOn hT) hET hg hIn
  rw [he] at hSG
  refine ⟨F,G,hF,hG,hSF,hSG,fun x hx ↦ ⟨hFOn x hx,hGOn x hx⟩,?_⟩
  apply hCov l q hq s hs.isClosed.measurableSet hSub (fun x hx ↦ (hPos x hx).le) F G hF hG hSF hSG
  intro x hx
  rw [hFOn x hx,show G (E (T x))=g x from hGOn x hx]
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hPos x hx).ne')).symm

end NHBandPoisson
