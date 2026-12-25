module

public import NHBandPoisson.CrossoverSpatialPinNormRegularSections
public import NHBandPoisson.CrossoverCenterRetainedReferenceTails
public import NHBandPoisson.CrossoverCenterRetainedChartDefect

/-! The ordinary chart and radial restrictions discard vanishing
absolute mass of the actual microscopic pin. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × (J[l]→G[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Ω[" k "," l "]" => X[k,l]×(I[k]×C[k,l])

theorem ae_crossoverSpatialFullRadialAngularMeasure_radial_posDef (k l W : ℕ) :
    ∀ᵐ p ∂crossoverSpatialFullRadialAngularMeasure k l W,
      ∀ i,(crossoverSpatialRadialRead k l p.1 i).PosDef := by
  let S := crossoverSpatialRadialProductCone (k+1) (l+1)
  let μ := ((volume : Measure (J[l]→HermitianMatrixCoordinates (k+1))).restrict S).withDensity
    (crossoverSpatialRadialGaussianWeight k l W)
  let ν := (crossoverCompactAngularTangentVolume k l (W-(k+1)))⁻¹ •
    (Measure.pi fun _ : J[l] ↦ complexUnitaryHaar F[k])
  let : SFinite μ := by unfold μ S; infer_instance
  let : SFinite ν := by unfold ν; infer_instance
  have hS := ae_restrict_mem (μ:=volume) (measurableSet_crossoverSpatialRadialProductCone (k+1) (l+1))
  have hRad : ∀ᵐ x ∂μ, x∈S := (withDensity_absolutelyContinuous _ _).ae_le hS
  exact Measure.ae_smul_measure
    ((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae
      (hRad.mono fun _ hx i ↦ posDef_of_mem_crossoverSpatialRadialProductCone hx i)) _

def crossoverCenterRetainedPinChart (k l : ℕ) (β r R b : ℝ) : Set Ω[k,l] :=
  ginibreFrameClippingBox β ×ˢ ((univ : Set I[k]) ×ˢ
    (((fun p : C[k,l] ↦ crossoverSpatialRadialRead k l p.1) ⁻¹' crossoverCenterRetainedWishartDomain k l r) ∩
      ((ginibreCyclicHeightIncrements ∘ (Prod.snd : C[k,l]→J[l]→G[k])) ⁻¹'
        crossoverCenterPhysicalAngularChart k l R b)))

set_option maxHeartbeats 9800000 in
theorem tendsto_crossoverCenterPinNormMeasure_offChart (k : ℕ)
    {D₀ τ β r R b : ℝ} (hD₀ : 0≤D₀) (hτ : 0<τ)
    (hβ : 0<β) (hr : 0<r) (hR : 0<R) (hb : 0<b)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n,0<W n) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (ξ : ℕ→F[k]→ℂ) (hHS : ∀ᶠ n in atTop,ginibreHilbertSchmidtSq (diagonal (ξ n))≤D₀)
    (hChart : ∀ᶠ n in atTop,MeasurableSet (crossoverCenterPhysicalAngularChart k (l n) R b)) :
    Tendsto (fun n ↦ crossoverSpatialPinNormMeasure k (l n) (W n) (ξ n) 0
      (crossoverCenterRetainedPinChart k (l n) β r R b)ᶜ) atTop (𝓝 0) := by
  let a (n : ℕ) : J[l n]→ℂ := 0
  let ε n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
  let z (n : ℕ) (j : F[k]) := (ε n:ℂ)*ξ n j
  let D (n : ℕ) := diagonal (ξ n)
  let U (n : ℕ) (x : X[k,l n]) := crossoverSpatialPhysicalComplement x
  have hScale : ∀ᶠ n in atTop,diagonal (z n)=(ε n:ℂ) • D n ∧
    (W n:ℝ)*(l n+1:ℝ)*(ε n)^2=1 ∧ (∀ i,‖a n i‖≤0) ∧
    (∀ i,ginibreHilbertSchmidtSq (D n-a n i • (1:M[k]))≤D₀) := by
    filter_upwards [hHS] with n hn
    refine ⟨?_,?_,?_⟩
    · ext i j
      by_cases hij : i=j
      · subst j; simp [D,z,Matrix.smul_apply,smul_eq_mul]
      · simp [D,Matrix.diagonal_apply_ne _ hij,Matrix.smul_apply,smul_eq_mul]
    · have hWide : 0<(l n+1:ℝ)*W n := mul_pos (by positivity) (Nat.cast_pos.mpr (hWpos n))
      unfold ε
      rw [inv_pow,Real.sq_sqrt hWide.le,mul_comm (W n:ℝ),mul_inv_cancel₀ hWide.ne']
    · simpa only [D,a,Pi.zero_apply,norm_zero,le_refl,zero_smul,sub_zero,forall_const,true_and] using hn
  have hExcept := tendsto_crossoverCenterRetainedChart_exceptionMass_zero k (A₀:=0)
    hD₀ hτ hβ hr hR hb l W hl hW hWpos hRatio z D a ε hScale U
    (.of_forall fun _ x ↦ crossoverSpatialPhysicalComplement_grams x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExcept
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hChart] with n hA
  let ν := crossoverSpatialPinNormMeasure k (l n) (W n) (ξ n) 0
  let B := (ginibreFrameClippingBox β : Set X[k,l n])
  let A := crossoverCenterRetainedRadialAngularDomain k (l n) r R b
  let B₁ := Bᶜ×ˢ((univ : Set I[k])×ˢ(univ : Set C[k,l n]))
  let B₂ := B×ˢ((univ : Set I[k])×ˢAᶜ)
  have hB := measurableSet_ginibreFrameClippingBox (k:=k) (n:=l n) β
  have hA' : MeasurableSet A := by
    have hm : Measurable (fun p : C[k,l n] ↦ (crossoverSpatialRadialRead k (l n) p.1,p.2)) :=
      ((continuous_crossoverSpatialRadialRead k (l n)).measurable.comp measurable_fst).prodMk measurable_snd
    have he : A = (fun p : C[k,l n] ↦ (crossoverSpatialRadialRead k (l n) p.1,p.2)) ⁻¹'
        (ginibreScalarWishartTube r ×ˢ
          (ginibreCyclicHeightIncrements ⁻¹' crossoverCenterPhysicalAngularChart k (l n) R b)) := rfl
    rw [he]
    exact ((measurableSet_ginibreScalarWishartTube r).prod
      (hA.preimage measurable_ginibreCyclicHeightIncrements)).preimage hm
  let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
  let Q := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let m := crossoverSpatialFullRadialAngularMeasure k (l n) (W n)
  let : SFinite η := by unfold η; infer_instance
  let : SFinite m := by unfold m; infer_instance
  let : SFinite (η.prod m) := Measure.prod.instSFinite
  have hPull : QuasiMeasurePreserving (fun p : Ω[k,l n] ↦ p.2.2)
      (crossoverSpatialPinProductMeasure k (l n) (W n)) m :=
    (Measure.quasiMeasurePreserving_snd (μ:=η) (ν:=m)).comp
      (Measure.quasiMeasurePreserving_snd (μ:=Q) (ν:=η.prod m))
  have hCone : ∀ᵐ v ∂ν,∀ i,(crossoverSpatialRadialRead k (l n) v.2.2.1 i).PosDef :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (hPull.ae (ae_crossoverSpatialFullRadialAngularMeasure_radial_posDef k (l n) (W n)))
  have hInclusion : (crossoverCenterRetainedPinChart k (l n) β r R b)ᶜ ≤ᵐ[ν] B₁∪B₂ := by
    filter_upwards [hCone] with v hv vBad
    by_cases hvB : v.1∈B
    · refine Or.inr ⟨hvB,mem_univ _,?_⟩
      intro hvA
      exact vBad ⟨hvB,mem_univ _,⟨(fun i ↦ ⟨hv i,hvA.1 i⟩),hvA.2⟩⟩
    · exact Or.inl ⟨hvB,mem_univ _,mem_univ _⟩
  have hUnion := (measure_mono_ae hInclusion).trans (measure_union_le B₁ B₂)
  refine hUnion.trans_eq ?_
  unfold B₁ B₂ ν
  rw [crossoverSpatialPinNormMeasure_apply_radialAngular _ _ _ (hWpos n) _ _ _ _ hB.compl MeasurableSet.univ,
    crossoverSpatialPinNormMeasure_apply_radialAngular _ _ _ (hWpos n) _ _ _ _ hB hA'.compl]
  simp_rw [crossoverSpatialPhysicalStrictPinMassOn_univ]
  rfl

end NHBandPoisson
