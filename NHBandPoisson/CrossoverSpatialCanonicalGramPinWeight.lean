module

public import NHBandPoisson.CrossoverSpatialCanonicalPinGauge
public import NHBandPoisson.CrossoverSpatialPhysicalPinMeasurability
public import NHBandPoisson.CrossoverSpatialMicroscopicRightProfile
public import NHBandPoisson.GinibrePhysicalGramSimplexAlignment

/-! The pin kernel and right-profile readout descend to the normalized
block Gram field and agree with the physical chart. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => FlagLowerEntry (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "A" => Matrix (J × F) F ℂ
local notation "N" => Matrix (J × F) (Fin ((k+1)*l)) ℂ
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

def crossoverSpatialCanonicalGramPinWeight (W : ℕ) (G : J → M)
    (ξ : F → ℂ) (B : M) (a : J → ℂ) (R : J → M) (Y : J → U) : ℂ :=
  let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Q := ginibreGramBlockAmplitude G
  let V := ginibreGramBlockComplement G
  let z (j : F) := (ε:ℂ)*ξ j
  let T (i : J) := (ε:ℂ) • (B-a i • (1:M))
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F × F)
  ((∏ i, (ginibreRingOrdinaryRedistributedFactor (fun j => (ε:ℂ)*(ξ j-a i)) R Y i)^(W-(k+1))) *
    (Real.exp (-(W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T):ℂ)) *
    (ginibreRingSpatialSpecialRadialFactor z T a ε Q V R Y / Δ)

set_option maxHeartbeats 5200000 in
theorem crossoverSpatialCanonicalGramPinWeight_eq_physical (W : ℕ) (x : X)
    (ξ : F → ℂ) (B : M) (a : J → ℂ) (R : J → M) (Y : J → U) :
    let G := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    crossoverSpatialCanonicalGramPinWeight W G ξ B a R Y =
      crossoverSpatialPhysicalPinWeight W x (crossoverSpatialPhysicalComplement x) ξ B a R Y := by
  intro G
  let Q := ginibreGramBlockAmplitude G
  let V := ginibreGramBlockComplement G
  let Q₀ := crossoverSpatialPhysicalAmplitudeFrame x
  let V₀ := crossoverSpatialPhysicalComplement x
  let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let z (j : F) := (ε:ℂ)*ξ j
  let T (i : J) := (ε:ℂ) • (B-a i • (1:M))
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F × F)
  obtain ⟨_,hProj,hInv,hGram⟩ := ginibreCanonicalConeFrame_aligned x
  have h₀ : V₀*V₀ᴴ+Q₀*Q₀ᴴ=1 := (crossoverSpatialPhysicalComplement_grams x).2
  have ⟨hCost,hDet⟩ := ginibreSpatialPinFactors_eq_of_site_grams Q Q₀ V V₀ hProj h₀ hInv hGram z T a ε R Y
  let h := ∏ i, (ginibreRingOrdinaryRedistributedFactor (fun j => (ε:ℂ)*(ξ j-a i)) R Y i)^(W-(k+1))
  let cost (Q : A) := Real.exp (-(W:ℝ)*ginibreSpatialMeanCost
    ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T)
  let det (Q : A) (V : N) := ginibreRingSpatialSpecialRadialFactor z T a ε Q V R Y
  change (h*(cost Q:ℂ))*(det Q V/Δ) = (h*(cost Q₀:ℂ))*(det Q₀ V₀/Δ)
  have hC : cost Q = cost Q₀ := by unfold cost; rw [hCost]
  rw [hC,show det Q V = det Q₀ V₀ from hDet]

set_option maxHeartbeats 6500000 in
theorem measurable_crossoverSpatialCanonicalGramPinWeight (W : ℕ) (ξ : F → ℂ) (a : J → ℂ) :
    Measurable (fun p : ((J → M) × M) × ((J → M) × (J → U)) ↦
      crossoverSpatialCanonicalGramPinWeight W p.1.1 ξ p.1.2 a p.2.1 p.2.2) := by
  let D := ((J → M) × M) × ((J → M) × (J → U))
  let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Q (p : D) := ginibreGramBlockAmplitude p.1.1
  let V (p : D) := ginibreGramBlockComplement p.1.1
  let T (p : D) (i : J) := (ε:ℂ) • (p.1.2-a i • (1:M))
  let z (j : F) := (ε:ℂ)*ξ j
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F × F)
  have hQ : Measurable Q := measurable_ginibreGramBlockAmplitude.comp (measurable_fst.comp measurable_fst)
  have hV : Measurable V := measurable_ginibreGramBlockComplement.comp (measurable_fst.comp measurable_fst)
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    let scale (B : M) := (ε:ℂ) • (B-a i • (1:M))
    have hSub : Continuous (fun B : M ↦ B-a i • (1:M)) := continuous_id.sub continuous_const
    have hScale : Continuous scale := hSub.const_smul (ε:ℂ)
    exact hScale.measurable.comp (measurable_snd.comp measurable_fst)
  let read (p : D) : (A × N) × ((J → M) × ((J → M) × (J → U))) := ((Q p,V p),(T p,p.2))
  have hRead : Measurable read := (hQ.prodMk hV).prodMk (hT.prodMk measurable_snd)
  let F₀ (p : (A × N) × ((J → M) × ((J → M) × (J → U)))) :=
    ginibreRingSpatialSpecialRadialFactor z p.2.1 a ε p.1.1 p.1.2 p.2.2.1 p.2.2.2
  have hF₀ : Measurable F₀ := measurable_ginibreRingSpatialSpecialRadialFactor_joint z a ε
  let special (p : D) := (F₀ ∘ read) p/Δ
  have hF : Measurable special := (hF₀.comp hRead).div_const Δ
  let readCost (p : D) : A × (J → M) := (Q p,T p)
  have hReadCost : Measurable readCost := hQ.prodMk hT
  let cost (p : A × (J → M)) :=
    ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive p.1 p.2
  have hCost : Measurable cost := measurable_ginibreSpatialMeanCost_frame_source (k:=k) (l:=l)
  let C := cost ∘ readCost
  have hC : Measurable C := hCost.comp hReadCost
  let pin (p : D) := (Real.exp (-(W:ℝ)*C p):ℂ)
  have hExp : Measurable pin :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (hC.const_mul (-(W:ℝ))))
  let ordinary (p : D) :=
    ∏ i, ginibreRingOrdinaryRedistributedFactor (fun j ↦ (ε:ℂ)*(ξ j-a i)) p.2.1 p.2.2 i ^ (W-(k+1))
  have hOrd : Measurable ordinary := by
    unfold ordinary
    apply Finset.measurable_fun_prod
    intro i _
    exact ((continuous_ginibreRingOrdinaryRedistributedFactor _ i).measurable.comp measurable_snd).pow_const _
  change Measurable (fun p : D ↦ ordinary p * pin p * special p)
  exact (hOrd.mul hExp).mul hF

def crossoverSpatialCanonicalGramRightProfile (G : J → M) (ξ : F → ℂ)
    (u : P → ℂ) (j : F) (i : J) : ℝ :=
  let e := schurFlagTriangularEigenvector ξ u j
  (l+1:ℝ)*(star e ⬝ᵥ ((G i) *ᵥ e)).re / ∑ b, ‖e b‖^2

theorem crossoverSpatialCanonicalGramRightProfile_eq_physical (x : X)
    (ξ : F → ℂ) (u : P → ℂ) (j : F) (i : J) :
    let G := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    crossoverSpatialCanonicalGramRightProfile G ξ u j i = crossoverSpatialMicroscopicRightProfile k l x ξ u j i := by
  intro G
  have h (i : J) := congrFun (ginibreFramePhysicalAmplitude_gram_eq_normalizedCone x) i
  let e := schurFlagTriangularEigenvector ξ u j
  let Q := crossoverSpatialPhysicalAmplitudeFrame x
  change (l+1:ℝ)*(star e ⬝ᵥ ((G i) *ᵥ e)).re / (∑ b, ‖e b‖^2) =
    (l+1:ℝ)*(star e ⬝ᵥ (((ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i) *ᵥ e)).re / (∑ b, ‖e b‖^2)
  rw [show (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i = G i from h i]

end NHBandPoisson
