module

public import NHBandPoisson.CrossoverBulkAngularDecodedClosure
public import NHBandPoisson.CrossoverBulkAngularDecodedFourthEnergy
public import NHBandPoisson.CrossoverBulkAngularLeftLag

/-! A single heat chart supplies the nonlinear decoder, its fourth
moments, closure, and the quadratic limits of the linear reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

set_option maxHeartbeats 10000000 in
theorem exists_crossoverBulkAngularDecodedReference
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ n,0≤q n ∧ q n≤1-δ)
    {T e s : ℝ} (hT : 0<T) (he : 0<e) (hs : 0<s)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) :
    ∃ (ε : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (b C B : ℝ),
      0<ε ∧ ε≤e ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧ 0≤b ∧ b<1 ∧ 0≤C ∧ 0≤B ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ p : ℕ,0<p → ∃ D>0,∀ v : ℝ,0<v → v≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
        MemLp ζ (p:ℝ≥0∞) η ∧ eLpNorm ζ (p:ℝ≥0∞) η≤ENNReal.ofReal (D*Real.sqrt v)) ∧
      (∀ n x,let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer (finRotate (l n+1)).symm a (1-a) (Z n x)=
          ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      (∀ n x,let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicIncrementTransfer (finRotate (l n+1)).symm a (1-a) (ginibreCyclicCoordinateMatrix (Z n x))=
          ζ ∘ x) ∧
      (∀ n x i,‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤
        C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖) i) ∧
      (∀ n x i,‖ginibreCyclicCoordinateMatrix (Z n x) i-crossoverBulkAngularFilteredLog (q n) ζ x i‖≤
        C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖^2) i) ∧
      let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let Y (n : ℕ) (j : J[l n]) (x : J[l n]→G) :=
        crossoverBulkCompactTraceLag (crossoverBulkAngularFilteredLog (q n) ζ x) j
      Tendsto (fun n ↦ (ν n).real {x |
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n x))≠1}) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,∀ j,Integrable (Y n j) (ν n) ∧ (∫ x,‖Y n j x‖ ∂ν n)≤B) ∧
      ∀ d : ℤ,Tendsto (fun n ↦ ∫ x,‖Y n (Int.cast d) x-
        (((2*(1-q₀)/3)*(T*(k+1:ℝ)^2)*
          (crossoverScalarARParameter q₀^d.natAbs*crossoverScalarInfiniteVariance q₀):ℝ):ℂ)‖ ∂ν n)
        atTop (𝓝 0) := by
  let qMax := 1-δ
  have hqMax₀ : 0≤qMax := by unfold qMax; linarith
  have hqMax₁ : qMax<1 := by unfold qMax; linarith
  obtain ⟨r,s₀,b,C,_,_,hs₀,hb,hb',hC,hInv⟩ :=
    exists_ginibreCyclicChartInverseMap (k+1) (Nat.succ_pos k) hqMax₀ hqMax₁ zero_lt_one
  obtain ⟨ε,ζ,B,hε,hεe,hζ,hB,hOdd,hHerm,hExp,hZero,hNorm,hMom,hLag⟩ :=
    exists_tendsto_integral_norm_crossoverBulkAngularHeatTraceLag_with_moments (k:=k)
      hδ hδ₁ h₀ h₀' q hq (.of_forall hBulk) he (lt_min hs hs₀) hT l hl t ht ht₀ hTime
  choose Z₀ hZ₀ hZData using fun n ↦ hInv (l n) (q n) (hBulk n)
  let U n : Set (J[l n]→M) := {w | ∀ j,(w j).IsHermitian ∧ ‖w j‖≤s₀}
  let z n (x : J[l n]→G) : U n := ⟨ζ ∘ x,fun i ↦ ⟨hHerm _,(hNorm _).trans (min_le_right _ _)⟩⟩
  let Z n (x : J[l n]→G) := Z₀ n (z n x)
  have hZ (n : ℕ) : Measurable (Z n) := by
    let : OpensMeasurableSpace (J[l n]→M) :=
      inferInstanceAs (OpensMeasurableSpace (J[l n]→Fin (k+1)→Fin (k+1)→ℂ))
    let : OpensMeasurableSpace (U n) := Subtype.opensMeasurableSpace _
    exact (hZ₀ n).measurable.comp (Measurable.subtype_mk (measurable_pi_iff.mpr
      fun i ↦ hζ.comp (measurable_pi_apply i)))
  have hTr (n : ℕ) (x : J[l n]→G) :
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer (finRotate (l n+1)).symm a (1-a) (Z n x)=
        ginibreCyclicCoordinateEncode (ζ ∘ x) := (hZData n (z n x)).2.1
  have hTr' (n : ℕ) (x : J[l n]→G) :
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicIncrementTransfer (finRotate (l n+1)).symm a (1-a)
        (ginibreCyclicCoordinateMatrix (Z n x))=ζ ∘ x := (hZData n (z n x)).2.2.2.1
  have hMem (n : ℕ) (x : J[l n]→G) (i : J[l n]) :
      ‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤
        C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖) i :=
    (hZData n (z n x)).2.2.2.2.1 i
  have hDiff (n : ℕ) (x : J[l n]→G) (i : J[l n]) :
      ‖ginibreCyclicCoordinateMatrix (Z n x) i-crossoverBulkAngularFilteredLog (q n) ζ x i‖≤
        C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖^2) i :=
    (hZData n (z n x)).2.2.2.2.2 i
  obtain ⟨D,hD,hMom₄₀⟩ := hMom 40 (by decide)
  have hClosed := tendsto_measureReal_crossoverBulkAngularDecoded_notClosed (k:=k) hT hqMax₀ hqMax₁ hb.le hb'
    hC.le hε q (.of_forall hBulk) l t ht ht₀ hTime hl ζ hHerm (fun u hu ↦ (hExp u hu).2)
    hD.le hMom₄₀ Z (.of_forall hTr) (.of_forall hMem)
  exact ⟨ε,ζ,Z,b,C,B,hε,hεe,hζ,hZ,hb.le,hb',hC.le,hB,hOdd,hHerm,hExp,hZero,
    fun u ↦ (hNorm u).trans (min_le_left _ _),hMom,hTr,hTr',hMem,hDiff,hClosed,hLag⟩

end NHBandPoisson
