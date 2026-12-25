module

public import NHBandPoisson.CrossoverCompactBridgeVaryingVariation
public import NHBandPoisson.CrossoverCompactVariationScaling
public import NHBandPoisson.CrossoverCompactBridgeAdjacentVarying
public import NHBandPoisson.CrossoverProbabilityEnergyTransfer

/-! The physical quartic inverse term in the angular action tends to
zero in probability at critical width, including varying bulk parameters. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 8500000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_physicalVariation
    (k : ℕ) (hk : 0<k) {δ s T S qMax q₀ : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (hqMax₁ : qMax<1)
    (l : ℕ→ℕ) (t W q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax) (hq₀ : q₀∈Icc (0:ℝ) qMax) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (F : ℂ→L[ℝ]ℝ),
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let Z n (x : Fin (l n+1)→G[k]) :=
        let p : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        let Ψ := ginibreCyclicLinearFilterInverse p a (1-a) (l n+1)
        let Y := Ψ (ζ ∘ x)
        let Q := Ψ (crossoverCompactFilteredCommutator p a (1-a) Y)
        W n*∑ i,F (crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i)))
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x| }) atTop (𝓝 0) := by
  let w n := W n*(t n)^2
  let a n := ginibreAngularIncrementWeight (q n)
  let b n := 1-a n
  let a₀ := ginibreAngularIncrementWeight q₀
  let b₀ := 1-a₀
  have ha : Tendsto a atTop (𝓝 a₀) :=
    tendsto_ginibreAngularIncrementWeight_of_bulk (hq₀.2.trans_lt hqMax₁) q hq
  have hb : Tendsto b atTop (𝓝 b₀) := ha.const_sub 1
  have hβ (n : ℕ) : 1/2≤b n :=
    (ginibreAngularIncrementWeight_contracts (q n) (hRange n).1 ((hRange n).2.trans_lt hqMax₁)).1
  obtain ⟨hβ₀,hα₀⟩ := ginibreAngularIncrementWeight_contracts q₀ hq₀.1 (hq₀.2.trans_lt hqMax₁)
  have hScale : Tendsto (fun n ↦ (l n+1:ℝ)*w n) atTop (𝓝 (T*S)) := by
    convert hTime.mul hWidth using 1
    funext n
    dsimp only [w]
    ring
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [w,pow_two,← mul_assoc,mul_zero] using hWidth.mul ht₀
  have hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(w n)^2) atTop (𝓝 0) := by
    simpa only [pow_two,mul_assoc,mul_zero] using hScale.mul hw
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hVar⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_varyingVariation
      k hk hδ hs hT l t w ht ht₀ hTime hl hScale hSmall
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro F ν Z e he
  let p n : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
  let z n := crossoverCompactFrobeniusCoordinates k ∘ crossoverCompactStandardizedLog ζ (t n)
  let Y n (x : Fin (l n+1)→G[k]) :=
    w n*∑ i,F (crossoverCompactNestedVariation (p n) (a n) (b n) (l n+1) (z n ∘ x) i)
  have hY (d : ℝ) (hd : 0<d) :
      Tendsto (fun n ↦ (ν n).real {x | d < |Y n x-(0:ℝ)| }) atTop (𝓝 0) := by
    simpa only [sub_zero,Y] using
      hVar a b ha hb (Eventually.of_forall hβ) hβ₀ hα₀ F d hd
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  have h := tendsto_measureReal_abs_mul_of_const_tendsto ν Y (fun n ↦ a n*b n) (ha.mul hb) hY he
  have hZ (n : ℕ) (x : Fin (l n+1)→G[k]) : Z n x=(a n*b n)*Y n x := by
    let Ψ := ginibreCyclicLinearFilterInverse (E:=M[k]) (p n) (a n) (b n) (l n+1)
    let U := Ψ (ζ ∘ x)
    let Q := Ψ (crossoverCompactFilteredCommutator (p n) (a n) (b n) U)
    change W n*(∑ i,F (crossoverAngularMixedCubicVariation (U (p n i)) (U i) (-(Q (p n i))) (-(Q i))))=_
    have hRead (i : Fin (l n+1)) :
        crossoverAngularMixedCubicVariation (U (p n i)) (U i) (-(Q (p n i))) (-(Q i))=
          (a n*b n*(t n)^2) • crossoverCompactNestedVariation (p n) (a n) (b n) (l n+1) (z n ∘ x) i :=
      crossoverCompactNestedVariation_physical (ht n) (p n) (a n) (b n) (l n+1) ζ hHerm x i
    simp_rw [hRead,map_smul,smul_eq_mul,← Finset.mul_sum]
    dsimp only [Y,w]
    ring
  simpa only [mul_zero,sub_zero,← hZ] using h

end NHBandPoisson
