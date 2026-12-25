module

public import NHBandPoisson.CrossoverCompactBridgeAdjacentVarying
public import NHBandPoisson.CrossoverCompactStandardFilterCoordinates
public import NHBandPoisson.CrossoverCompactDetQuadraticScore

/-! The fixed-rank determinant correction converges as a quadratic
adjacent score in the physical cyclic inverse coordinates. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem exists_tendsto_measureReal_crossoverCompactBridge_detQuadratic
    (k : ℕ) (hk : 0<k) {δ s T qMax q₀ : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (hqMax₁ : qMax<1)
    (l : ℕ→ℕ) (t q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax) (hq₀ : q₀∈Icc (0:ℝ) qMax) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
      let a₀ := ginibreAngularIncrementWeight q₀
      let b₀ := 1-a₀
      let d := -a₀/b₀
      let r := Real.sqrt ((b₀⁻¹)^2/(1-d^2))
      let c := T*(∫ x,crossoverCompactStandardizedDetQuadratic
        (r • x.2,b₀⁻¹ • x.1+(d*r) • x.2) ∂γ.prod γ)
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let Z n (x : Fin (l n+1)→G[k]) :=
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        crossoverCompactLogDetQuadratic p
          (ginibreCyclicLinearFilterInverse p a (1-a) (l n+1) (ζ ∘ x))
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x-c| }) atTop (𝓝 0) := by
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
  have hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(t n)^2) atTop (𝓝 0) := by
    simpa only [pow_two,mul_assoc,mul_zero] using hTime.mul ht₀
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hAdjacent⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_adjacentVaryingScore
      k hk hδ hs hT l t t ht ht₀ hTime hl hTime hSmall a b ha hb
      (Eventually.of_forall hβ) hβ₀ hα₀
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro γ _ _ d r c ν Z e he
  let p (n : ℕ) : Fin (l n+1) ≃ Fin (l n+1) := (finRotate (l n+1)).symm
  let y n := crossoverCompactStandardizedLog ζ (t n)
  let v n (x : Fin (l n+1)→G[k]) := ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (y n ∘ x)
  let X n (x : Fin (l n+1)→G[k]) := t n*∑ i,crossoverCompactStandardizedDetQuadratic (v n x (p n i),v n x i)
  have hZ (n : ℕ) (x : Fin (l n+1)→G[k]) : Z n x=X n x := by
    let α := ginibreAngularIncrementWeight 0
    let β := 1-α
    let P := crossoverCompactFrobeniusCoordinates k
    let w₀ := ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (ζ ∘ x)
    let S (i : Fin (l n+1)) := α • w₀ (p n i)+β • w₀ i
    have hPoint (i : Fin (l n+1)) : (-(1/3:ℝ))*ginibreHilbertSchmidtSq (S i)=
        t n*crossoverCompactStandardizedDetQuadratic (v n x (p n i),v n x i) := by
      have hRead (i : Fin (l n+1)) : w₀ i=Real.sqrt (t n) • P (v n x i) :=
        cyclicInverse_log_eq_crossoverCompactFrobeniusCoordinates
          (p n) (ht n) (a n) (b n) (l n+1) ζ hHerm x i
      change _=_
      rw [show S i=Real.sqrt (t n) • (α • P (v n x (p n i))+β • P (v n x i)) by
        dsimp only [S]; rw [hRead,hRead,smul_comm α,smul_comm β,smul_add],
        ← Complex.coe_smul,ginibreHilbertSchmidtSq_smul,Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (ht n).le,
        crossoverCompactStandardizedDetQuadratic_eq]
      simp only [Prod.fst,Prod.snd,α,β,P]
      ring
    change (-(1/3:ℝ))*(∑ i,ginibreHilbertSchmidtSq (S i))=X n x
    rw [Finset.mul_sum]
    simp only [hPoint,X,Finset.mul_sum]
  simp only [hZ]
  obtain ⟨D,hD,hGrowth,hLocal⟩ := exists_norm_crossoverCompactStandardizedDetQuadratic_bounds k
  exact hAdjacent 1 (by decide) D hD _ continuous_crossoverCompactStandardizedDetQuadratic hGrowth
    (by simpa only [pow_one] using hLocal) e he

end NHBandPoisson
