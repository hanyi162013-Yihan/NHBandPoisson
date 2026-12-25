module

public import NHBandPoisson.CrossoverCompactWickGaussianGrid

/-! On every fixed finite grid, the scaled compact cubic decouples
from the actual free unitary heat walk. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

set_option maxHeartbeats 26000000 in
theorem exists_tendsto_integral_crossoverCompactFreeHeatCubicGrid_sub_zero (k : ℕ) (hk : 0<k) {r : ℕ}
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (hv₀ : v 0=0) (hv₁ : v (Fin.last r)=1)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let G := ComplexUnitary (Fin k)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n := Measure.pi (fun _ : Fin (L n) ↦ η n)
    ∃ (ζ : G→M[k]) (εLog : ℝ),
      0<εLog ∧ εLog≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<εLog → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,εLog≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,ginibreMatrixOperatorNorm (ζ u)≤s) ∧
      ∀ (ξ : ℝ) (g : C(Fin (r+1)→G,ℂ)),
        let F n (x : Fin (L n)→G) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
        let c n (x : Fin (L n)→G) := Complex.exp (Complex.I*(↑(ξ*F n x):ℂ))
        Tendsto (fun n ↦
          (∫ x,c n x*g (crossoverCompactFreeHeatGrid v x) ∂ν n)-
          (∫ x,c n x ∂ν n)*(∫ x,g (crossoverCompactFreeHeatGrid v x) ∂ν n)) atTop (𝓝 0) := by
  intro G η ν
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let : MetricSpace G := MetricSpace.induced (fun u : G ↦ (u.val : M[k]))
    Subtype.val_injective Matrix.instL2OpNormedAddCommGroup.toMetricSpace
  refine exists_tendsto_integral_crossoverCompactFreeHeatCubicReadout_sub_zero k hk hδ hδ' q hBulk
    t ht hT L hL W hW hScale hRatio
    (fun _ ↦ crossoverCompactFreeHeatGrid v) (fun _ ↦ measurable_crossoverCompactFreeHeatGrid v) ?_ ?_
    δLog s hLog hs
  · intro n x y e he h
    apply (dist_pi_lt_iff he).mpr
    intro i
    let a := crossoverBlockGridIndex (L n) 1 (v i)*1
    have ha : a≤L n := mul_crossoverBlockGridIndex_le _ _ _
    let j : Fin (L n+1) := ⟨a,Nat.lt_succ_of_le ha⟩
    have hh := h j
    change ginibreUnitaryChordalLength
      ((ginibreOrderedFinProduct (x ∘ Fin.castLE ha))⁻¹*ginibreOrderedFinProduct (y ∘ Fin.castLE ha))<e at hh
    rw [ginibreUnitaryChordalLength_inv_mul] at hh
    change dist (ginibreGroupIntervalProduct x 0 a).val (ginibreGroupIntervalProduct y 0 a).val<e
    rw [ginibreGroupIntervalProduct_prefix x ha,ginibreGroupIntervalProduct_prefix y ha,dist_comm,dist_eq_norm]
    exact (l2_norm_le_sqrt_ginibreHilbertSchmidtSq _).trans_lt hh
  · intro A hA b b₀ hb g
    exact tendsto_integral_crossoverCompactWickScaledGrid_sub_zero (crossoverCompactHermitianBasis k)
      hδ hδ' h₀ h₀' q hq hBulk v hv hv₀ hv₁ L hL t ht hT A hA b hb g

end NHBandPoisson
