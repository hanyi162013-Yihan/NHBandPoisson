module

public import NHBandPoisson.CrossoverCompactFreeHeatPhasePrefixError
public import NHBandPoisson.CrossoverCompactCubicPrefixScaleLimit

/-! For independent compact heat steps the expected phase error
after discarding a fixed arc is bounded by the square root of the
limiting time in that arc. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 21000000 in
theorem exists_eventually_integral_abs_crossoverCompactFreeHeatPhasePrefix_le
    (k : ℕ) (hk : 0<k) {T δ s qMax H : ℝ}
    (hδ : 0<δ) (hs : 0<s) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) (hH : 0≤H)
    (q : ℕ→ℝ) (hBulk : ∀ᶠ n in atTop,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hT : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T))
    (W : ℕ→ℝ) (hW : ∀ n,0≤W n) (hWt : ∀ᶠ n in atTop,W n*t n≤H) :
    let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n := Measure.pi (fun _ : Fin (L n) ↦ η n)
    ∃ (ζ : G[k]→M[k]) (ε C : ℝ),
      0<ε ∧ ε≤δ ∧ 0<C ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      ∀ θ : ℝ,1/3<θ → θ<1 →
        ∀ (m : ℕ→ℕ) (hm : ∀ n,m n≤L n), Tendsto (fun n ↦ (m n:ℝ)/(L n:ℝ)) atTop (𝓝 θ) →
        ∀ a>0,
        let p n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
        let p₀ n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x ∘ Fin.castLE (hm n))
        ∀ᶠ n in atTop,(∫ x,|p n x-p₀ n x| ∂ν n)≤C*Real.sqrt ((1-θ)*T)+a := by
  intro η ν
  obtain ⟨ζ,ε,C,r,hε,hε',hC,hr₀,hr,hζ,hOdd,hHerm,hExp,hZero,hSize,hBound⟩ :=
    exists_integral_abs_crossoverCompactFreeHeatPhasePrefix_le k hk hδ hs hqMax₀ hqMax₁ hH
  refine ⟨ζ,ε,C,hε,hε',hC,hζ,hOdd,hHerm,hExp,hZero,hSize,?_⟩
  intro θ hθ₀ hθ₁ m hm hθ a ha p p₀
  have hB := (tendsto_crossoverCompactCubicPrefixErrorEnvelope L m hL hm t hT hθ hr₀ hr).const_mul C
  have hGeom := eventually_crossoverCompactCubicPrefix_geometry L m hL hm hθ₀ hθ₁ hθ
  have hSmall : ∀ᶠ n in atTop,t n≤1 := (ht₀.eventually_lt_const zero_lt_one).mono fun _ h ↦ h.le
  filter_upwards [hGeom,hWt,hSmall,hBulk,hB.eventually_lt_const (lt_add_of_pos_right _ ha)]
    with n hn hWn htn hqn hNear
  let N := crossoverCompactCubicTruncationRange (L n)
  have h := hBound (ht n) htn (hW n) hWn (L n) (m n) N hn.1 hn.2.1 hn.2.2.1 (q n) hqn
  exact h.trans hNear.le

end NHBandPoisson
