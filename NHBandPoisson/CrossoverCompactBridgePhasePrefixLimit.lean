module

public import NHBandPoisson.CrossoverCompactBridgePhasePrefixError

/-! The expected phase error of discarding a fixed proportion of
the compact bridge is uniformly bounded by the square root of its
limiting diffusion duration. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 22000000 in
theorem exists_eventually_integral_abs_crossoverCompactBridgePhasePrefix_le
    (k : ℕ) (hk : 0<k) {T TMin TMax δ s qMax H : ℝ}
    (hMin : 0<TMin) (hMinT : TMin<T) (hTMax : T<TMax) (hδ : 0<δ) (hs : 0<s)
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) (hH : 0≤H)
    (q : ℕ→ℝ) (hBulk : ∀ᶠ n in atTop,q n∈Icc (0:ℝ) qMax)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hT : Tendsto (fun n ↦ (l n+2:ℝ)*t n) atTop (𝓝 T))
    (W : ℕ→ℝ) (hW : ∀ n,0≤W n) (hWt : ∀ᶠ n in atTop,W n*t n≤H) :
    let L n := 1+l n+1
    let ν n := ginibreSpectralHeatBridge k (t n) (1+l n)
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
  intro L ν
  obtain ⟨ζ,ε,C,r,hε,hε',hC,hr₀,hr,hζ,hOdd,hHerm,hExp,hZero,hSize,hBound⟩ :=
    exists_integral_abs_crossoverCompactBridgePhasePrefix_le k hk hMin (hMinT.trans hTMax).le
      hδ hs hqMax₀ hqMax₁ hH
  refine ⟨ζ,ε,C,hε,hε',hC,hζ,hOdd,hHerm,hExp,hZero,hSize,?_⟩
  intro θ hθ₀ hθ₁ m hm hθ a ha p p₀
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [hl.eventually_ge_atTop j] with n hn
    dsimp only [L]
    omega
  have hTime : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T) := by
    refine hT.congr fun n ↦ ?_
    dsimp only [L]
    push_cast
    ring
  have hB := (tendsto_crossoverCompactCubicPrefixErrorEnvelope L m hL hm t hTime hθ hr₀ hr).const_mul C
  have hGeom := eventually_crossoverCompactCubicPrefix_geometry L m hL hm hθ₀ hθ₁ hθ
  have hSmall : ∀ᶠ n in atTop,t n≤1 := (ht₀.eventually_lt_const zero_lt_one).mono fun _ h ↦ h.le
  filter_upwards [hGeom,hWt,hSmall,hBulk,hT.eventually (Ioi_mem_nhds hMinT),hT.eventually_lt_const hTMax,
    hB.eventually_lt_const (lt_add_of_pos_right _ ha)] with n hn hWn htn hqn hl₁ hu₁ hNear
  let N := crossoverCompactCubicTruncationRange (L n)
  have h := hBound (ht n) htn (hW n) hWn (l n) (m n) N hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    hl₁.le hu₁.le (q n) hqn
  exact h.trans hNear.le

end NHBandPoisson
