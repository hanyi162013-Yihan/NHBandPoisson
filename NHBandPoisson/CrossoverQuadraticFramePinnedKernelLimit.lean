module

public import NHBandPoisson.CrossoverQuadraticProposalPinnedLimit
public import NHBandPoisson.CrossoverQuadraticFrameAllRankLimit

/-! The finite positive quadratic frame limit obeys the pinned
Gaussian recursion itself. The mass of the preceding rank and the
last row's relative return density both remain in the formula. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => X[k]×C(unitInterval,ℝ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "B" => C(unitInterval,ℝ)

set_option maxHeartbeats 16500000 in
theorem exists_limit_crossoverQuadraticFramePathMeasure_succ_with_pinned_density
    (k : ℕ) (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ j n,ginibreFrameQuadraticTangentMeasure j (l n) (q n) (W n) univ<⊤)
    {A₀ : FiniteMeasure X[k+1]} (hA₀ : A₀≠0)
    (hA : Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin k n))
      atTop (𝓝 A₀)) :
    let j := k+1
    let t := 3*(τ/2)/(2*(1-q₀))
    let A (x : Z[j]) := t • crossoverBrownianShearIntegratedGram j
      (fun u ↦ crossoverTriangularShearWeight j (x,u))
    let P₀ := A₀.normalize.prod ((crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))).map (fun b : B ↦ (1/2:ℝ) • b))
    ∃ (F : Z[j]→ProbabilityMeasure V[j]) (A₁ : FiniteMeasure X[k+2]),
      Continuous F ∧
      (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw j m t
        (fun u ↦ crossoverTriangularShearWeight j (x,u))) atTop (𝓝 (F x))) ∧
      A₁≠0 ∧
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure (k+1) (l n) (q n) (W n) (hFin (k+1) n))
        atTop (𝓝 A₁) ∧
      ∀ (φ : X[k+2]→ℝ≥0∞),Measurable φ →
        (∫⁻ x,φ x ∂(A₁:Measure X[k+2]))=
          (A₀.mass:ℝ≥0∞)*(∫⁻ x,ENNReal.ofReal
            (crossoverShearEndpointDensity (A x) 0/crossoverShearEndpointDensity (t • (1:R[j])) 0)*
              (∫⁻ f,φ (crossoverQuadraticStateExtend j (x,f))
                ∂(crossoverPathTerminalBridgeLaw (F x) 0:Measure V[j])) ∂(P₀:Measure Z[j])) := by
  intro j t A P₀
  let H (n : ℕ) := crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin k n)
  let Λ (n : ℕ) := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin k n)
  let ρ (n : ℕ) := (crossoverQuadraticDiagonalLaw (l n) (q n) (W n)).map (ringIncrementPathReadout (l n+1) (1/2))
  let μ (n : ℕ) := (H n).normalize.prod (ρ n)
  let P (n : ℕ) := crossoverQuadraticArrayProposal k (l n) (q n) (W n) (hFin k n)
  have hH : Tendsto H atTop (𝓝 A₀) := hA
  have hρ : Tendsto ρ atTop
      (𝓝 ((crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))).map (fun b : B ↦ (1/2:ℝ) • b))) :=
    tendsto_crossoverQuadraticDiagonalReadout q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio
  have hμ : Tendsto μ atTop (𝓝 P₀) := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto hH hA₀).prodMk_nhds hρ)
  obtain ⟨F,Q,hF,hMesh,hQlim,hPin⟩ := exists_tendsto_crossoverQuadraticProposalLaw_with_pinned_density
    j (Nat.succ_pos _) μ hμ q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  obtain ⟨Q',hQPos,hQlim'⟩ := exists_tendsto_crossoverQuadraticProposalLaw
    j (Nat.succ_pos _) μ hμ q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  have hQEq : Q'=Q := tendsto_nhds_unique hQlim' hQlim
  rw [hQEq] at hQPos
  have hP : Tendsto P atTop (𝓝 Q) := hQlim.congr fun n ↦
    (crossoverQuadraticArrayProposal_eq_stateProposal k (l n) (hq n) hδ hδ' (hBulk n) (hW n) (hFin k n)).symm
  have hPos (n : ℕ) : ∀ᵐ x : X[k+2]×ℝ ∂(P n:Measure (X[k+2]×ℝ)),0≤x.2 :=
    ae_crossoverQuadraticArrayProposal_nonneg k (l n) (hq n) hδ hδ' (hBulk n) (hW n) (hFin k n)
  have hMass (n : ℕ) : (H n).mass=(Λ n).mass := crossoverQuadraticFramePathMeasure_mass k (l n) (q n) (W n) (hFin k n)
  have hMassPos (n : ℕ) : (Λ n).mass≠0 :=
    (FiniteMeasure.mass_nonzero_iff _).mpr (crossoverQuadraticFrameArrayMeasure_ne_zero k (l n) (q n) (W n) (hFin k n))
  have hI (n : ℕ) : Integrable (Prod.snd : X[k+2]×ℝ→ℝ) (P n:Measure (X[k+2]×ℝ)) := by
    obtain ⟨C,hC,HC⟩ := exists_lintegral_pow_crossoverQuadraticArrayProposal_le (H:=(l n+1:ℝ)/W n) hδ hδ' k 1
    have hBound := HC (hq n) (hBulk n) (hW n) le_rfl (hFin k n)
    dsimp only at hBound
    have hNe : ((Λ n).mass:ℝ≥0∞)⁻¹*C≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hMassPos n)) hC
    simpa only [pow_one] using (integral_pow_and_integrable_crossoverQuadraticReturn
      (P n:Measure (X[k+2]×ℝ)) 1 (hPos n) hNe hBound).1
  let d := A₀.mass/2
  have hM₀ : A₀.mass≠0 := (FiniteMeasure.mass_nonzero_iff _).mpr hA₀
  have hd : 0<d := div_pos (pos_iff_ne_zero.mpr hM₀) (by norm_num)
  have hd₀ : d<A₀.mass := div_lt_self (pos_iff_ne_zero.mpr hM₀) (by norm_num)
  have hMassLim : Tendsto (fun n ↦ (H n).mass) atTop (𝓝 A₀.mass) := hH.mass
  have hEvent : ∀ᶠ x in 𝓝 A₀.mass,d<x := Ioi_mem_nhds hd₀
  have hLo : ∀ᶠ n in atTop,d≤(Λ n).mass :=
    (hMassLim.eventually hEvent).mono fun n hn ↦ (hMass n) ▸ le_of_lt hn
  have hHi : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤τ+1 :=
    (hRatio.eventually_lt_const (lt_add_one τ)).mono fun _ hn ↦ hn.le
  obtain ⟨C,hC,HC⟩ := exists_lintegral_pow_crossoverQuadraticArrayProposal_le (H:=τ+1) hδ hδ' k 2
  let D : ℝ≥0∞ := (d:ℝ≥0∞)⁻¹*C
  have hD : D≠⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hd.ne')) hC
  have hSq : ∀ᶠ n in atTop,Integrable (fun x : X[k+2]×ℝ ↦ x.2^2) (P n:Measure (X[k+2]×ℝ)) ∧
      (∫ x : X[k+2]×ℝ,x.2^2 ∂(P n:Measure (X[k+2]×ℝ)))≤D.toReal := by
    filter_upwards [hLo,hHi] with n hn hl
    have hBound := HC (hq n) (hBulk n) (hW n) hl (hFin k n)
    dsimp only at hBound
    have hn' : (d:ℝ≥0∞)≤((Λ n).mass:ℝ≥0∞) := by exact_mod_cast hn
    have hBound' : (∫⁻ x : X[k+2]×ℝ,(ENNReal.ofReal x.2)^2 ∂(P n:Measure (X[k+2]×ℝ)))≤D :=
      hBound.trans (mul_le_mul' (ENNReal.inv_le_inv.mpr hn') le_rfl)
    exact integral_pow_and_integrable_crossoverQuadraticReturn
      (P n:Measure (X[k+2]×ℝ)) 2 (hPos n) hD hBound'
  obtain ⟨hIQ,hLimit⟩ := tendsto_crossoverFiniteReturnWeightedProjection hP hSq hI hPos
    (hQPos.mono fun _ hx ↦ hx.le)
  let R := crossoverFiniteReturnWeightedProjection Q hIQ
  have hR : R≠0 := crossoverFiniteReturnWeightedProjection_ne_zero Q hIQ hQPos
  refine ⟨F,A₀.mass • R,hF,hMesh,smul_ne_zero hM₀ hR,?_,?_⟩
  · exact (hMassLim.smul hLimit).congr fun n ↦
      (crossoverQuadraticFramePathMeasure_eq_weightedProposal k (l n) (hq n) hδ hδ' (hBulk n)
        (hW n) (hFin k n) (hFin (k+1) n) (hI n)).symm
  · intro φ hφ
    change (∫⁻ x,φ x ∂((A₀.mass:ℝ≥0∞) • (R:Measure X[k+2])))=_
    rw [lintegral_smul_measure,lintegral_crossoverFiniteReturnWeightedProjection Q hIQ φ hφ]
    exact congrArg ((A₀.mass:ℝ≥0∞)*·) (hPin φ hφ)

end NHBandPoisson
