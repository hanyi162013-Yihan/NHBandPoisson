module

public import NHBandPoisson.CrossoverQuadraticArrayReturnMoments
public import NHBandPoisson.CrossoverFiniteReturnWeightedLimit
public import NHBandPoisson.CrossoverQuadraticDiagonalLimit

/-! The finite quadratic path measures converge at every fixed rank.
The proof inducts on rank using the return-weighted Gaussian row. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "B" => C(unitInterval,ℝ)

theorem integral_pow_and_integrable_crossoverQuadraticReturn
    {X : Type*} [MeasurableSpace X] (P : Measure (X×ℝ)) (p : ℕ)
    (hP : ∀ᵐ x : X×ℝ ∂P,0≤x.2) {C : ℝ≥0∞} (hC : C≠⊤)
    (hL : (∫⁻ x : X×ℝ,(ENNReal.ofReal x.2)^p ∂P)≤C) :
    Integrable (fun x : X×ℝ ↦ x.2^p) P ∧ (∫ x : X×ℝ,x.2^p ∂P)≤C.toReal := by
  have hp : Measurable (fun x : X×ℝ ↦ x.2^p) := measurable_snd.pow_const _
  have hp₀ : ∀ᵐ x : X×ℝ ∂P,0≤x.2^p := hP.mono fun _ hx ↦ pow_nonneg hx _
  have hL' : (∫⁻ x : X×ℝ,ENNReal.ofReal (x.2^p) ∂P)≤C := by
    refine (lintegral_congr_ae ?_).trans_le hL
    exact hP.mono fun _ hx ↦ ENNReal.ofReal_pow hx p
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable hp₀).mp
    (ne_of_lt (hL'.trans_lt (lt_top_iff_ne_top.mpr hC))),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp₀ hp.aestronglyMeasurable]
  exact ENNReal.toReal_mono hC hL'

set_option maxHeartbeats 10500000 in
theorem exists_limit_crossoverQuadraticFramePathMeasure_succ
    (k : ℕ) (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ j n,ginibreFrameQuadraticTangentMeasure j (l n) (q n) (W n) univ<⊤)
    (hRank : ∀ (n : ℕ),
      let P := crossoverQuadraticArrayProposal k (l n) (q n) (W n) (hFin k n)
      ∀ hI : Integrable (Prod.snd : X[k+2]×ℝ→ℝ) (P:Measure (X[k+2]×ℝ)),
      crossoverQuadraticFramePathMeasure (k+1) (l n) (q n) (W n) (hFin (k+1) n)=
        (crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin k n)).mass •
          crossoverFiniteReturnWeightedProjection P hI)
    {A₀ : FiniteMeasure X[k+1]} (hA₀ : A₀≠0)
    (hA : Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin k n))
      atTop (𝓝 A₀)) :
    ∃ A₁ : FiniteMeasure X[k+2], A₁≠0 ∧
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure (k+1) (l n) (q n) (W n) (hFin (k+1) n)) atTop (𝓝 A₁) := by
  let A (n : ℕ) := crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin k n)
  let Λ (n : ℕ) := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin k n)
  let ρ (n : ℕ) := (crossoverQuadraticDiagonalLaw (l n) (q n) (W n)).map (ringIncrementPathReadout (l n+1) (1/2))
  let ρ₀ := (crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))).map (fun b : B ↦ (1/2:ℝ) • b)
  let μ (n : ℕ) := (A n).normalize.prod (ρ n)
  let μ₀ := A₀.normalize.prod ρ₀
  let P (n : ℕ) := crossoverQuadraticArrayProposal k (l n) (q n) (W n) (hFin k n)
  have hA' : Tendsto A atTop (𝓝 A₀) := hA
  have hρ : Tendsto ρ atTop (𝓝 ρ₀) :=
    tendsto_crossoverQuadraticDiagonalReadout q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio
  have hμ : Tendsto μ atTop (𝓝 μ₀) := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto hA' hA₀).prodMk_nhds hρ)
  obtain ⟨Q,hQ,hQlim⟩ := exists_tendsto_crossoverQuadraticProposalLaw (k+1) (Nat.succ_pos _) μ hμ
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  have hP : Tendsto P atTop (𝓝 Q) := hQlim.congr fun n ↦
    (crossoverQuadraticArrayProposal_eq_stateProposal k (l n) (hq n) hδ hδ' (hBulk n) (hW n) (hFin k n)).symm
  have hPos (n : ℕ) : ∀ᵐ x : X[k+2]×ℝ ∂(P n:Measure (X[k+2]×ℝ)),0≤x.2 :=
    ae_crossoverQuadraticArrayProposal_nonneg k (l n) (hq n) hδ hδ' (hBulk n) (hW n) (hFin k n)
  have hMass (n : ℕ) : (A n).mass=(Λ n).mass := crossoverQuadraticFramePathMeasure_mass k (l n) (q n) (W n) (hFin k n)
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
  have hd : 0<d := div_pos (pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff _).mpr hA₀)) (by norm_num)
  have hd₀ : d<A₀.mass := by
    unfold d
    exact div_lt_self (pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff _).mpr hA₀)) (by norm_num)
  have hMassLim : Tendsto (fun n ↦ (A n).mass) atTop (𝓝 A₀.mass) := hA'.mass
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
    have H := HC (hq n) (hBulk n) (hW n) hl (hFin k n)
    dsimp only at H
    have hn' : (d:ℝ≥0∞)≤((Λ n).mass:ℝ≥0∞) := by exact_mod_cast hn
    have hBound : (∫⁻ x : X[k+2]×ℝ,(ENNReal.ofReal x.2)^2 ∂(P n:Measure (X[k+2]×ℝ)))≤D := by
      exact H.trans (mul_le_mul' (ENNReal.inv_le_inv.mpr hn') le_rfl)
    exact integral_pow_and_integrable_crossoverQuadraticReturn
      (P n:Measure (X[k+2]×ℝ)) 2 (hPos n) hD hBound
  obtain ⟨hIQ,hLimit⟩ := tendsto_crossoverFiniteReturnWeightedProjection hP hSq hI hPos
    (hQ.mono fun _ hx ↦ hx.le)
  let Q' := crossoverFiniteReturnWeightedProjection Q hIQ
  have hQ' : Q'≠0 := crossoverFiniteReturnWeightedProjection_ne_zero Q hIQ hQ
  have hNonzero : A₀.mass • Q'≠0 :=
    smul_ne_zero ((FiniteMeasure.mass_nonzero_iff _).mpr hA₀) hQ'
  refine ⟨A₀.mass • Q',hNonzero,?_⟩
  exact (hMassLim.smul hLimit).congr fun n ↦ (hRank n (hI n)).symm

set_option maxHeartbeats 6200000 in
theorem exists_limit_crossoverQuadraticFramePathMeasure_of_rankStep
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hRank : ∀ k n (h : ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤)
      (h' : ginibreFrameQuadraticTangentMeasure (k+1) (l n) (q n) (W n) univ<⊤),
      let P := crossoverQuadraticArrayProposal k (l n) (q n) (W n) h
      ∀ hI : Integrable (Prod.snd : X[k+2]×ℝ→ℝ) (P:Measure (X[k+2]×ℝ)),
      crossoverQuadraticFramePathMeasure (k+1) (l n) (q n) (W n) h'=
        (crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) h).mass •
          crossoverFiniteReturnWeightedProjection P hI)
    (k : ℕ) :
    ∃ A₀ : FiniteMeasure X[k+1], A₀≠0 ∧
      ∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤,
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)) atTop (𝓝 A₀) := by
  have hFin (j n : ℕ) : ginibreFrameQuadraticTangentMeasure j (l n) (q n) (W n) univ<⊤ := by
    obtain ⟨C,hC,H⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le (H:=(l n+1:ℝ)/W n) hδ hδ' j
    exact (H (hq n) (hBulk n) (hW n) le_rfl).trans_lt (lt_top_iff_ne_top.mpr hC)
  suffices ∃ A₀ : FiniteMeasure X[k+1], A₀≠0 ∧
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin k n)) atTop (𝓝 A₀) by
    obtain ⟨A₀,hA₀,h⟩ := this
    exact ⟨A₀,hA₀,fun _ ↦ h⟩
  induction k with
  | zero =>
    let b (x : GinibreHermitianComponent 1→B) := (1/2:ℝ) • x (.inl 0)
    let F (x : B) := (crossoverRankOneLogVector x,crossoverRankOnePositivePath x)
    let A := (((crossoverHermitianComponentBridgeLaw 1 (3*τ/(2*(1-q₀)))).map b).map F)
    have h := tendsto_crossoverQuadraticRankOneStateLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio
    refine ⟨A.toFiniteMeasure,A.toFiniteMeasure_nonzero,?_⟩
    exact (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto A).comp h |>.congr fun n ↦
      (crossoverQuadraticFramePathMeasure_rankOne (l n) (q n) (W n) (hFin 0 n)).symm
  | succ k ih =>
    obtain ⟨A₀,hA₀,hA⟩ := ih
    exact exists_limit_crossoverQuadraticFramePathMeasure_succ k q hq₀ hq₀' hδ hδ' hq hBulk hQL
      l hL W hW hτ hRatio hFin (fun n ↦ hRank k n (hFin k n) (hFin (k+1) n)) hA₀ hA

end NHBandPoisson
