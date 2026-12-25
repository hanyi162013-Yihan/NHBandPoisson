module

public import NHBandPoisson.CrossoverCenterRetainedPinIntegral
public import NHBandPoisson.CrossoverSpatialAngularAbsoluteTransport

/-! On the hard chart the ordinary density is positive and may be
divided out in a measurable restriction of the physical pin. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology BigOperators ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "Ω[" k "," l "]" => (J[l]→G[k])
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × Ω[k,l]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "P[" k "," l "]" => X[k,l] × (FlagLowerEntry (k+1)→ℂ)

theorem exists_crossoverCenterRetainedOrdinaryDensity_pos (k : ℕ) :
    ∃ r>0, ∀ {l W : ℕ} (_hW : k+1≤W) {R b : ℝ}, R≤r →
      ∀ p : S[k,l]×Ω[k,l], (∀ i,(p.1 i).PosDef) →
      ginibreCyclicHeightIncrements p.2∈crossoverCenterPhysicalAngularChart k l R b →
      0<(crossoverCenterRetainedOrdinaryDensity k l W R b p).toReal := by
  obtain ⟨r,hr,H⟩ := exists_exp_ginibreCyclicOrdinaryAngularAction_eq (k+1)
  refine ⟨r,hr,?_⟩
  intro l W hW R b hR p hp hChart
  let E := @ginibreProductExponential (k+1) J[l] _
  let prev := (finRotate (l+1)).symm
  have hRad : 0<(crossoverCenterWishartFieldDetPower (W-(k+1)) p.1).toReal := by
    unfold crossoverCenterWishartFieldDetPower
    rw [ENNReal.toReal_prod]
    apply Finset.prod_pos
    intro i _
    have hDet : 0<(p.1 i).det.re := (Complex.pos_iff.mp (hp i).det_pos).1
    rw [ENNReal.toReal_ofReal (pow_nonneg hDet.le _)]
    exact pow_pos hDet _
  have hAng : 0<∏ i, ‖(crossoverCompactAngularSiteOfIncrements
      (ginibreCyclicHeightIncrements p.2) i).det‖^(W-(k+1)) := by
    obtain ⟨v,hv,he⟩ := hChart
    have he' : E v=ginibreCyclicHeightIncrements p.2 := he
    rw [← he']
    have h := H prev W hW 0 (ginibreCyclicCoordinateMatrix v)
      (fun i ↦ (hv.1 i).trans hR)
    have hx := congrArg norm h
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,norm_prod,norm_pow,
      Complex.norm_exp] at hx
    simp only [E,crossoverCompactAngularSiteOfIncrements_productExponential]
    rw [← hx]
    exact Real.exp_pos _
  unfold crossoverCenterRetainedOrdinaryDensity
  rw [indicator_of_mem hChart,ENNReal.toReal_mul,ENNReal.toReal_ofReal hAng.le]
  exact mul_pos hRad hAng

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 8200000 in
theorem CrossoverCenterAngularChart.exists_integral_restrict_retainedPinReference
    {k : ℕ} {l W : ℕ→ℕ} {δ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Ω[k,l n]→V[k,l n]}
    (h : CrossoverCenterAngularChart (k+1) l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {RMax : ℝ} (hMax : 0<RMax) :
    ∃ R b₀ : ℝ, 0<R ∧ R≤RMax ∧ 0<b₀ ∧ b₀≤δ ∧
    ∀ b,0<b → b≤b₀ →
    ∀ᶠ n in atTop,
      let t := 3/(2*(W n:ℝ))
      let A := complexUnitaryHaar F[k]
      let ν := (ginibreSpectralHeatBridge (k+1) t (l n)).withDensity
        (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ (Z n) u))
      let ρ := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let σ := crossoverSpatialFrameStrictMeasure k (l n) (W n)
      let μ := crossoverSpatialFullRadialAngularMeasure k (l n) (W n)
      let θ := crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)
      let read (p : C[k,l n]) := (crossoverSpatialRadialRead k (l n) p.1,p.2)
      let F (p : S[k,l n] × (G[k]×Ω[k,l n])) :=
        (p.1,ginibreClosedHeightReadout p.2.1 (crossoverCompactDecodedChartIncrements (Z n p.2.2)))
      let d := crossoverCenterRetainedOrdinaryDensity k (l n) (W n) R b
      MeasurableSet (crossoverCenterPhysicalAngularChart k (l n) R b) ∧
      (∀ᵐ u ∂ν,crossoverCompactDecodedChartIncrements (Z n u)∈crossoverCenterPhysicalAngularChart k (l n) R b) ∧
      ∀ (B : Set (P[k,l n] × (S[k,l n]×Ω[k,l n]))), MeasurableSet B →
        (∀ z∈B, (∀ i,(z.2.1 i).PosDef) ∧
          ginibreCyclicHeightIncrements z.2.2∈crossoverCenterPhysicalAngularChart k (l n) R b) →
        ∀ f : P[k,l n] × (S[k,l n]×Ω[k,l n]) → ℂ, Measurable f →
          ((∫ z in (fun z : P[k,l n]×C[k,l n] ↦ (z.1,read z.2)) ⁻¹' B,
            f (z.1,read z.2) ∂σ.prod μ) =
          θ.toReal • ∫ z in (fun z : P[k,l n]×(S[k,l n]×(G[k]×Ω[k,l n])) ↦ (z.1,F z.2)) ⁻¹' B,
            (f (z.1,F z.2))/(d (F z.2)).toReal ∂σ.prod (ρ.prod (A.prod ν))) ∧
          (θ.toReal≠0 → Integrable (fun z : P[k,l n]×C[k,l n] ↦ f (z.1,read z.2))
            ((σ.prod μ).restrict ((fun z : P[k,l n]×C[k,l n] ↦ (z.1,read z.2)) ⁻¹' B)) →
            Integrable (fun z : P[k,l n]×(S[k,l n]×(G[k]×Ω[k,l n])) ↦
              (f (z.1,F z.2))/(d (F z.2)).toReal)
              ((σ.prod (ρ.prod (A.prod ν))).restrict
                ((fun z : P[k,l n]×(S[k,l n]×(G[k]×Ω[k,l n])) ↦ (z.1,F z.2)) ⁻¹' B))) := by
  obtain ⟨r,hr,hPos⟩ := exists_crossoverCenterRetainedOrdinaryDensity_pos k
  obtain ⟨R,b₀,hR,hRb,hb₀,hbδ,H⟩ :=
    h.exists_integral_retainedPinReference hδ hζ hZ hW hWidth (lt_min hMax hr)
  refine ⟨R,b₀,hR,hRb.trans (min_le_left _ _),hb₀,hbδ,?_⟩
  intro b hb hbb
  filter_upwards [H b hb hbb,hWidth.eventually_ge_atTop (k+1)] with n hn hnW
  intro t A ν ρ σ μ θ read F d
  obtain ⟨hChart,hSupp,hd,hIntegral⟩ := hn
  refine ⟨hChart,hSupp,?_⟩
  intro B hB hBpos f hf
  let T (z : P[k,l n]×C[k,l n]) := (z.1,read z.2)
  let U (z : P[k,l n]×(S[k,l n]×(G[k]×Ω[k,l n]))) := (z.1,F z.2)
  have hT : Measurable T :=
    measurable_id.prodMap (((continuous_crossoverSpatialRadialRead k (l n)).measurable.comp
      measurable_fst).prodMk measurable_snd)
  have hU : Measurable U := by
    let e (p : S[k,l n] × (G[k]×Ω[k,l n])) :=
      (p.2.1,crossoverCompactDecodedChartIncrements (Z n p.2.2))
    have he : Measurable e := (measurable_fst.comp measurable_snd).prodMk
      ((measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)).comp (measurable_snd.comp measurable_snd))
    exact measurable_id.prodMap (measurable_fst.prodMk
      ((measurable_ginibreClosedHeightReadout (l n)).comp he))
  let g (z : P[k,l n]×(S[k,l n]×Ω[k,l n])) := B.indicator (fun v ↦ f v/(d v.2).toReal) z
  have hg : Measurable g := (hf.div (Complex.continuous_ofReal.measurable.comp
    (hd.ennreal_toReal.comp measurable_snd))).indicator hB
  have hLeft : (fun z : P[k,l n]×C[k,l n] ↦ (d (read z.2)).toReal • g (T z)) =
      (T ⁻¹' B).indicator (f ∘ T) := by
    funext z
    by_cases hz : T z∈B
    · have hPos' := hPos hnW (hRb.trans (min_le_right _ _)) (T z).2 (hBpos _ hz).1 (hBpos _ hz).2
      have hnz : (((d (read z.2)).toReal:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPos'.ne'
      change (d (read z.2)).toReal •
        B.indicator (fun v ↦ f v/(d v.2).toReal) (T z) = _
      rw [indicator_of_mem hz,indicator_of_mem (show z∈T ⁻¹' B from hz),Complex.real_smul]
      change ((d (read z.2)).toReal:ℂ)*(f (T z)/(d (read z.2)).toReal)=f (T z)
      field_simp
    · change (d (read z.2)).toReal •
        B.indicator (fun v ↦ f v/(d v.2).toReal) (T z) = _
      rw [indicator_of_notMem hz,indicator_of_notMem (show z∉T ⁻¹' B from hz),smul_zero]
  have hRight : g ∘ U = (U ⁻¹' B).indicator (fun z ↦ (f (U z))/(d (U z).2).toReal) :=
    by
      funext z
      simp only [Function.comp_apply,g]
      by_cases hz : U z∈B
      ·
        rw [indicator_of_mem hz,indicator_of_mem (show z∈U ⁻¹' B from hz)]
      ·
        rw [indicator_of_notMem hz,indicator_of_notMem (show z∉U ⁻¹' B from hz)]
  obtain ⟨hInt,hIntegrable⟩ := hIntegral g hg
  change (∫ z,(d (read z.2)).toReal • g (T z) ∂σ.prod μ) =
    θ.toReal • ∫ z,(g ∘ U) z ∂σ.prod (ρ.prod (A.prod ν)) at hInt
  rw [hLeft,hRight,integral_indicator (hT hB),integral_indicator (hU hB)] at hInt
  refine ⟨hInt,?_⟩
  intro hθ hFint
  have hleft : Integrable ((T ⁻¹' B).indicator (f ∘ T)) (σ.prod μ) :=
    (integrable_indicator_iff (hT hB)).mpr hFint
  have hright := hIntegrable hθ (hLeft.symm ▸ hleft)
  have hright' : Integrable (g ∘ U) (σ.prod (ρ.prod (A.prod ν))) := hright
  rw [hRight,integrable_indicator_iff (hU hB)] at hright'
  exact hright'

end NHBandPoisson
