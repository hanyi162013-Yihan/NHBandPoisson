module

public import NHBandPoisson.CrossoverCriticalFullRadialSchur
public import NHBandPoisson.CrossoverBulkHardAngularSchurTail

/-! The hard angular Haar reference retains the full radial tail estimate.
Radial excursions have vanishing weighted strict Schur mass. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "V[" k "," l "]" => J[l]×(F[k]×F[k])→ℝ
local notation "Y[" k "," l "]" => J[l]→G[k]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "Ω[" k "," l "]" => X[k,l]×((J[l]→M[k])×Y[k,l])

def crossoverBulkHardCanonicalSchurSectorReference (k l W : ℕ) (q t ε b : ℝ)
    (ζ : G[k]→M[k]) (Z : Y[k,l]→V[k,l]) (D : Set (J[l]→M[k])) : Measure Ω[k,l] :=
  let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
  let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict D
  let ω := ginibreSpectralHeatBridge (k+1) t l
  μ.prod (ν.prod (ω.withDensity (crossoverBulkHardAngularLikelihood b t W q ζ Z)))

set_option maxHeartbeats 9500000 in
theorem CrossoverBulkCompactChartData.exists_eventually_hardCanonicalSchurEnergyTail_pow_le_full_radial
    {k : ℕ} (p₀ : ℕ) {δ τ T S q₀ R₀ R₁ εU : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (hτ : 0<τ) (hT : 0<T) (hq₀ : 0≤q₀) (hR₀ : 0≤R₀) (hR₁ : 0≤R₁)
    (l W : ℕ→ℕ) (q t : ℕ→ℝ)
    (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hWt : Tendsto (fun n ↦ (W n:ℝ)*t n) atTop (𝓝 S))
    (hHeatScale : ∀ n,(W n:ℝ)*(1-q n)/3=(2*t n)⁻¹)
    (hq : ∀ n,q n∈Icc (0:ℝ) (1-δ)) (hQ : Tendsto q atTop (𝓝 q₀))
    (ζ : G[k]→M[k]) (hζ : Measurable ζ) (Z : ∀ n,Y[k,l n]→V[k,l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l q εU ζ Z) (hεU : 0<εU) :
    ∃ d ε₀ b₀ : ℝ,0<d ∧ 0<ε₀ ∧ 0<b₀ ∧ b₀≤εU ∧ ∃ H : ℝ≥0∞,H≠⊤ ∧
    ∃ E : ℕ→ℝ≥0∞, Tendsto E atTop (𝓝 0) ∧
    ∀ ε b : ℝ,0<ε → ε≤ε₀ → 0<b → b≤b₀ →
      let P n := crossoverBulkHardCanonicalSchurSectorReference k (l n) (W n) (q n) (t n) ε b ζ (Z n)
      let γ n (y : Y[k,l n]) := crossoverCompactDecodedChartIncrements (Z n y)
      ∀ᶠ n in atTop,P n univ univ≤H ∧
        ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k]→ℂ,(∀ i,‖z i‖≤1) →
        ∀ ρ : ℝ,0≤ρ → ρ≤d → (∀ i,‖z i-a‖≤ρ) → (l n+1:ℝ)*ρ≤R₁ →
        ∀ (D : M[k]) (σ : ℝ),σ^2=((l n+1:ℝ)*(W n:ℝ))⁻¹ →
          ginibreHilbertSchmidtSq D≤R₀ → Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • D →
        ∀ a₀ : Ω[k,l n]→G[k],∀ r : ℝ,
        (∫⁻ x,(ginibreCanonicalSchurEnergyTail a z (W n:ℝ) r x.1 x.2.1
          (ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)))^p₀ ∂P n univ)≤
          ENNReal.ofReal (Real.exp ((p₀:ℝ)*(-r/4)))*H ∧
        (∫⁻ x,(ginibreCanonicalSchurEnergyTail a z (W n:ℝ) r x.1 x.2.1
          (ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)))^p₀ ∂P n (crossoverWishartRadiusBadSet d))≤
          ENNReal.ofReal (Real.exp ((p₀:ℝ)*(-r/4)))*(H*E n) := by
  obtain ⟨R,hR,hTail⟩ := exists_eventually_ginibreCanonicalSchurEnergyTail_pow_le_full_radial
    k p₀ hδ hδ' hτ hT hq₀ hR₀ hR₁ l W q t hL hW hWide hRatio ht ht₀ hTime hWt hHeatScale hq hQ
  let L := Real.pi/(((k+1:ℕ):ℝ)+1)
  have hL₀ : 0<L := by unfold L; positivity
  obtain ⟨e,ζ₀,Z₀,he,heε,hζ₀,hZ₀,hHerm,hLog,hAgree,hSize,hTr,_,b₁,C,hb₁,hb₁',hC,hMem⟩ :=
    hChart.exists_small_extension_for_Haar (sub_nonneg.mpr hδ') (sub_lt_self _ hδ) hq hεU hζ hZ hR hL₀
  have hLog₀ u (hu : ginibreAngularStepEnergy u<e) :
      ζ₀ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ₀ u)=u.val :=
    ⟨(hLog u hu).1.trans (hChart.log_near u (hu.trans_le heε)),(hLog u hu).2⟩
  obtain ⟨d,ε₀,s,hd,hε₀,hs,hse,H,hH,E,hE,hEstimate⟩ :=
    hTail hb₁ hb₁' hC he ζ₀ hζ₀ (fun u ↦ (hHerm u).1) (fun u ↦ (hHerm u).2) hLog₀
      Z₀ hZ₀ hSize hTr hMem
  refine ⟨d,ε₀,s/2,hd,hε₀,half_pos hs,(half_lt_self hs).le.trans (hse.trans heε),H,hH,E,hE,?_⟩
  intro ε b hε hε' hb hb' P γ
  filter_upwards [hEstimate ε s hε hε' hs le_rfl] with n hn
  let ω := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let ν := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
  let wh := crossoverBulkHardAngularLikelihood b (t n) (W n) (q n) ζ (Z n)
  let v (y : Y[k,l n]) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z₀ n y) (ζ₀ ∘ y) y
  let ws := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff s) v
  let A := crossoverCriticalSchurRadialSectorReference k (l n) (W n) (q n) (t n) ε s v
  let : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : SFinite (ω.withDensity wh) := Measure.withDensity.instSFinite
  let : SFinite (ω.withDensity ws) := Measure.withDensity.instSFinite
  have hIn {y : Y[k,l n]} (hy : y∈crossoverRetainedAngularChart b) :
      (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ y∈crossoverRetainedAngularChart s := by
    have h₀ i := (hy i).trans_le (hb'.trans (half_lt_self hs).le)
    exact ⟨fun i ↦ (h₀ i).trans_le hse,h₀⟩
  have hw : wh≤ws := by
    intro y
    by_cases hy : y∈crossoverRetainedAngularChart b
    · have hZeq := hAgree n y (hIn hy).1
      have hζeq : ζ₀ ∘ y=ζ ∘ y := funext fun i ↦ (hLog (y i) ((hIn hy).1 i)).1
      have hCut : ginibreAngularHeatCutoff s y=1 :=
        ginibreAngularHeatCutoff_eq_one hs y (fun i ↦ (hy i).le.trans hb')
      unfold wh ws crossoverBulkHardAngularLikelihood ginibreAngularAbsoluteLikelihood v
      rw [indicator_of_mem hy,hCut,one_mul,hZeq,hζeq]
    · unfold wh crossoverBulkHardAngularLikelihood
      rw [indicator_of_notMem hy,ENNReal.ofReal_zero]
      exact zero_le
  have hP (B : Set (J[l n]→M[k])) : P n B≤A B := by
    apply Measure.prod_mono le_rfl
    exact Measure.prod_mono le_rfl (withDensity_mono (.of_forall hw))
  have hAngular : ∀ᵐ y ∂ω.withDensity wh,y∈crossoverRetainedAngularChart b := by
    rw [ae_iff]
    change (ω.withDensity wh) (crossoverRetainedAngularChart b)ᶜ=0
    rw [withDensity_apply _ (measurableSet_crossoverRetainedAngularChart b).compl]
    exact setLIntegral_eq_zero (measurableSet_crossoverRetainedAngularChart b).compl (fun y hy ↦ by
      unfold wh crossoverBulkHardAngularLikelihood
      rw [indicator_of_notMem (show y∉crossoverRetainedAngularChart b from hy),ENNReal.ofReal_zero]
      rfl)
  let γ₀ (y : Y[k,l n]) (i : J[l n]) :=
    ginibreHermitianExponential (crossoverRetainedAngularLog s (Z₀ n) y i)
      (isHermitian_crossoverRetainedAngularLog s (Z₀ n) y i)
  have hγ (B : Set (J[l n]→M[k])) : ∀ᵐ x ∂P n B,γ n x.2.2=γ₀ x.2.2 := by
    have hp : ∀ᵐ x ∂P n B,x.2.2∈crossoverRetainedAngularChart b :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hAngular
    filter_upwards [hp] with x hx
    have hZeq := hAgree n x.2.2 (hIn hx).1
    funext i
    apply Subtype.ext
    change ginibreMatrixExponential (Complex.I • ginibreCyclicCoordinateMatrix (Z n x.2.2) i)=
      ginibreMatrixExponential (Complex.I • crossoverRetainedAngularLog s (Z₀ n) x.2.2 i)
    rw [crossoverRetainedAngularLog_eq_on_chart (Z₀ n) x.2.2 (hIn hx).2,hZeq]
  refine ⟨(hP univ univ).trans hn.1,?_⟩
  intro a ha z hz ρ hρ hρd hOff hBound D σ hσ hD hDiag a₀ r
  have hF := hn.2 a ha z hz ρ hρ hρd hOff hBound D σ hσ hD hDiag a₀ r
  let f (x : Ω[k,l n]) := (ginibreCanonicalSchurEnergyTail a z (W n:ℝ) r x.1 x.2.1
    (ginibreClosedHeightReadout (a₀ x) (γ₀ x.2.2)))^p₀
  have hCmp (B : Set (J[l n]→M[k])) :
      (∫⁻ x,(ginibreCanonicalSchurEnergyTail a z (W n:ℝ) r x.1 x.2.1
        (ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)))^p₀ ∂P n B) ≤ ∫⁻ x,f x ∂A B := by
    refine (lintegral_congr_ae ((hγ B).mono fun x hx ↦ ?_)).trans_le (lintegral_mono' (hP B) le_rfl)
    dsimp only [f]
    rw [hx]
  exact ⟨(hCmp univ).trans hF.1,(hCmp (crossoverWishartRadiusBadSet d)).trans hF.2⟩

end NHBandPoisson
