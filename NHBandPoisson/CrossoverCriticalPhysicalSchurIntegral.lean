module

public import NHBandPoisson.CrossoverRetainedPhysicalSchurTail
public import NHBandPoisson.CrossoverRetainedAngularDecoder
public import NHBandPoisson.CrossoverCompactClippedLikelihoodMoment
public import NHBandPoisson.CrossoverPositiveFrameContiguity
public import NHBandPoisson.GinibreRetainedReferenceBound

/-! The energy-tail estimate applies along genuine critical sequences,
with the nonlinear compact chart likelihood and the true positive-frame
normalizer. All chart cutoffs can be fixed before the lattice limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "Y[" k "," l "]" => (J[l]→ComplexUnitary (F[k]))
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "Ω[" k "," l "]" => (X[k,l]×S[k,l]×Y[k,l])
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)

def crossoverCriticalPhysicalSchurReference (k l W : ℕ) (q t ε d b : ℝ) (v : Y[k,l]→ℝ) :
    Measure Ω[k,l] :=
  let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
  let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
    (ginibreScalarWishartTube d)
  let ω := ginibreSpectralHeatBridge (k+1) t l
  let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
  μ.prod (ν.prod (ω.withDensity w))

theorem crossoverCriticalPhysicalSchurReference_mass_le (k l W : ℕ)
    {q t ε d b B : ℝ} (ht : 0<t) (v : Y[k,l]→ℝ) (hv : Measurable v)
    (hWeight : (∫⁻ y, (ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v y)^2
      ∂ginibreSpectralHeatBridge (k+1) t l)≤ENNReal.ofReal B) :
    crossoverCriticalPhysicalSchurReference k l W q t ε d b v univ≤(ENNReal.ofReal B)^(1/2:ℝ) := by
  let ω := ginibreSpectralHeatBridge (k+1) t l
  let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) ht l
  have hw : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff b).measurable hv
  have hMass := (ginibreScalarAngularAbsoluteMass_le ω (by simp) w hw).trans
    (ENNReal.rpow_le_rpow hWeight (by norm_num))
  have hFin : IsFiniteMeasure (ω.withDensity w) := ⟨hMass.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))⟩
  let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
  let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
    (ginibreScalarWishartTube d)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  let _ : IsFiniteMeasure (ω.withDensity w) := hFin
  have hRef : μ univ*ν univ≤1 := by
    rw [← Measure.prod_prod,univ_prod_univ]
    exact ginibreRetainedReferenceMeasure_univ_le_one k l W q d ε
  change (μ.prod (ν.prod (ω.withDensity w))) univ≤_
  rw [show (univ : Set Ω[k,l])=univ ×ˢ univ from univ_prod_univ.symm,Measure.prod_prod,
    show (univ : Set (S[k,l]×Y[k,l]))=univ ×ˢ univ from univ_prod_univ.symm,Measure.prod_prod,
    ← mul_assoc]
  exact (mul_le_mul' hRef hMass).trans_eq (one_mul _)

theorem lintegral_ginibreAngularAbsoluteLikelihood_sq_le_of_clipped
    {k l : ℕ} (ν : Measure Y[k,l]) {b B : ℝ} (hb : 0<b) (v : Y[k,l]→ℝ)
    (hInt : Integrable (fun x ↦ ((crossoverRetainedAngularChart b).indicator (Real.exp ∘ v) x)^2) ν)
    (hMean : (∫ x, ((crossoverRetainedAngularChart b).indicator (Real.exp ∘ v) x)^2 ∂ν)≤B) :
    (∫⁻ x, (ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v x)^2 ∂ν)≤ENNReal.ofReal B := by
  let f (x : Y[k,l]) := (crossoverRetainedAngularChart b).indicator (Real.exp ∘ v) x
  have h (x : Y[k,l]) : ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v x≤
      ENNReal.ofReal (f x) := by
    unfold ginibreAngularAbsoluteLikelihood
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x∈crossoverRetainedAngularChart b
    · rw [show f x=Real.exp (v x) from Set.indicator_of_mem hx _]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (ginibreAngularHeatCutoff_mem_Icc b x).2
    · have hx' : ∃ i, b≤ginibreAngularStepEnergy (x i) := by
        simpa only [crossoverRetainedAngularChart,Set.mem_setOf_eq,not_forall,not_lt] using hx
      obtain ⟨i,hi⟩ := hx'
      rw [ginibreAngularHeatCutoff_eq_zero hb x i hi,zero_mul,show f x=0 from Set.indicator_of_notMem hx _]
  have hNonneg (x : Y[k,l]) : 0≤f x := Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
  refine (lintegral_mono fun x ↦ (pow_le_pow_left' (h x) 2).trans_eq
    (ENNReal.ofReal_pow (hNonneg x) 2).symm).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x ↦ sq_nonneg (f x))]
  exact ENNReal.ofReal_le_ofReal hMean

set_option maxHeartbeats 10500000 in
theorem exists_eventually_retained_ginibreCanonicalSchurEnergyTail_pow_le
    (k p₀ : ℕ) {δ τ T S q₀ R₀ R₁ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hτ : 0<τ) (hT : 0<T)
    (hq₀ : 0≤q₀) (hR₀ : 0≤R₀) (hR₁ : 0≤R₁)
    (l W : ℕ→ℕ) (q t : ℕ→ℝ)
    (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hWt : Tendsto (fun n ↦ (W n:ℝ)*t n) atTop (𝓝 S))
    (hHeatScale : ∀ n,(W n:ℝ)*(1-q n)/3=(2*t n)⁻¹)
    (hq : ∀ n,q n∈Icc (0:ℝ) (1-δ)) (hQ : Tendsto q atTop (𝓝 q₀)) :
    ∃ R > (0:ℝ), ∀ {b C e : ℝ}, 0≤b → b<1 → 0<C → 0<e →
    ∀ (ζ : ComplexUnitary (F[k])→M[k]), Measurable ζ → (∀ u,(ζ u).IsHermitian) →
    (∀ u,‖ζ u‖≤Real.pi/(((k+1:ℕ):ℝ)+1)) →
    (∀ u,ginibreAngularStepEnergy u<e → ζ u=ginibreHermitianLogNear u.val ∧
      ginibreMatrixExponential (Complex.I • ζ u)=u.val) →
    ∀ (X : ∀ n,Y[k,l n]→V[k,l n]), (∀ n,Measurable (X n)) →
    (∀ n x i,‖ginibreCyclicCoordinateMatrix (X n x) i‖≤R) →
    (∀ n (x : Y[k,l n]),
      let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer p a (1-a) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) →
    (∀ n x i,‖ginibreCyclicCoordinateMatrix (X n x) i‖≤
      C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖) i) →
    ∃ d ε₀ s₀ : ℝ, 0<d ∧ 0<ε₀ ∧ 0<s₀ ∧ s₀≤e ∧ ∃ H : ℝ≥0∞, H≠⊤ ∧
    ∀ ε s : ℝ, 0<ε → ε≤ε₀ → 0<s → s≤s₀ →
    let ξ n := crossoverRetainedAngularLog s (X n)
    let γ n (y : Y[k,l n]) i := ginibreHermitianExponential (ξ n y i) (isHermitian_crossoverRetainedAngularLog s (X n) y i)
    let v n (x : Y[k,l n]) := crossoverCompactChartLogAmplitude (t n) (W n:ℝ) (q n) (X n x) (ζ ∘ x) x
    let μ n := crossoverCriticalPhysicalSchurReference k (l n) (W n) (q n) (t n) ε d s (v n)
    ∀ᶠ n in atTop, μ n univ≤H ∧
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ (z : F[k]→ℂ), (∀ i,‖z i‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → ρ≤d → (∀ i,‖z i-a‖≤ρ) → (l n+1:ℝ)*ρ≤R₁ →
      ∀ (Z : M[k]) (σ : ℝ), σ^2=((l n+1:ℝ)*(W n:ℝ))⁻¹ → ginibreHilbertSchmidtSq Z≤R₀ →
      Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • Z →
      ∀ a₀ : Ω[k,l n]→ComplexUnitary (F[k]), ∀ r : ℝ,
      (∫⁻ x, (ginibreCanonicalSchurEnergyTail a z (W n:ℝ) r x.1 x.2.1
        (ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)))^p₀ ∂μ n)≤
        ENNReal.ofReal (Real.exp ((p₀:ℝ)*(-r/4)))*H := by
  have hqMax : 0≤1-δ := sub_nonneg.mpr hδ'
  have hqMax' : 1-δ<1 := sub_lt_self _ hδ
  obtain ⟨R,hR,Hclosure⟩ := exists_crossoverSourceCompactChart_closure (k+1) hqMax hqMax'
  refine ⟨R,hR,?_⟩
  intro b C e hb hb' hC he ζ hζ hHerm hCut hLog X hX hSize hTr hMem
  obtain ⟨M,hM,hmass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q hq₀ hδ hδ'
    (fun n ↦ (hq n).1) (fun n ↦ (hq n).2) hQ l W hL hW hWide hτ hRatio
  let m := ENNReal.ofReal (M/2)
  have hm : m≠0 := (ENNReal.ofReal_pos.mpr (half_pos hM)).ne'
  have hLower := hmass.eventually_const_le (show m<ENNReal.ofReal M from
    (ENNReal.ofReal_lt_ofReal_iff hM).mpr (half_lt_self hM))
  obtain ⟨s₁,B,hs₁,hs₁e,hB,Hweight⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    (k+1) (Nat.succ_pos k) hT hqMax hqMax' hb hb' hC he l t (fun n ↦ (W n:ℝ)) q ht ht₀
    (fun n ↦ by exact_mod_cast hW n) hTime hL hWt hHeatScale hq ζ hζ hHerm hLog X hX hTr hMem
  let Cₐ := (C/(1-b))^2*((((k+1:ℕ):ℝ)*(Real.pi/2))^2)
  have hCₐ : 0≤Cₐ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨N,W₀,hN,d,ε₀,t₀,hd,hε₀,ht₀',H,hH,Htail⟩ :=
    exists_lintegral_retained_ginibreCanonicalSchurEnergyTail_pow_le k p₀
      (D:=τ+1) (aₜ:=T/2) (bₜ:=T+1) (Cₐ:=Cₐ) (B:=B) hδ hδ'
      (by linarith only [hτ]) (half_pos hT) (by linarith only [hT]) hCₐ hB.le hR₀ hR₁ hm
  let c := d*(1-b)/C
  have hc : 0<c := div_pos (mul_pos hd (sub_pos.mpr hb')) hC
  obtain ⟨s₀,K,ζ₀,hs₀,hs₀s₁,_,_,_,_,hLog₀,_,_,hζ₀⟩ :=
    exists_ginibreClippedUnitaryLog_energy (k:=k+1) hs₁ hc
  let M₀ := (ENNReal.ofReal B)^(1/2:ℝ)
  have hM₀ : M₀≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨d,ε₀,s₀,hd,hε₀,hs₀,hs₀s₁.trans hs₁e,H+M₀,ENNReal.add_ne_top.mpr ⟨hH,hM₀⟩,?_⟩
  intro ε s hε hε' hs hs' ξ γ v μ
  obtain ⟨_,hWeight⟩ := Hweight s hs (hs'.trans hs₀s₁)
  have hMeas (n : ℕ) : Measurable (v n) := measurable_crossoverCompactChartLogAmplitude_comp
    (t n) (W n:ℝ) (q n) (X n) (fun y ↦ ζ ∘ y) id (hX n)
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id (hTr n)
  have hDecode (n : ℕ) := crossoverRetainedAngularLog_bounds hb hb' hC.le hd.le
    ((hs'.trans hs₀s₁).trans hs₁e) ζ hHerm (fun u hu ↦ (hLog u hu).2) hCut (X n)
    (fun y hy i ↦ by
      have hζSmall (j : J[l n]) : ‖ζ (y j)‖≤c := by
        have hj : ginibreAngularStepEnergy (y j)<s₀ := (hy j).trans_le hs'
        rw [(hLog (y j) (hj.trans_le (hs₀s₁.trans hs₁e))).1,← (hLog₀ (y j) hj).1]
        exact hζ₀ _
      change ‖ginibreCyclicCoordinateMatrix (X n y) i‖≤d
      calc
        _ ≤ C*(c/(1-b)) := (hMem n y i).trans (mul_le_mul_of_nonneg_left
          (ginibreGeometricMemory_le_const (finRotate (l n+1)).symm hb hb'
            _ (fun _ ↦ norm_nonneg _) hζSmall i) hC.le)
        _ = d := by unfold c; field_simp)
    (hMem n)
  have hClosed (n : ℕ) :
      ∀ᵐ y ∂(ginibreSpectralHeatBridge (k+1) (t n) (l n)).restrict (crossoverRetainedAngularChart s),
        ginibreOrderedFinProduct (γ n y)=1 := by
    apply ae_crossoverRetainedAngularLog_closed (t n) (X n)
    intro y hy hClosed
    exact Hclosure (l n) (q n) (hq n) (X n y) (hSize n y) ζ y (fun _ ↦ hHerm _)
      (fun i ↦ (hLog _ ((hy i).trans_le ((hs'.trans hs₀s₁).trans hs₁e))).2) (hTr n y) hClosed
  filter_upwards [hLower,hWeight,hL.eventually_ge_atTop (max 2 N),hWide.eventually_ge_atTop (W₀:ℝ),
    hRatio.eventually_le_const (show τ<τ+1 by linarith),ht₀.eventually_le_const ht₀',
    hTime.eventually_const_le (half_lt_self hT),hTime.eventually_le_const (show T<T+1 by linarith)]
    with n hmassN hweightN hl hw hr htcut htimeLo htimeHi
  let ω := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  have hL₂ := lintegral_ginibreAngularAbsoluteLikelihood_sq_le_of_clipped ω hs (v n) hweightN.1 hweightN.2
  refine ⟨(crossoverCriticalPhysicalSchurReference_mass_le k (l n) (W n) (ht n) (v n)
    (hMeas n) hL₂).trans (le_add_of_nonneg_left zero_le),?_⟩
  intro a ha z hz ρ hρ hρd hOff hρL Z σ hσ hZ hDiag a₀ r
  have hw₀ : W₀≤W n := by exact_mod_cast hw
  have hL₀ : 3≤l n+1 := by omega
  have hN₀ : N≤l n+1 := by omega
  refine (Htail hL₀ hN₀ hw₀ (hW n) hr (hq n).1 (hq n).2 hε hε' hmassN
    (ht n) htcut htimeLo htimeHi a ha z hz ρ hρ hρd hOff hρL Z σ hσ hZ hDiag hs (v n) (hMeas n)
    (ξ n) (measurable_crossoverRetainedAngularLog s (hX n)) (isHermitian_crossoverRetainedAngularLog s (X n))
    (hDecode n).1 (hDecode n).2 hL₂ (hClosed n) a₀ r).trans ?_
  exact mul_le_mul' le_rfl (le_add_of_nonneg_right zero_le)

end NHBandPoisson
