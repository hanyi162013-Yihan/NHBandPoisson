module

public import NHBandPoisson.CrossoverBulkPhysicalCompactDecodedLimit
public import NHBandPoisson.CrossoverBulkAngularLikelihoodTransfer
public import NHBandPoisson.CrossoverSourceCompactWeightedEvents

/-! The nonlinear compact trace and the actual chart likelihood can
be controlled on one schedule and one retained angular chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Block" => GinibreSpecialLinearBlocks M

set_option maxHeartbeats 11500000 in
theorem exists_crossoverBulkPhysicalCompactTrace_actualLikelihood_with_reference
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n,δ≤1-‖a n‖^2)
    {T S : ℝ} (hT : 0<T) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hTime : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T))
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hHeatScale : ∀ n,W n*(1-‖a n‖^2)/3=(2*t n)⁻¹) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    ∀ (anchor : ∀ n,(J[l n]→G)→G), (∀ n,Measurable (anchor n)) →
    ∀ (R V : ∀ n,(J[l n]→G)→J[l n]→M) (A B : ∀ n,(J[l n]→G)→J[l n]→Block),
    ∃ (ε : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (c : ℂ) (D : ℝ),
      0<ε ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧ 0≤D ∧
      let U n (x : J[l n]→G) := crossoverCompactChartLogAmplitude (t n) (W n) (‖a n‖^2)
        (Z n x) (ζ ∘ x) x
      let H n : Set (J[l n]→G) := {x | ∀ i,ginibreAngularStepEnergy (x i)<ε}
      let w n := (H n).indicator (Real.exp ∘ U n)
      let Y n (x : J[l n]→G) := crossoverCenterPhysicalAngularLog (anchor n x) (Z n x)
      let P n (x : J[l n]→G) := crossoverBulkPhysicalCompactTrace (a n) (R n x) (V n x)
        (Y n x) (A n x) (B n x)
      (∃ e b C D₀ : ℝ, 0<e ∧ ε≤e ∧ 0≤b ∧ b<1 ∧ 0<C ∧ 0≤D₀ ∧
        (∀ u,ginibreAngularStepEnergy u<e → ζ u=ginibreHermitianLogNear u.val ∧
          ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
        (∀ u,e≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,(ζ u).IsHermitian) ∧
        (∀ u,‖ζ u‖≤1) ∧ (∀ u,‖ζ u‖≤Real.pi/(((k+1:ℕ):ℝ)+1)) ∧
        (∀ p : ℕ,0<p → ∃ D>0,∀ v : ℝ,0<v → v≤1 →
          let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
          MemLp ζ (p:ℝ≥0∞) η ∧ eLpNorm ζ (p:ℝ≥0∞) η≤ENNReal.ofReal (D*Real.sqrt v)) ∧
        (∀ n x,let a := ginibreAngularIncrementWeight (‖a n‖^2)
          ginibreCyclicCoordinateTransfer (finRotate (l n+1)).symm a (1-a) (Z n x)=
            ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
        (∀ n x i,‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤
          C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖) i) ∧
        Tendsto (fun n ↦ (ν n).real {x | ginibreOrderedFinProduct
          (crossoverCompactDecodedChartIncrements (Z n x))≠1}) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,(Y n x i).trace.re^2) (ν n) ∧
          (∫ x,∑ i,(Y n x i).trace.re^2 ∂ν n)≤D₀) ∧
        ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e<‖P n x-c‖}) atTop (𝓝 0)) ∧
      CrossoverTendstoInProbability ν U (crossoverCompactLogAmplitudeLimit (k+1) T S (‖a₀‖^2)) ∧
      (∀ n,Measurable (w n)) ∧
      (∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧ (∫ x,(w n x)^2 ∂ν n)≤D) ∧
      ∀ e>0,Tendsto (fun n ↦ ∫ x in {x | e<‖P n x-c‖},w n x ∂ν n) atTop (𝓝 0) := by
  intro l ν anchor hAnchor R V A B
  let q n := ‖a n‖^2
  let q₀ := ‖a₀‖^2
  let qMax := 1-δ
  have hq : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hqMax₀ : 0≤qMax := by unfold qMax; linarith
  have hqMax₁ : qMax<1 := by unfold qMax; linarith
  have hq₀ : q₀∈Icc (0:ℝ) qMax := ⟨sq_nonneg _,by unfold q₀ qMax; linarith⟩
  have hRange n : q n∈Icc (0:ℝ) qMax := ⟨sq_nonneg _,by unfold q qMax; linarith [hBulk n]⟩
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ by unfold l; omega) hL
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    refine hTime.congr fun n ↦ ?_
    unfold l
    push_cast
    ring
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let s := min 1 (Real.pi/(((k+1:ℕ):ℝ)+1))
  have hs : 0<s := lt_min zero_lt_one (div_pos Real.pi_pos (by positivity))
  obtain ⟨e,ζ,Z,m,C,D₀,c,he,_,hζ,hZ,hm₀,hm,hC,hD₀,hHerm,hLog,hZero,hNorm,hMom,hTr,hMem,hClosed,hTrace,hInt,hMean⟩ :=
    exists_tendsto_integral_norm_crossoverBulkPhysicalCompactTrace_decoded_with_moments (k:=k)
      hδ hδ₁ a a₀ ha hA hBulk zero_lt_one hs hT l hl t ht ht₀ hTime' anchor hAnchor R V A B
  obtain ⟨e₁,ζ₁,he₁,_,_,hLog₁,_,Z₁,_,hTr₁,_,_,m₁,C₁,hm₁₀,hm₁,hC₁,hMem₁,hAmp₁,_⟩ :=
    exists_tendsto_crossoverCompactBridge_logLikelihood_on_radius (k+1) (Nat.succ_pos _)
      hT hqMax₀ hqMax₁ (RMax:=1) zero_lt_one L t W q ht ht₀ (fun n ↦ (hW n).le)
      hTime hL hWidth hHeatScale hq hRange hq₀
  have hAmp := CrossoverTendstoInProbability.compactChartLogAmplitude_congr (k+1) (Nat.succ_pos _)
    hT hqMax₀ hqMax₁ l hl t W q ht ht₀ hTime' hRange ζ₁ ζ Z₁ Z he₁ he
    hm₁₀.le hm₁ hC₁ hm₀ hm hC (fun u hu ↦ (hLog₁ u hu).1) (fun u hu ↦ (hLog u hu).1)
    hTr₁ hTr hMem₁ hMem hAmp₁
  obtain ⟨ε,D,hε,hεe,hD,hSq⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    (k+1) (Nat.succ_pos _) hT hqMax₀ hqMax₁ hm₀ hm hC he
    l t W q ht ht₀ hW hTime' hl hWidth hHeatScale hRange ζ hζ hHerm hLog Z hZ hTr hMem
  obtain ⟨hH,hW₂⟩ := hSq ε hε le_rfl
  refine ⟨ε,ζ,Z,c,D,hε,hζ,hZ,hD.le,?_⟩
  intro U H w Y P
  have hU n : Measurable (U n) := measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) (q n)
    (Z n) (fun x ↦ ζ ∘ x) id (hZ n)
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id (hTr n)
  have hw n : Measurable (w n) := (hU n).exp.indicator (hH n)
  have hw₀ (n : ℕ) (x : J[l n]→G) : 0≤w n x :=
    Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x
  have hProb := tendsto_measureReal_norm_of_tendsto_integral_norm ν (fun n x ↦ P n x-c)
    (hInt.mono fun _ hn ↦ (hn.sub (integrable_const _)).norm) hMean
  refine ⟨⟨e,m,C,D₀,he,hεe,hm₀,hm,hC,hD₀,hLog,hZero,hHerm,
    (fun u ↦ (hNorm u).trans (min_le_left _ _)),(fun u ↦ (hNorm u).trans (min_le_right _ _)),
    hMom,hTr,hMem,hClosed,hTrace,hProb⟩,
    hAmp,hw,hW₂,fun e he₀ ↦ ?_⟩
  exact tendsto_integral_crossoverSource_weighted_event_zero ν w hw hw₀ (fun n ↦ {x | e<‖P n x-c‖})
    hD.le hW₂ (hProb e he₀)

theorem exists_crossoverBulkPhysicalCompactTrace_actualLikelihood
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n,δ≤1-‖a n‖^2)
    {T S : ℝ} (hT : 0<T) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hTime : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T))
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hHeatScale : ∀ n,W n*(1-‖a n‖^2)/3=(2*t n)⁻¹) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    ∀ (anchor : ∀ n,(J[l n]→G)→G), (∀ n,Measurable (anchor n)) →
    ∀ (R V : ∀ n,(J[l n]→G)→J[l n]→M) (A B : ∀ n,(J[l n]→G)→J[l n]→Block),
    ∃ (ε : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (c : ℂ) (D : ℝ),
      0<ε ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧ 0≤D ∧
      let U n (x : J[l n]→G) := crossoverCompactChartLogAmplitude (t n) (W n) (‖a n‖^2)
        (Z n x) (ζ ∘ x) x
      let H n : Set (J[l n]→G) := {x | ∀ i,ginibreAngularStepEnergy (x i)<ε}
      let w n := (H n).indicator (Real.exp ∘ U n)
      let Y n (x : J[l n]→G) := crossoverCenterPhysicalAngularLog (anchor n x) (Z n x)
      let P n (x : J[l n]→G) := crossoverBulkPhysicalCompactTrace (a n) (R n x) (V n x)
        (Y n x) (A n x) (B n x)
      CrossoverTendstoInProbability ν U (crossoverCompactLogAmplitudeLimit (k+1) T S (‖a₀‖^2)) ∧
      (∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧ (∫ x,(w n x)^2 ∂ν n)≤D) ∧
      ∀ e>0,Tendsto (fun n ↦ ∫ x in {x | e<‖P n x-c‖},w n x ∂ν n) atTop (𝓝 0) := by
  intro l ν anchor hAnchor R V A B
  obtain ⟨ε,ζ,Z,c,D,hε,hζ,hZ,hD,_,hAmp,_,hSq,hTail⟩ :=
    exists_crossoverBulkPhysicalCompactTrace_actualLikelihood_with_reference (k:=k)
      hδ hδ₁ a a₀ ha hA hBulk hT L hL t W ht ht₀ hW hTime hWidth hHeatScale anchor hAnchor R V A B
  exact ⟨ε,ζ,Z,c,D,hε,hζ,hZ,hD,hAmp,hSq,hTail⟩

end NHBandPoisson
