module

public import NHBandPoisson.CrossoverPhysicalSchurEnergyTail
public import NHBandPoisson.GinibreCanonicalSchurIntegrand
public import NHBandPoisson.GinibrePhysicalFrameEnvelopeMoments

/-! The Gaussian tail bound for the actual canonical positive frame.
The tail mass is measurable in the exterior variables. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "Y[" k "," l "]" => (J[l]→ComplexUnitary (F[k]))
local notation "T[" k "]" => (FlagLowerEntry (k+1)→ℂ)

def ginibreCanonicalSchurEnergyTail {k l : ℕ} (a : ℂ) (z : F[k]→ℂ) (W r : ℝ)
    (x : X[k,l]) (S : S[k,l]) (Y : Y[k,l]) : ℝ≥0∞ :=
  let E := {t : T[k] | r≤W*ginibreRingPhysicalSchurCost x (schurFlagUpperOfSpectral (fun i ↦ z i-a) t)}
  (ENNReal.ofReal ((l+1:ℝ)*W/Real.pi))^(Fintype.card (FlagLowerEntry (k+1)))*
    ∫⁻ t in E, ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegrand a z W x S Y t‖

set_option maxHeartbeats 2500000 in
theorem measurable_ginibreCanonicalSchurEnergyTail {k l : ℕ} (a : ℂ) (z : F[k]→ℂ) (W r : ℝ) :
    Measurable (fun p : X[k,l]×S[k,l]×Y[k,l] ↦ ginibreCanonicalSchurEnergyTail a z W r p.1 p.2.1 p.2.2) := by
  let Ω := X[k,l]×S[k,l]×Y[k,l]
  let T₀ (t : T[k]) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
  let cost (p : Ω×T[k]) := W*ginibreRingPhysicalSchurCost p.1.1 (T₀ p.2)
  let D := {p : Ω×T[k] | r≤cost p}
  let f (p : Ω×T[k]) := ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegrand a z W
    p.1.1 p.1.2.1 p.1.2.2 p.2‖
  have hT : Measurable T₀ := continuous_schurFlagUpperOfSpectral.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hcost : Measurable cost :=
    ((measurable_ginibreRingPhysicalSchurCost (k:=k) (l:=l)).comp
      ((measurable_fst.comp measurable_fst).prodMk (hT.comp measurable_snd))).const_mul W
  have hD : MeasurableSet D := measurableSet_le measurable_const hcost
  have hf : Measurable f :=
    (measurable_ginibreCanonicalShiftedSchurIntegrand (k:=k) (l:=l) a z W).norm.ennreal_ofReal
  have hI : Measurable (fun p : Ω ↦ ∫⁻ t, D.indicator f (p,t)) :=
    (hf.indicator hD).lintegral_prod_right'
  let c₀ := (ENNReal.ofReal ((l+1:ℝ)*W/Real.pi))^(Fintype.card (FlagLowerEntry (k+1)))
  suffices (fun p : Ω ↦ ginibreCanonicalSchurEnergyTail a z W r p.1 p.2.1 p.2.2)=
      (fun p : Ω ↦ c₀*∫⁻ t, D.indicator f (p,t)) by
    rw [this]
    exact hI.const_mul c₀
  funext p
  let E := {t : T[k] | r≤cost (p,t)}
  change c₀*(∫⁻ t in E, f (p,t))=c₀*(∫⁻ t, D.indicator f (p,t))
  apply congrArg (c₀*·)
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (hcost.comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_indicator hE]
  apply lintegral_congr
  intro t
  by_cases ht : t∈E
  · rw [Set.indicator_of_mem (show (p,t)∈D from ht),Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem (show (p,t)∉D from ht),Set.indicator_of_notMem ht]

set_option maxHeartbeats 4200000 in
theorem exists_ginibreCanonicalSchurEnergyTail_le (k : ℕ) {δ β τ R₀ D : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hβ : 0≤β) (hτ : 0≤τ) (hR₀ : 0≤R₀) (hD : 0≤D) :
    ∃ b : ℕ, 0<b ∧ ∃ d K K₄ : ℝ, 0<d ∧ 0≤K ∧ 0≤K₄ ∧
    ∀ {l : ℕ}, 3≤l+1 → b≤l+1 →
    ∀ (x : X[k,l]), x∈ginibreFrameClippingBox β →
    (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
    ∀ a : ℂ, δ≤1-‖a‖^2 →
    ∀ z : F[k]→ℂ, (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
    ∀ (S : S[k,l]) (Y : Y[k,l]),
    (∀ i, ‖ginibrePhysicalFrameBackward x i-1‖≤d ∧ ‖ginibrePhysicalFrameForward x i-1‖≤d ∧ ‖S i-1‖≤d) →
    (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
    ∀ (Z : M[k]) (ε W : ℝ), 0<W → (l+1:ℝ)/W≤D → ε^2=((l+1:ℝ)*W)⁻¹ →
    ginibreHilbertSchmidtSq Z≤R₀ → Matrix.diagonal z=a • (1:M[k])+(ε:ℂ) • Z →
    let R (i : J[l]) := S i-ginibreRingRadialShift z Y i
    let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Y a
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let j := ginibreFrameTangentGreedyIntervalCount τ x
    let X₄ := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
    ∀ r : ℝ, ginibreCanonicalSchurEnergyTail a z W r x S Y≤
      ENNReal.ofReal (Real.exp (K+R₀/8-r/4))*
        ENNReal.ofReal (ginibrePhysicalSchurFrameEnvelope x*‖G.det/G₀.det‖*
          Real.exp (K*(j:ℝ)+K₄*W*X₄)) := by
  obtain ⟨b,hb,d,K,K₄,hd,hK,hK₄,H⟩ :=
    exists_lintegral_ginibrePhysicalSchurEnergyTail_le k hδ hδ' hβ hτ hR₀ hD
  refine ⟨b,hb,d,K,K₄,hd,hK,hK₄,?_⟩
  intro l hL hbL x hx hSmall a ha z hz S Y hField hY Z ε W hW hh hε hZ hDiag R G G₀ j X₄ r
  let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let Q := ginibreGramBlockAmplitude B
  let U := ginibreGramBlockComplement B
  obtain ⟨hU,hQU,hDet,hGram⟩ := ginibreCanonicalConeFrame_aligned (k:=k) (l:=l) x
  have h := H hL hbL x hx hSmall (ginibrePhysicalSchurHeight_pos x)
    (norm_ginibreFramePhysicalPrefix_le_polynomial x) a ha z hz S Y hField hY Z ε W hW hh hε hZ hDiag
    Q U hU hQU hDet hGram r
  unfold ginibreCanonicalSchurEnergyTail
  simp only [ginibreCanonicalShiftedSchurIntegrand,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤ginibreRingPhysicalSchurTriangularWeight _ _ _ _ _ from Real.exp_nonneg _)]
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply congrArg ENNReal.ofReal
  unfold ginibrePhysicalSchurFrameEnvelope
  let J₀ := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖
  let A₀ := (2*(ginibrePhysicalSchurHeight x)^2)^(Fintype.card (FlagLowerEntry (k+1)))
  change J₀*‖G.det/G₀.det‖*Real.exp (K*(1+(j:ℝ))+R₀/8+K₄*W*X₄-r/4)*A₀=
    Real.exp (K+R₀/8-r/4)*(J₀*A₀*‖G.det/G₀.det‖*Real.exp (K*(j:ℝ)+K₄*W*X₄))
  have he : K*(1+(j:ℝ))+R₀/8+K₄*W*X₄-r/4=(K+R₀/8-r/4)+(K*(j:ℝ)+K₄*W*X₄) := by ring
  rw [he,Real.exp_add (K+R₀/8-r/4) (K*(j:ℝ)+K₄*W*X₄)]
  ring

end NHBandPoisson
