module

public import NHBandPoisson.CrossoverCanonicalSchurEnergyTail
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The fourth integral of the canonical normalized determinant can
be evaluated in the Schur variable first. The absolute Schur tail
controls the complex truncation error on the joint product. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => (J→Matrix F F ℂ)
local notation "Y" => (J→ComplexUnitary F)
local notation "T" => (FlagLowerEntry (k+1)→ℂ)

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem lintegral_restrict_prod_sections {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B) [SFinite ν]
    {E : Set (A×B)} (hE : MeasurableSet E) {f : A×B→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in E, f p ∂μ.prod ν)=∫⁻ a, ∫⁻ b in (fun b ↦ (a,b)) ⁻¹' E, f (a,b) ∂ν ∂μ := by
  rw [← lintegral_indicator hE,lintegral_prod _ (hf.indicator hE).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  let E₀ := (fun b : B ↦ (a,b)) ⁻¹' E
  have hE₀ : MeasurableSet E₀ := hE.preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator hE₀]
  refine lintegral_congr fun b ↦ ?_
  by_cases hb : b∈E₀
  · rw [Set.indicator_of_mem (show (a,b)∈E from hb),Set.indicator_of_mem hb]
  · rw [Set.indicator_of_notMem (show (a,b)∉E from hb),Set.indicator_of_notMem hb]

set_option maxHeartbeats 2800000 in
theorem lintegral_ginibreCanonicalSchurEnergyTail_eq_joint
    (P : Measure Ω) (a : ℂ) (z : F→ℂ) {W : ℝ} (hW : 0≤W) (r : ℝ)
    (x : Ω→X) (s : Ω→R) (y : Ω→Y) (hx : Measurable x) (hs : Measurable s) (hy : Measurable y) :
    let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let G (p : Ω×T) := (c:ℂ)*ginibreCanonicalShiftedSchurIntegrand a z W (x p.1) (s p.1) (y p.1) p.2
    let E := {p : Ω×T | r≤W*ginibreRingPhysicalSchurCost (x p.1)
      (schurFlagUpperOfSpectral (fun i ↦ z i-a) p.2)}
    (∫⁻ p in E, ENNReal.ofReal ‖G p‖ ∂P.prod volume)=
      ∫⁻ u,ginibreCanonicalSchurEnergyTail a z W r (x u) (s u) (y u) ∂P := by
  intro c G E
  have hc₀ : 0≤(l+1:ℝ)*W/Real.pi := div_nonneg (mul_nonneg (by positivity) hW) Real.pi_pos.le
  have hc : 0≤c := pow_nonneg hc₀ _
  have hT : Measurable (schurFlagUpperOfSpectral (fun i ↦ z i-a) : T→Matrix F F ℂ) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((measurable_ginibreRingPhysicalSchurCost (k:=k) (l:=l)).comp
      ((hx.comp measurable_fst).prodMk (hT.comp measurable_snd)) |>.const_mul W)
  let f (p : Ω×T) := ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegrand a z W
    (x p.1) (s p.1) (y p.1) p.2‖
  have hf : Measurable f :=
    ((measurable_ginibreCanonicalShiftedSchurIntegrand (k:=k) (l:=l) a z W).comp
      (((hx.prodMk (hs.prodMk hy)).comp measurable_fst).prodMk measurable_snd)).norm.ennreal_ofReal
  have hNorm (p : Ω×T) : ENNReal.ofReal ‖G p‖=ENNReal.ofReal c*f p := by
    dsimp only [G,f]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,ENNReal.ofReal_mul hc]
  simp_rw [hNorm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_restrict_prod_sections P volume hE hf,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u ↦ ?_
  have hPref : ENNReal.ofReal c=(ENNReal.ofReal ((l+1:ℝ)*W/Real.pi))^
      (Fintype.card (FlagLowerEntry (k+1))) := ENNReal.ofReal_pow hc₀ _
  change ENNReal.ofReal c*(∫⁻ t in {t : T | r≤W*ginibreRingPhysicalSchurCost (x u)
    (schurFlagUpperOfSpectral (fun i ↦ z i-a) t)},f (u,t))=_
  rw [hPref]
  rfl

private theorem schur_fubini_of_joint_norm {T₀ : Type*} [MeasurableSpace T₀]
    (P : Measure Ω) [SFinite P] (ν : Measure T₀) [SFinite ν]
    (G : Ω×T₀→ℂ) (L : Ω→ℂ) (cost : Ω×T₀→ℝ) (tail : ℝ→ℝ≥0∞)
    (hG : Measurable G) (hCost : Measurable cost) (hNonneg : ∀ p,0≤cost p)
    (hRead : ∀ u, (∫ t,G (u,t) ∂ν)=L u)
    (hTail : ∀ r, (∫⁻ p in {p | r≤cost p},‖G p‖ₑ ∂P.prod ν)=tail r)
    (hFin : tail 0<⊤) :
    Integrable G (P.prod ν) ∧ Integrable L P ∧
    (∫ p,G p ∂P.prod ν)=(∫ u,L u ∂P) ∧
    ∀ r : ℝ, ENNReal.ofReal ‖(∫ u,L u ∂P)-(∫ p in {p | cost p<r},G p ∂P.prod ν)‖≤tail r := by
  have h₀ : {p | 0≤cost p}=univ := Set.eq_univ_of_forall hNonneg
  have hI : Integrable G (P.prod ν) := by
    refine ⟨hG.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    have h := hTail 0
    rw [h₀,Measure.restrict_univ] at h
    exact h ▸ hFin
  have hL : Integrable L P := hI.integral_prod_left.congr (ae_of_all P hRead)
  have hSwap : (∫ p,G p ∂P.prod ν)=(∫ u,L u ∂P) :=
    (integral_prod G hI).trans (integral_congr_ae (ae_of_all _ hRead))
  refine ⟨hI,hL,hSwap,?_⟩
  intro r
  let A := {p | cost p<r}
  have hA : MeasurableSet A := measurableSet_lt hCost measurable_const
  have hE : Aᶜ={p | r≤cost p} := by
    ext p
    change ¬cost p<r ↔ r≤cost p
    exact not_lt
  change ENNReal.ofReal ‖(∫ u,L u ∂P)-(∫ p in A,G p ∂P.prod ν)‖≤_
  rw [← hSwap,← integral_add_compl hA hI,add_sub_cancel_left,hE,← hTail r,ofReal_norm]
  exact enorm_integral_le_lintegral_enorm _

set_option maxHeartbeats 3200000 in
theorem ginibreCanonicalShiftedSchurIntegral_weighted_fubini_and_truncation
    (P : Measure Ω) [SFinite P] (a : ℂ) (z : F→ℂ) {W : ℝ} (hW : 0≤W)
    (x : Ω→X) (s : Ω→R) (y : Ω→Y) (w : Ω→ℂ)
    (hx : Measurable x) (hs : Measurable s) (hy : Measurable y) (hw : Measurable w)
    (hFin : (∫⁻ u,‖w u‖ₑ*ginibreCanonicalSchurEnergyTail a z W 0 (x u) (s u) (y u) ∂P)<⊤) :
    let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let G (p : Ω×T) := (c:ℂ)*ginibreCanonicalShiftedSchurIntegrand a z W (x p.1) (s p.1) (y p.1) p.2
    let L (u : Ω) := ginibreCanonicalShiftedSchurIntegral a z W (x u) (s u) (y u)
    Integrable (fun p ↦ w p.1*G p) (P.prod volume) ∧ Integrable (fun u ↦ w u*L u) P ∧
    (∫ p,w p.1*G p ∂P.prod volume)=(∫ u,w u*L u ∂P) ∧
    ∀ r : ℝ,
      let A := {p : Ω×T | W*ginibreRingPhysicalSchurCost (x p.1)
        (schurFlagUpperOfSpectral (fun i ↦ z i-a) p.2)<r}
      ENNReal.ofReal ‖(∫ u,w u*L u ∂P)-(∫ p in A,w p.1*G p ∂P.prod volume)‖≤
        ∫⁻ u,‖w u‖ₑ*ginibreCanonicalSchurEnergyTail a z W r (x u) (s u) (y u) ∂P := by
  intro c G L
  let cost (p : Ω×T) := W*ginibreRingPhysicalSchurCost (x p.1)
    (schurFlagUpperOfSpectral (fun i ↦ z i-a) p.2)
  let M (r : ℝ) (u : Ω) := ginibreCanonicalSchurEnergyTail a z W r (x u) (s u) (y u)
  let w₀ (u : Ω) := ‖w u‖ₑ
  have hw₀ : Measurable w₀ := hw.enorm
  have hCost : Measurable cost := by
    have hT : Measurable (schurFlagUpperOfSpectral (fun i ↦ z i-a) : T→Matrix F F ℂ) :=
      continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id)
    exact ((measurable_ginibreRingPhysicalSchurCost (k:=k) (l:=l)).comp
      ((hx.comp measurable_fst).prodMk (hT.comp measurable_snd))).const_mul W
  let ψ : Ω→X×R×Y := fun u ↦ (x u,s u,y u)
  have hψ : Measurable ψ := hx.prodMk (hs.prodMk hy)
  have hM (r : ℝ) : Measurable (M r) := by
    change Measurable ((fun q : X×R×Y ↦ ginibreCanonicalSchurEnergyTail a z W r q.1 q.2.1 q.2.2) ∘ ψ)
    exact (measurable_ginibreCanonicalSchurEnergyTail (k:=k) (l:=l) a z W r).comp hψ
  have hG : Measurable G := ((measurable_ginibreCanonicalShiftedSchurIntegrand (k:=k) (l:=l) a z W).comp
    ((hψ.comp measurable_fst).prodMk measurable_snd)).const_mul _
  have hRead (u : Ω) : (∫ t,w u*G (u,t))=w u*L u := by
    rw [integral_const_mul]
    congr 1
    unfold L ginibreCanonicalShiftedSchurIntegral
    exact integral_const_mul _ _
  have hTail (r : ℝ) :
      (∫⁻ p in {p : Ω×T | r≤cost p},‖w p.1*G p‖ₑ ∂P.prod volume)=∫⁻ u,w₀ u*M r u ∂P := by
    let E := {p : Ω×T | r≤cost p}
    have hE : MeasurableSet E := measurableSet_le measurable_const hCost
    have he := lintegral_ginibreCanonicalSchurEnergyTail_eq_joint (P.withDensity w₀) a z hW r x s y hx hs hy
    change (∫⁻ p in E,ENNReal.ofReal ‖G p‖ ∂(P.withDensity w₀).prod volume)=_ at he
    simp only [ofReal_norm] at he
    have hwProd : Measurable (fun p : Ω×T ↦ w₀ p.1) := hw₀.comp measurable_fst
    rw [prod_withDensity_left hw₀,setLIntegral_withDensity_eq_setLIntegral_mul _
      hwProd hG.enorm hE,lintegral_withDensity_eq_lintegral_mul _ hw₀ (hM r)] at he
    simp only [enorm_mul]
    exact he
  exact schur_fubini_of_joint_norm P volume _ _ cost (fun r ↦ ∫⁻ u,w₀ u*M r u ∂P)
    ((hw.comp measurable_fst).mul hG) hCost
    (fun p ↦ mul_nonneg hW (ginibreRingPhysicalSchurCost_nonneg (x p.1) _)) hRead hTail hFin

theorem ginibreCanonicalShiftedSchurIntegral_fubini_and_truncation
    (P : Measure Ω) [SFinite P] (a : ℂ) (z : F→ℂ) {W : ℝ} (hW : 0≤W)
    (x : Ω→X) (s : Ω→R) (y : Ω→Y) (hx : Measurable x) (hs : Measurable s) (hy : Measurable y)
    (hFin : (∫⁻ u,ginibreCanonicalSchurEnergyTail a z W 0 (x u) (s u) (y u) ∂P)<⊤) :
    let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let G (p : Ω×T) := (c:ℂ)*ginibreCanonicalShiftedSchurIntegrand a z W (x p.1) (s p.1) (y p.1) p.2
    let L (u : Ω) := ginibreCanonicalShiftedSchurIntegral a z W (x u) (s u) (y u)
    Integrable G (P.prod volume) ∧ Integrable L P ∧
    (∫ p,G p ∂P.prod volume)=(∫ u,L u ∂P) ∧
    ∀ r : ℝ,
      let A := {p : Ω×T | W*ginibreRingPhysicalSchurCost (x p.1)
        (schurFlagUpperOfSpectral (fun i ↦ z i-a) p.2)<r}
      ENNReal.ofReal ‖(∫ u,L u ∂P)-(∫ p in A,G p ∂P.prod volume)‖≤
        ∫⁻ u,ginibreCanonicalSchurEnergyTail a z W r (x u) (s u) (y u) ∂P := by
  simpa only [enorm_one,one_mul] using
    ginibreCanonicalShiftedSchurIntegral_weighted_fubini_and_truncation P a z hW x s y (fun _ ↦ 1)
      hx hs hy measurable_const (by simpa only [enorm_one,one_mul] using hFin)

end NHBandPoisson
