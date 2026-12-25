module

public import NHBandPoisson.CrossoverCenterRetainedReferenceTails
public import NHBandPoisson.CrossoverCenterWishartTiltIntegral

/-! Product normalization and tightness for the reference measures
with the remaining rank determinant tilt. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "R[" k "," l "]" => (J[l]→Matrix F[k] F[k] ℂ)
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

theorem crossoverCenterReferenceProduct_withDensity_rankDet
    {A Ω X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace X]
    (η : Measure A) (ν : Measure Ω) (Q : Measure X) [SFinite η] [SFinite ν] [SFinite Q] (k l W : ℕ) :
    let ρ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let d := crossoverCenterWishartFieldDetPower (J:=J[l]) (k:=k+1) (k+1)
    let a := ∫⁻ u,d u ∂ρ
    0<a → a<⊤ →
    (η.prod ((ν.prod ρ).prod Q)).withDensity (fun z ↦ d z.2.1.2) =
      a • (η.prod ((ν.prod (crossoverCenterWishartRadialTilt k l W)).prod Q)) := by
  intro ρ d a ha ha'
  let ρ' := crossoverCenterWishartRadialTilt k l W
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : IsProbabilityMeasure ρ' := isProbabilityMeasure_crossoverCenterWishartRadialTilt k l W
  have hd : Measurable d := measurable_crossoverCenterWishartFieldDetPower _
  have hρ : a • ρ' = ρ.withDensity d := by
    change a • (if 0 < a ∧ a < ⊤ then a⁻¹ • ρ.withDensity d else ρ) = _
    rw [ite_eq_left ⟨ha,ha'⟩,smul_smul,ENNReal.mul_inv_cancel ha.ne' ha'.ne,one_smul]
  rw [← Measure.prod_smul_right,← Measure.prod_smul_left,← Measure.prod_smul_right,hρ,
    prod_withDensity_right hd]
  let u (p : Ω×R[k,l]) := d p.2
  have hu : Measurable u := hd.comp measurable_snd
  rw [prod_withDensity_left hu]
  exact (prod_withDensity_right ((hu.comp measurable_fst) :
    Measurable (fun p : (Ω×R[k,l])×X ↦ u p.1))).symm

theorem integral_crossoverCenterReferenceProduct_rankDet_on
    {A Ω X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace X]
    (η : Measure A) (ν : Measure Ω) (Q : Measure X) [SFinite η] [SFinite ν] [SFinite Q] (k l W : ℕ) :
    let ρ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let d := crossoverCenterWishartFieldDetPower (J:=J[l]) (k:=k+1) (k+1)
    let a := ∫⁻ u,d u ∂ρ
    0<a → a<⊤ →
    ∀ (S : Set (A×((Ω×R[k,l])×X))), MeasurableSet S → ∀ f : A×((Ω×R[k,l])×X)→ℂ,
    (∫ z in S,(d z.2.1.2).toReal • f z ∂η.prod ((ν.prod ρ).prod Q)) =
      a.toReal • ∫ z in S,f z ∂η.prod ((ν.prod (crossoverCenterWishartRadialTilt k l W)).prod Q) := by
  intro ρ d a ha ha' S hS f
  let m := η.prod ((ν.prod ρ).prod Q)
  let m' := η.prod ((ν.prod (crossoverCenterWishartRadialTilt k l W)).prod Q)
  let d₀ (z : A×((Ω×R[k,l])×X)) := d z.2.1.2
  have hd : Measurable d₀ :=
    (measurable_crossoverCenterWishartFieldDetPower _).comp measurable_snd.fst.snd
  have hdF : ∀ᵐ z ∂m.restrict S,d₀ z<⊤ := .of_forall fun z ↦
    (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top).lt_top
  have hEq : m.withDensity d₀=a • m' :=
    crossoverCenterReferenceProduct_withDensity_rankDet η ν Q k l W ha ha'
  change (∫ z in S,(d₀ z).toReal • f z ∂m) = a.toReal • ∫ z in S,f z ∂m'
  rw [← integral_withDensity_eq_integral_toReal_smul hd hdF,← restrict_withDensity hS,
    hEq,Measure.restrict_smul,integral_smul_measure]

theorem restrict_crossoverCenterReferenceProduct
    {A Ω R X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace X]
    (η : Measure A) (ν : Measure Ω) (ρ : Measure R) (Q : Measure X)
    [SFinite η] [SFinite ν] [SFinite ρ] [SFinite Q] (Sr : Set R) (Sx : Set X) :
    (η.prod ((ν.prod ρ).prod Q)).restrict ((univ : Set A)×ˢ(((univ : Set Ω)×ˢSr)×ˢSx)) =
      η.prod ((ν.prod (ρ.restrict Sr)).prod (Q.restrict Sx)) := by
  symm
  calc
    _ = (η.restrict univ).prod (((ν.restrict univ).prod (ρ.restrict Sr)).prod (Q.restrict Sx)) := by
      simp only [Measure.restrict_univ]
    _ = _ := by rw [Measure.prod_restrict (μ:=ν),Measure.prod_restrict (ν:=Q),Measure.prod_restrict]

def crossoverCenterRetainedFrameDomain (k l : ℕ) (β H : ℝ) : Set X[k,l] :=
  ginibreFrameClippingBox β ∩
    {x | ∀ i,max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H}

theorem measurableSet_crossoverCenterRetainedFrameDomain (k l : ℕ) (β H : ℝ) :
    MeasurableSet (crossoverCenterRetainedFrameDomain k l β H) := by
  have h := (measurableSet_crossoverSpatialAnchoredHeightBad k l H).compl
  refine (measurableSet_ginibreFrameClippingBox β).inter ?_
  convert h using 1
  ext x
  simp only [mem_ofPred_eq,mem_compl_iff,not_exists,not_lt]

set_option maxHeartbeats 4400000 in
theorem exists_eventually_crossoverCenterReferenceProduct_retained_exception
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hW : ∀ n,0<W n) (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    {C : ℝ≥0∞} (hC : C≠⊤) {p : ℝ} (hp : 0<p) :
    ∃ H>0,∀ H'≥H,∀ β>0,∀ r>0,
    ∀ {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
      [∀ n,SFinite (ν n)], (∀ᶠ n in atTop,ν n univ≤C) →
      ∀ᶠ n in atTop,
        let Q := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
        let φ := crossoverCenterWishartRadialTilt k (l n) (W n)
        let Sx := crossoverCenterRetainedFrameDomain k (l n) β H'
        let Sr := crossoverCenterRetainedWishartDomain k (l n) r
        (((ν n).prod φ).prod Q) (((univ : Set (Ω n))×ˢSr)×ˢSx)ᶜ ≤ ENNReal.ofReal p := by
  let e := p/(3*(C.toReal+1))
  have he : 0<e := by positivity
  have hBudget : C*ENNReal.ofReal e≤ENNReal.ofReal (p/3) := by
    rw [← ENNReal.ofReal_toReal hC,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    calc
      C.toReal*e ≤ (C.toReal+1)*e := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ = p/3 := by unfold e; field_simp
  obtain ⟨H,hH,hTube⟩ := exists_trueFrame_anchoredPrefix_height_tube
    k (fun _ ↦ 0) (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hl hW hWidth hτ hRatio he
  refine ⟨H,hH,?_⟩
  intro H' hHH β hβ r hr Ω hΩ ν hν hMass
  have hX := tendsto_crossoverCenterFrame_clippingBox_exception k l W hl hW hWidth hτ hβ hRatio
  have hR := tendsto_crossoverCenterWishartRadialTilt_retained_exception k l W hW hWidth hr hRatio
  have heE := ENNReal.ofReal_pos.mpr he
  filter_upwards [hTube,hX.eventually_le_const heE,hR.eventually_le_const heE,hMass]
    with n hHn hXn hRn hMn
  intro Q φ Sx Sr
  let B := {x : X[k,l n] | ∃ i,H<max ‖ginibreFrameAnchoredPrefix x i‖
        ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖}
  let C₀ := (ginibreFrameClippingBox β : Set X[k,l n])ᶜ
  let M := ((ν n).prod φ).prod Q
  let S₁ := (univ : Set (Ω n×R[k,l n]))×ˢB
  let S₂ := (univ : Set (Ω n×R[k,l n]))×ˢC₀
  let S₃ := ((univ : Set (Ω n))×ˢSrᶜ)×ˢ(univ : Set X[k,l n])
  let : IsProbabilityMeasure φ := isProbabilityMeasure_crossoverCenterWishartRadialTilt k (l n) (W n)
  let : IsFiniteMeasure Q := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have hx : (((univ : Set (Ω n))×ˢSr)×ˢSx)ᶜ ⊆ (S₁∪S₂)∪S₃ := by
    intro z hz
    by_contra h
    apply hz
    refine ⟨⟨mem_univ _,?_⟩,?_,?_⟩
    · by_contra hSr
      exact h (Or.inr ⟨⟨mem_univ _,hSr⟩,mem_univ _⟩)
    · by_contra hBox
      exact h (Or.inl (Or.inr ⟨mem_univ _,hBox⟩))
    · intro i
      apply le_of_not_gt
      intro hi
      exact h (Or.inl (Or.inl ⟨mem_univ _,⟨i,hHH.trans_lt hi⟩⟩))
  have hM₁ : M S₁≤C*ENNReal.ofReal e := by
    unfold M S₁
    rw [Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=φ),mul_one]
    exact mul_le_mul' hMn hHn
  have hM₂ : M S₂≤C*ENNReal.ofReal e := by
    unfold M S₂
    rw [Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=φ),mul_one]
    exact mul_le_mul' hMn hXn
  have hM₃ : M S₃≤C*ENNReal.ofReal e := by
    unfold M S₃
    rw [Measure.prod_prod,Measure.prod_prod]
    exact (mul_le_mul' (mul_le_mul' hMn hRn)
      (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)).trans_eq (mul_one _)
  exact (measure_mono hx).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add (hM₁.trans hBudget) (hM₂.trans hBudget)))
      (hM₃.trans hBudget)).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring)))

end NHBandPoisson
