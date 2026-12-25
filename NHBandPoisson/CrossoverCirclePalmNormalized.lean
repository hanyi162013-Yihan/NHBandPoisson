module

public import NHBandPoisson.CrossoverCirclePalmProfileMass

/-! The normalized conditional location density after translating
the first winding mark to the origin. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local notation "Z" => P × (A × A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverCirclePalmNormalizedDensity (T : ℝ) (f : P) (p q x : A) : ℝ :=
  crossoverCirclePalmDensity T f p q x / (∫ y : A,crossoverCirclePalmDensity T f p q y ∂H)

theorem measurable_crossoverCirclePalmNormalizedDensity (T : ℝ) :
    Measurable (fun z : Z×A ↦ crossoverCirclePalmNormalizedDensity T z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have h := measurable_crossoverCirclePalmDensity T
  exact h.div ((h.stronglyMeasurable.integral_prod_right' (ν:=H)).measurable.comp measurable_fst)

theorem crossoverCirclePalmNormalizedDensity_eq_profile (T : ℝ) (f : P) (p q x : A) :
    crossoverCirclePalmNormalizedDensity T f p q x =
      crossoverRankOnePalmProfile T (f,(p,q)) (crossoverRankOneMarkTimeIco x) := by
  let S := f+crossoverBridgeDrift T (crossoverRankOneMarkTimeIco p) (crossoverRankOneMarkTimeIco q)
  let G := exponentialPath 1 S
  let N := ∫ x : A,crossoverCirclePalmDensity T f p q x ∂H
  have hG (x : A) : G (crossoverRankOneMarkTimeIco x)=crossoverCirclePalmDensity T f p q x := by
    rw [exponentialPath_apply,one_mul]
    rfl
  have hN : unitIntervalPathMean G=N := by
    rw [unitIntervalPathMean_eq_integral_crossoverRankOneMarkTimeIco]
    simp_rw [hG]
    rfl
  unfold crossoverRankOnePalmProfile
  rw [crossoverBridgeDrift_crossoverRankOneMarkTimes]
  change crossoverCirclePalmDensity T f p q x/N =
    (unitIntervalPathMean G)⁻¹*G (crossoverRankOneMarkTimeIco x)
  rw [hN,hG,div_eq_inv_mul]

theorem crossoverCirclePalmNormalizedDensity_pos (T : ℝ) (f : P) (p q x : A) :
    0<crossoverCirclePalmNormalizedDensity T f p q x := by
  rw [crossoverCirclePalmNormalizedDensity_eq_profile]
  exact unitIntervalNormalizedExponentialPath_pos _ _ _

theorem integrable_crossoverCirclePalmNormalizedDensity (T : ℝ) (f : P) (p q : A) :
    Integrable (crossoverCirclePalmNormalizedDensity T f p q) H := by
  let F := crossoverRankOnePalmProfile T (f,(p,q))
  have h : Measurable (crossoverCirclePalmNormalizedDensity T f p q) :=
    (measurable_crossoverCirclePalmNormalizedDensity T).comp
      ((measurable_const (a:=(f,(p,q)))).prodMk measurable_id)
  exact (integrable_const (μ:=H) ‖F‖).mono' h.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [crossoverCirclePalmNormalizedDensity_eq_profile]
      exact ContinuousMap.norm_coe_le_norm F _)

theorem integral_crossoverCirclePalmNormalizedDensity (T : ℝ) (f : P) (p q : A) :
    (∫ y : A,crossoverCirclePalmNormalizedDensity T f p q y ∂H)=1 := by
  simp_rw [crossoverCirclePalmNormalizedDensity_eq_profile,
    ← unitIntervalPathMean_eq_integral_crossoverRankOneMarkTimeIco]
  exact unitIntervalPathMean_normalizedExponentialPath _ _

def crossoverAnchoredPalmNormalizedDensity (T : ℝ) (f : P) (s y : A) : ℝ :=
  let G (x : A) := crossoverAnchoredPalmDensity T (crossoverRankOneMarkTimeIco s) f
    (crossoverRankOneMarkTimeIco x)
  G y / ∫ x : A,G x ∂H

theorem measurable_crossoverAnchoredPalmNormalizedDensity (T : ℝ) :
    Measurable (fun z : (P×A)×A ↦ crossoverAnchoredPalmNormalizedDensity T z.1.1 z.1.2 z.2) := by
  let m := crossoverRankOneMarkTimeIco
  let G (z : (P×A)×A) := crossoverAnchoredPalmDensity T (m z.1.2) z.1.1 (m z.2)
  have hm : Measurable (fun x : A ↦ (m x:ℝ)) :=
    measurable_subtype_coe.comp measurable_crossoverRankOneMarkTimeIco
  have hE : Measurable (fun z : (P×A)×A ↦ z.1.1 (m z.2)) :=
    continuous_eval.measurable.comp (measurable_fst.fst.prodMk
      (measurable_crossoverRankOneMarkTimeIco.comp measurable_snd))
  have hK : Measurable (fun z : (P×A)×A ↦ unitIntervalBridgeCovarianceKernel (m z.2) (m z.1.2)) :=
    continuous_unitIntervalBridgeCovarianceKernel.measurable.comp
      ((hm.comp measurable_snd).prodMk (hm.comp measurable_fst.snd))
  have hG : Measurable G := by
    have hPro (x : A) : projIcc (0:ℝ) 1 zero_le_one (m x) = m x :=
      projIcc_of_mem _ (m x).property
    unfold G crossoverAnchoredPalmDensity
    simp_rw [hPro]
    exact Real.continuous_exp.measurable.comp (hE.sub (hK.const_mul T))
  exact hG.div ((hG.stronglyMeasurable.integral_prod_right' (ν:=H)).measurable.comp measurable_fst)

theorem crossoverCirclePalmNormalizedDensity_translate (T : ℝ) (f : P) (hf : f 1=f 0)
    (p q y : A) :
    crossoverCirclePalmNormalizedDensity T f p q (p+y) =
      crossoverAnchoredPalmNormalizedDensity T
        (crossoverReanchorBridge (crossoverRankOneMarkTimeIco p) f) (q-p) y := by
  let r := crossoverRankOneMarkTimeIco p
  let v := crossoverRankOneMarkTimeIco q
  let M := Real.exp (f r+crossoverBridgeDrift T r v r)
  let G (x : A) := crossoverAnchoredPalmDensity T (crossoverRankOneMarkTimeIco (q-p))
    (crossoverReanchorBridge r f) (crossoverRankOneMarkTimeIco x)
  let D := crossoverCirclePalmDensity T f p q
  have he (x : A) : D (p+x)=M*G x := crossoverCirclePalmDensity_translate T f hf p q x
  have hDen : (∫ x : A,D x ∂H)=M*∫ x : A,G x ∂H := by
    rw [← integral_add_left_eq_self (μ:=H) (f:=D) p]
    simp_rw [he]
    rw [integral_const_mul]
  change D (p+y)/(∫ x : A,D x ∂H)=G y/(∫ x : A,G x ∂H)
  rw [he,hDen,mul_div_mul_left _ _ (Real.exp_ne_zero _)]

end NHBandPoisson
