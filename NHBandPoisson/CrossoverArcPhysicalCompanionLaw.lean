module

public import NHBandPoisson.CrossoverArcJointCompanionTransfer
public import NHBandPoisson.CrossoverArcPhysicalBackgroundLaw

/-! The actual Gaussian background and microscopic radial determinant have
a joint law at fixed winding. Its limit retains the continuum dependence
of the determinant on the two Brownian paths. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I" => (ℝ×P)×(ℝ×P)
local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

def crossoverArcGaussianCompanionCoordinates {l : ℕ} (W : ℝ) (x : Ω[l]) :
    RingIncrements (l+1) × (Fin (l+1)→ℝ) :=
  (⟨crossoverRankOneScalarReference 0 W x.1,sum_crossoverRankOneScalarReference 0 W x.1⟩,x.2)

theorem continuous_crossoverArcGaussianCompanionCoordinates {l : ℕ} (W : ℝ) :
    Continuous (crossoverArcGaussianCompanionCoordinates (l:=l) W) :=
  (((continuous_crossoverRankOneScalarReference 0 W).subtype_mk (sum_crossoverRankOneScalarReference 0 W)).comp
    continuous_fst).prodMk continuous_snd

def crossoverArcPhysicalCompanionPair {l : ℕ} (k : ℕ) (m : ℤ) (w : ℂ) (d : ℝ)
    (a : Fin (l+1)→ℂ) (x : Ω[l]) : ℂ × ℂ :=
  let W := (k+1:ℝ)
  ((crossoverArcPhysicalBackgroundPathPair k m x).1,
    crossoverArcCenterCompanionReferenceValue k W w d m a (crossoverArcGaussianCompanionCoordinates W x))

theorem exists_tendsto_crossoverArcPhysicalCompanion_jointLaw_allMarks_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance zero_lt_one le_rfl q)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/2)
    let z := crossoverReferenceLowerAngularLimit 0 τ
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (Real.exp z*c)) ∧
      ∀ (w : ℂ) (d : ℝ) (a : ∀ n,Fin (l n+1)→ℂ)
        {B₀ : ℝ} (_hB : 0≤B₀) (_ha : ∀ n i,‖a n i‖≤B₀),
        let t := crossoverArcCenterCoupling τ w
        ∀ m : ℤ,
          let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
          let D := (G.prod B).prod (G.prod Bm)
          Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))).map
            (crossoverArcPhysicalCompanionPair (k n) m w d (a n))) atTop
            (𝓝 (D.map (fun x : I ↦
              (Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)),
               crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields (x.1.2,x.2.2)))))) := by
  intro q G B z
  obtain ⟨c,hc,hMass,H⟩ := exists_tendsto_crossoverArcPhysicalBackground_jointLaw_withIntensity hτ l k hl hk hLen hRatio
  refine ⟨c,hc,hMass,?_⟩
  intro w d a B₀ hB ha t m Bm D
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let W (n : ℕ) : ℝ := k n+1
  let g n (x : Ω[l n]) := (crossoverArcPhysicalBackgroundPathPair (k n) m x).1
  let z₀ (x : I) := Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ))
  let y (x : I) := (z₀ x,x.1.2,x.2.2)
  let f (u : ℂ × (P×P)) := (u.1,crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields u.2))
  have hf : Continuous f := continuous_fst.prodMk
    (((continuous_crossoverArcPathResponse_center hτ w d).comp continuous_crossoverArcLogAngleFields).comp continuous_snd)
  have hy : Continuous y := by unfold y z₀; fun_prop
  have h := tendsto_crossoverArcJointCompanion_of_pathLaw_allMarks ν l k hLen hl hk hτ hRatio w d m a hB ha
    (fun n ↦ crossoverArcGaussianCompanionCoordinates (l:=l n) (W n))
    (fun n ↦ (continuous_crossoverArcGaussianCompanionCoordinates (W n)).measurable) g
    (fun n ↦ (measurable_crossoverArcPhysicalBackgroundPathPair (hLen n) _ _).fst) (D.map y) (H m)
  have hmap : (D.map y).map f=D.map (f ∘ y) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hf.measurable hy.measurable
  change Tendsto (fun n ↦ (ν n).map (crossoverArcPhysicalCompanionPair (k n) m w d (a n))) atTop
    (𝓝 ((D.map y).map f)) at h
  rw [hmap] at h
  exact h

theorem exists_tendsto_crossoverArcPhysicalCompanion_jointLaw_allMarks
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance zero_lt_one le_rfl q)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/2)
    let z := crossoverReferenceLowerAngularLimit 0 τ
    ∃ c : ℝ, 0<c ∧
      ∀ {w : ℂ} (_hw : w≠0) (d : ℝ) (a : ∀ n,Fin (l n+1)→ℂ)
        {B₀ : ℝ} (_hB : 0≤B₀) (_ha : ∀ n i,‖a n i‖≤B₀),
        let t := crossoverArcCenterCoupling τ w
        ∀ m : ℤ,
          let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
          let D := (G.prod B).prod (G.prod Bm)
          Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))).map
            (crossoverArcPhysicalCompanionPair (k n) m w d (a n))) atTop
            (𝓝 (D.map (fun x : I ↦
              (Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)),
               crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields (x.1.2,x.2.2)))))) := by
  obtain ⟨c,hc,_,H⟩ := exists_tendsto_crossoverArcPhysicalCompanion_jointLaw_allMarks_withIntensity hτ l k hl hk hLen hRatio
  exact ⟨c,hc,fun {w} _ ↦ H w⟩

theorem exists_tendsto_crossoverArcPhysicalCompanion_jointLaw
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : ℝ) (a : ∀ n,Fin (l n+1)→ℂ) {B₀ : ℝ} (hB : 0≤B₀) (ha : ∀ n i,‖a n i‖≤B₀) :
    let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance zero_lt_one le_rfl q)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/2)
    let z := crossoverReferenceLowerAngularLimit 0 τ
    let t := crossoverArcCenterCoupling τ w
    ∃ c : ℝ, 0<c ∧ ∀ m : ℤ,
      let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
      let D := (G.prod B).prod (G.prod Bm)
      Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))).map
        (crossoverArcPhysicalCompanionPair (k n) m w d (a n))) atTop
        (𝓝 (D.map (fun x : I ↦
          (Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)),
           crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields (x.1.2,x.2.2)))))) := by
  obtain ⟨c,hc,H⟩ := exists_tendsto_crossoverArcPhysicalCompanion_jointLaw_allMarks hτ l k hl hk hLen hRatio
  exact ⟨c,hc,H hw d a hB ha⟩

end NHBandPoisson
