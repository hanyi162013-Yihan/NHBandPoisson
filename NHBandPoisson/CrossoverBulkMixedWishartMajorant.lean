module

public import NHBandPoisson.CrossoverBulkMixedRadialCoarea
public import NHBandPoisson.CrossoverBulkNativeRadialMajorant
public import NHBandPoisson.CrossoverBulkProductMajorant

/-! The native radial laws on failed angular pairs can be replaced
simultaneously by a positive rectangular Wishart majorant. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "Node" => (F×F→Fin ((k+1)*(k+1)+1))

set_option maxHeartbeats 5500000 in
theorem lintegral_crossoverBulkMixedRadial_le_rectangular (hL : 3≤l+1)
    {w : ℝ} (hw : 0<w) (n : ℕ) (z : F→ℂ) (Y : J→U)
    {e qMax r c : ℝ} (he : 0≤e) (hz : ∀ j,‖z j‖≤e)
    (heq : e^2≤qMax) (hr : 0<r) (hrq : 2*r≤1-qMax) (hc : 0≤c)
    (hc' : c≤ginibreRingRadialAngularRate (k+1) r qMax)
    (G D : Finset J) (Ξ : J→M) (t : D→Node) (f : (J→M)→ℝ≥0∞) (hf : Measurable f) :
    let Δ := ((e^2:ℝ):ℂ) • (1:M)
    let Read (S : J→M) := crossoverBulkMixedRadialReadout G D (fun i ↦ if i∈G then Ξ i else 0) t
      (fun i ↦ if i∈G then S i else S i-Δ)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+1+n) (k+1))
    (∫⁻ R : J→M, (∏ i∈Finset.univ \ G,
        ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor z R Y i‖^n)) *
      f (crossoverBulkMixedRadialReadout G D Ξ t R) ∂Measure.pi (crossoverBulkMixedRadialLaw w n G)) ≤
    (∏ i∈Finset.univ \ G, ginibreWishartTiltMass w (k+1) n *
      ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*e^2-c*(n:ℝ)*ginibreRingAngularGap Y i))) *
      ∫⁻ S : J→M, (∏ i∈Finset.univ \ G,crossoverBulkDamagedRadialPenalty n r c (S i)) * f (Read S) ∂μ := by
  classical
  intro Δ Read μ
  let L := crossoverBulkMixedRadialLaw (k:=k) w n G
  let ν := ginibreScaledWishartLaw w (k+1+n) (k+1)
  let s (i : J) : M ≃ᵐ M := if i∈G then MeasurableEquiv.refl M else MeasurableEquiv.addRight Δ
  let a (i : J) (R : M) := if i∈G then 1 else
    ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i‖^n)
  let b (i : J) (R : M) := if i∈G then 1 else crossoverBulkDamagedRadialPenalty n r c R
  let C (i : J) := if i∈G then 1 else ginibreWishartTiltMass w (k+1) n *
    ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*e^2-c*(n:ℝ)*ginibreRingAngularGap Y i))
  let μ₀ (i : J) := (L i).withDensity (a i)
  let μ₁ (i : J) := (μ₀ i).map (s i)
  let ν₁ (i : J) := ν.withDensity (b i)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw (k+1+n) (k+1))
      (measurable_const_smul w⁻¹).aemeasurable).mpr inferInstance
  have hOrd (i : J) : Continuous (fun R : M ↦ ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i) := by
    unfold ginibreRingOrdinaryRedistributedFactor ginibreFormalOrdinaryMatrix
    exact (continuous_const.matrix_fromBlocks
      ((continuous_id.matrix_mul continuous_const).neg) continuous_const continuous_const).matrix_det
  have ha (i : J) : Measurable (a i) := by
    by_cases hi : i∈G
    · simp only [a,ite_eq_left hi,measurable_const]
    · simpa only [a,ite_eq_right hi] using ((hOrd i).norm.measurable.pow_const n).ennreal_ofReal
  have hb (i : J) : Measurable (b i) := by
    by_cases hi : i∈G
    · simp only [b,ite_eq_left hi,measurable_const]
    · simpa only [b,ite_eq_right hi] using measurable_crossoverBulkDamagedRadialPenalty (k:=k+1) n r c
  let _ (i : J) : SigmaFinite (μ₀ i) := SigmaFinite.withDensity_of_ne_top' (fun R ↦ by
    unfold a
    split_ifs <;> simp)
  let _ (i : J) : SigmaFinite (μ₁ i) := (s i).sigmaFinite_map
  let _ (i : J) : SigmaFinite (ν₁ i) := SigmaFinite.withDensity_of_ne_top' (fun R ↦ by
    unfold b crossoverBulkDamagedRadialPenalty
    split_ifs <;> simp)
  have hC (i : J) : C i≠⊤ := by
    unfold C
    split_ifs with hi
    · exact ENNReal.one_ne_top
    · have hm : ginibreWishartTiltMass w (k+1) n≠⊤ := by
        unfold ginibreWishartTiltMass
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _)
      exact ENNReal.mul_ne_top hm ENNReal.ofReal_ne_top
  have hRead₀ : Measurable Read := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i∈D
    · simp only [Read,crossoverBulkMixedRadialReadout,dite_eq_left hi,measurable_const]
    · by_cases hG : i∈G
      · simpa only [Read,crossoverBulkMixedRadialReadout,dite_eq_right hi,ite_eq_left hG] using
          (show Measurable (fun S : J→M ↦ S i) from measurable_pi_apply i).sub_const (Ξ i)
      · simpa only [Read,crossoverBulkMixedRadialReadout,dite_eq_right hi,ite_eq_right hG] using
          (show Measurable (fun S : J→M ↦ S i) from measurable_pi_apply i).sub_const Δ
  have hLift (R : J→M) :
      Read (fun i ↦ s i (R i)) = crossoverBulkMixedRadialReadout G D Ξ t R := by
    funext i
    by_cases hi : i∈D
    · simp only [Read,crossoverBulkMixedRadialReadout,dite_eq_left hi]
    · by_cases hG : i∈G <;> simp [Read,crossoverBulkMixedRadialReadout,hi,hG,s]
  have hSite (i : J) (g : M→ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ R,g R ∂μ₁ i)≤C i*(∫⁻ R,g R ∂ν₁ i) := by
    rw [show μ₁ i=(μ₀ i).map (s i) from rfl,lintegral_map hg (s i).measurable]
    rw [show μ₀ i=(L i).withDensity (a i) from rfl,lintegral_withDensity_eq_lintegral_mul (L i) (ha i) (g:=fun R : M ↦ g (s i R))
      (hg.comp (s i).measurable),show ν₁ i=ν.withDensity (b i) from rfl,
      lintegral_withDensity_eq_lintegral_mul _ (hb i) hg]
    change (∫⁻ R,a i R*g (s i (R)) ∂L i)≤C i*(∫⁻ R,b i R*g R ∂ν)
    by_cases hi : i∈G
    · simp only [L,crossoverBulkMixedRadialLaw,ite_eq_left hi,a,b,C,s,MeasurableEquiv.refl_apply,one_mul,ν,le_refl]
    · simp only [a,b,C,s,L,ν,crossoverBulkMixedRadialLaw,ite_eq_right hi]
      have hAdd (R : M) : MeasurableEquiv.addRight Δ R = R+Δ := rfl
      simp only [hAdd,Δ]
      simpa only [Nat.cast_succ] using
        (lintegral_crossoverBulkNativeRadialSite_le hL n hw z Y i he hz heq hr hrq hc hc' g hg)
  have hProd (R : J→M) :
      (∏ i∈Finset.univ \ G, ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor z R Y i‖^n)) =
        ∏ i,a i (R i) := by
    rw [Finset.sdiff_eq_filter,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i∈G <;> simp [a,hi,ginibreRingOrdinaryRedistributedFactor_eq_const_radial z R Y i]
  let shift (R : J→M) : J→M := fun i ↦ s i (R i)
  have hShift : Measurable shift := measurable_pi_iff.mpr fun i ↦
    (s i).measurable.comp (measurable_pi_apply i)
  let g (R : J→M) := f (Read R)
  have hg : Measurable g := hf.comp hRead₀
  have hDen := pi_withDensity_eq_withDensity_fin L a ha
  have hPull : (∫⁻ R,g (shift R) ∂Measure.pi μ₀) =
      ∫⁻ R,(∏ i,a i (R i))*f (crossoverBulkMixedRadialReadout G D Ξ t R) ∂Measure.pi L := by
    change _ = _
    unfold μ₀
    rw [hDen]
    have hh := lintegral_withDensity_eq_lintegral_mul (Measure.pi L)
      (f:=fun R : J→M ↦ ∏ i,a i (R i))
      (Finset.measurable_fun_prod _ fun i _ ↦ (ha i).comp (measurable_pi_apply i))
      (g:=fun R ↦ g (shift R)) (hg.comp hShift)
    refine hh.trans (lintegral_congr fun R ↦ ?_)
    simp only [Pi.mul_apply,g,shift,hLift]
  have hMap : (∫⁻ R,g R ∂Measure.pi μ₁) = ∫⁻ R,g (shift R) ∂Measure.pi μ₀ := by
    rw [← show (Measure.pi μ₀).map shift = Measure.pi μ₁ from
      Measure.pi_map_pi (fun i ↦ (s i).measurable.aemeasurable)]
    exact lintegral_map hg hShift
  simp_rw [hProd]
  rw [← hPull,← hMap]
  refine (lintegral_fin_product_le_of_sitewise μ₁ ν₁ C hC hSite g hg).trans_eq ?_
  unfold ν₁
  rw [pi_withDensity_eq_withDensity_fin (fun _ ↦ ν) b hb]
  have hh := lintegral_withDensity_eq_lintegral_mul (Measure.pi (fun _ : J ↦ ν))
    (f:=fun R : J→M ↦ ∏ i,b i (R i))
    (Finset.measurable_fun_prod _ fun i _ ↦ (hb i).comp (measurable_pi_apply i)) hg
  rw [hh]
  congr 1
  · rw [Finset.sdiff_eq_filter,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i∈G <;> simp [C,hi]
  · apply lintegral_congr
    intro S
    simp only [Pi.mul_apply]
    apply congrArg (· * f (Read S))
    rw [Finset.sdiff_eq_filter,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i∈G <;> simp [b,hi]

end NHBandPoisson
