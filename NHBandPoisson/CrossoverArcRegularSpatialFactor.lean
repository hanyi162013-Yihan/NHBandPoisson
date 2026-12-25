module

public import NHBandPoisson.CrossoverArcPhysicalSpatialMultiplier
public import NHBandPoisson.CrossoverArcCompanionSignedChart
public import NHBandPoisson.CrossoverRankOneClippedInverseSums
public import NHBandPoisson.CrossoverArcCompanionRadialMeasurable

/-! On the regular chart the original signed radial integral factors
exactly, with its physical pin, gauge and reciprocal Jacobian retained. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem measurable_crossoverArcPhysicalSpatialMultiplier
    {X : Type*} [MeasurableSpace X] (hl : 3≤l+1) (k : ℕ) (a g : J→ℂ) (w : ℂ)
    {v : X→ℝ} {b y : X→J→ℝ} (hv : Measurable v) (hb : Measurable b) (hy : Measurable y) :
    Measurable (fun z ↦ crossoverArcPhysicalSpatialMultiplier k a g w (v z) (b z) (y z)) := by
  have hR := (measurable_crossoverArcCompanionRadialMean k a g w).comp hy
  have hD := continuous_id.matrix_det.measurable.comp (measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy hR)
  have hD₁ := continuous_id.matrix_det.measurable.comp (measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy
    (measurable_const (a:=fun _ : J ↦ (1:ℂ))))
  have hM := Finset.measurable_fun_prod (Finset.univ : Finset J) fun i _ ↦
    (measurable_crossoverArcCompanionRadialMoment k 0 a g w i).comp hy
  have hC : Measurable (fun z ↦ crossoverRankOneOrdinaryRadialProduct k 0 (y z)) := by
    unfold crossoverRankOneOrdinaryRadialProduct
    apply Finset.measurable_fun_prod
    intro i _
    have h := (measurable_crossoverArcCompanionRadialMoment k 0 (0:J→ℂ) 0 0 i).comp hy
    simpa [crossoverArcCompanionRadialMoment,Function.comp_def] using h
  exact (hD.div hD₁).mul ((hM.div hC).mul (Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hv).neg)))

theorem exists_crossoverArcCompanionSignedFactor_eq_regular_product :
    ∃ ρ q : ℝ, 0<ρ ∧ 0<q ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ,3≤l+1 →
      ∀ (a g : Fin (l+1)→ℂ) (w gauge : ℂ) (b y : Fin (l+1)→ℝ),
      (∀ i, |b i|≤ρ ∧ |y i|≤ρ ∧ ‖a i+w*g i‖^2≤q) →
      let v := crossoverArcSpatialBlockPinAction (k+1) a (crossoverArcPhysicalMassShares b)-2*gauge.re
      let R := crossoverArcCompanionRadialMean k a g w y
      let B := crossoverArcCenteredCompanionReferenceProduct k b y
      B≠0 ∧ crossoverArcCompanionSignedFactor k b y a g w gauge=
        (Real.exp (-(k+1:ℝ)*periodicEnergy 0 b):ℂ)*B*
        (crossoverArcPhysicalSpatialMultiplier k a g w v b y*crossoverArcCenteredCompanionReadout b y a g w R) := by
  obtain ⟨s,u,C,hs,hu,hu',_,N,HR⟩ := exists_crossoverArcCompanionRadialMean_regular
  obtain ⟨η,K,hη,hK,HD⟩ := exists_crossoverRankOneClippedSiteEdge_inverse_sums (δ:=1) zero_lt_one
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hu.le hu').eventually_le_const
    (show 0<η/4 by positivity))
  let ρ := min (s/2) η
  let q := min (1/2) (η/4)
  refine ⟨ρ,q,lt_min (half_pos hs) hη,lt_min (by norm_num) (by positivity),max N N₁,?_⟩
  intro k hk l hl a g w gauge b y hreg v R B
  let p := crossoverArcSpatialBlockPinAction (k+1) a (crossoverArcPhysicalMassShares b)
  have hkN : N≤k := (le_max_left _ _).trans hk
  have hPair (i) : |y ((finRotate (l+1)).symm i)|+|y i|≤s := by
    have hρs : ρ≤s/2 := min_le_left _ _
    linarith only [(hreg ((finRotate (l+1)).symm i)).2.1,(hreg i).2.1,hρs]
  have hRad i := HR k hkN l a g w y i ((hreg i).2.2.trans (min_le_left _ _)) (hPair i)
  have hR i : ‖R i-1‖≤η := (hRad i).2.2.trans (by
    have hq : q≤η/4 := min_le_right _ _
    have hrate := hN₁ (k+1) (((le_max_right _ _).trans hk).trans (Nat.le_succ _))
    linarith only [(hreg i).2.2,hq,hrate])
  have hb i : |b i|≤η := (hreg i).1.trans (min_le_right _ _)
  have hy i : |y i|≤η := (hreg i).2.1.trans (min_le_right _ _)
  have hD := (HD l hl 0 (by norm_num) b y R (by
    intro i
    simpa using And.intro (hb i) (And.intro (hy i) (hR i)))).1
  have hD₁ := (HD l hl 0 (by norm_num) b y 1 (by
    intro i
    simpa [hη.le] using And.intro (hb i) (hy i))).1
  have hC : crossoverRankOneOrdinaryRadialProduct k 0 y≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simpa [crossoverArcCompanionRadialMoment] using (HR k hkN l 0 0 0 y i (by norm_num) (hPair i)).1
  have hB : B≠0 := by
    have hsign : crossoverNormalBorderSign (((Fin 1×Fin 1)×Fin l)⊕((Fin 1×Fin 1)×Fin l))
      ((Fin 1×Fin 1)⊕(Fin 1×Fin 1)) ≠0 := norm_ne_zero_iff.mp (norm_crossoverNormalBorderSign.trans_ne (by norm_num))
    unfold B crossoverArcCenteredCompanionReferenceProduct
    dsimp only
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))) hsign)
      (by norm_num)) hD₁.ne_zero) hC
  refine ⟨hB,?_⟩
  have h := crossoverArcCompanionRadialIntegral_div_referenceProduct_eq_multiplier_mul_readout k b y a g w v
    (fun i ↦ (hRad i).1) hD
  rw [← h]
  have hExp : ((Real.exp (-p)*‖Complex.exp gauge‖^2:ℝ):ℂ)=Complex.exp (-(v:ℂ)) := by
    rw [Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_add,Complex.ofReal_exp]
    congr 1
    dsimp only [v, p]
    push_cast
    ring
  unfold crossoverArcCompanionSignedFactor
  rw [Nat.add_comm 1 k,mul_assoc (Real.exp _),Complex.ofReal_mul,hExp]
  dsimp only [B] at hB ⊢
  field_simp [hB]

end NHBandPoisson
