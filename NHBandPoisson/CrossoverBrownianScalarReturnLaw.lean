module

public import NHBandPoisson.CrossoverCyclicBridgeMarginal
public import NHBandPoisson.CrossoverMeshIntegral

/-! The inverse exponential path average has mean one under a scalar
Brownian bridge. This is the continuous scalar shear return factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverBrownianScalarReturn (p : P) : ℝ :=
  (∫ x : ℝ in (0:ℝ)..1,Real.exp (2*p (projIcc 0 1 zero_le_one x)))⁻¹

set_option maxHeartbeats 13200000 in
private theorem integral_crossoverBrownianScalarReturn_of_grid_invariance
    (Q : ProbabilityMeasure P)
    (hInvariant : ∀ (m : ℕ) (r : Fin (m+1)),
      let ν := (Q:Measure P).map (fun (p : P) (j : Fin (m+1)) ↦ p (crossoverGridEndpoint m j.castSucc))
      ν.map (crossoverCyclicRelog (Equiv.addLeft r) r)=ν)
    (hInt : Integrable (fun p : P ↦ Real.exp (2*‖p‖)) (Q:Measure P)) :
    (∫ p,crossoverBrownianScalarReturn p ∂(Q:Measure P))=1 := by
  let μ : Measure P := Q
  let G (m : ℕ) (p : P) (j : Fin (m+1)) := p (crossoverGridEndpoint m j.castSucc)
  let R (m : ℕ) (p : P) := crossoverScalarWhiteReturn (G m p)
  let A (m : ℕ) (p : P) := (∑ j : Fin (m+1),Real.exp (2*G m p j))/(m+1:ℝ)
  have hG (m : ℕ) : Measurable (G m) :=
    (continuous_pi fun j : Fin (m+1) ↦ continuous_eval_const (crossoverGridEndpoint m j.castSucc)).measurable
  have hR (m : ℕ) : Measurable (R m) := measurable_crossoverScalarWhiteReturn.comp (hG m)
  have hNonneg (m : ℕ) (p : P) : 0≤R m p := by
    unfold R crossoverScalarWhiteReturn
    positivity
  have hRead (m : ℕ) (p : P) : R m p=(A m p)⁻¹ := by
    simp only [R,A,crossoverScalarWhiteReturn,Fintype.card_fin,Nat.cast_succ,inv_div]
  have hLower (m : ℕ) (p : P) : Real.exp (-(2*‖p‖))≤A m p := by
    apply (le_div_iff₀ (by positivity : 0<(m+1:ℝ))).mpr
    calc
      _ = ∑ _ : Fin (m+1),Real.exp (-(2*‖p‖)) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        apply Real.exp_le_exp.mpr
        have h := p.norm_coe_le_norm (crossoverGridEndpoint m j.castSucc)
        rw [Real.norm_eq_abs] at h
        have h' := (abs_le.mp h).1
        change -(2*‖p‖)≤2*p (crossoverGridEndpoint m j.castSucc)
        linarith
  have hMean (m : ℕ) : (∫ p,R m p ∂μ)=1 := by
    let Q' := Q.map (G m)
    let ν := μ.map (G m)
    have hQ : (Q':Measure (Fin (m+1)→ℝ))=ν := ProbabilityMeasure.toMeasure_map _
    let _ : IsProbabilityMeasure ν := hQ ▸ inferInstance
    have hInv (r : Fin (m+1)) : ν.map (crossoverCyclicRelog (Equiv.addLeft r) r)=ν :=
      hInvariant m r
    have h := lintegral_crossoverScalarWhiteReturn_eq_one ν (fun r ↦ Equiv.addLeft r) hInv
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hNonneg m)) (hR m).aestronglyMeasurable]
    change (∫⁻ p,ENNReal.ofReal (crossoverScalarWhiteReturn (G m p)) ∂μ).toReal=1
    rw [← lintegral_map measurable_crossoverScalarWhiteReturn.ennreal_ofReal (hG m),h,ENNReal.toReal_one]
  have hDom (m : ℕ) : ∀ᵐ p ∂μ,‖R m p‖≤Real.exp (2*‖p‖) := by
    apply ae_of_all
    intro p
    rw [Real.norm_of_nonneg (hNonneg m p),hRead]
    calc
      _ ≤ (Real.exp (-(2*‖p‖)))⁻¹ := inv_anti₀ (Real.exp_pos _) (hLower m p)
      _ = _ := by rw [← Real.exp_neg,neg_neg]
  have hPt : ∀ᵐ p ∂μ,Tendsto (fun m ↦ R m p) atTop (𝓝 (crossoverBrownianScalarReturn p)) := by
    apply ae_of_all
    intro p
    let f : P := ⟨fun u ↦ Real.exp (2*p u),Real.continuous_exp.comp (p.continuous.const_mul 2)⟩
    let B := ∫ x : ℝ in (0:ℝ)..1,Real.exp (2*p (projIcc 0 1 zero_le_one x))
    have h : Tendsto (fun m ↦ A m p) atTop (𝓝 B) := tendsto_crossoverGrid_leftAverage_integral f
    have hB : 0<B := (Real.exp_pos _).trans_le (ge_of_tendsto h (Eventually.of_forall fun m ↦ hLower m p))
    exact (h.inv₀ hB.ne').congr fun m ↦ (hRead m p).symm
  have hLim := tendsto_integral_of_dominated_convergence _
    (fun m ↦ (hR m).aestronglyMeasurable) hInt hDom hPt
  rw [show (fun m ↦ ∫ p,R m p ∂μ)=(fun _ : ℕ ↦ (1:ℝ)) from funext hMean] at hLim
  exact (tendsto_nhds_unique hLim tendsto_const_nhds)

theorem integral_crossoverBrownianScalarReturn_eq_one {T : ℝ} (hT : 0≤T) :
    (∫ p,crossoverBrownianScalarReturn p ∂(crossoverBrownianBridgePathLaw T:Measure P))=1 :=
  integral_crossoverBrownianScalarReturn_of_grid_invariance _ (map_crossoverBrownianBridge_grid_reanchored hT)
    (integrable_exp_norm_crossoverBrownianBridgePathLaw T 2)

set_option maxHeartbeats 12000000 in
theorem integral_crossoverBrownianScalarReturn_sub_eq_one {S T : ℝ} (hS : 0≤S) (hT : 0≤T) :
    (∫ p : P×P,crossoverBrownianScalarReturn (p.1-p.2)
      ∂(crossoverBrownianBridgePathLaw S:Measure P).prod (crossoverBrownianBridgePathLaw T:Measure P))=1 := by
  let μ : Measure P := crossoverBrownianBridgePathLaw S
  let ν : Measure P := crossoverBrownianBridgePathLaw T
  let D (p : P×P) := p.1-p.2
  let Q := ((crossoverBrownianBridgePathLaw S).prod (crossoverBrownianBridgePathLaw T)).map D
  have hD : Continuous D := continuous_fst.sub continuous_snd
  have hQ : (Q:Measure P)=(μ.prod ν).map D := by
    unfold Q
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  have hInv (m : ℕ) (r : Fin (m+1)) :
      let G (p : P) (i : Fin (m+1)) := p (crossoverGridEndpoint m i.castSucc)
      let γ := (Q:Measure P).map G
      γ.map (crossoverCyclicRelog (Equiv.addLeft r) r)=γ := by
    intro G γ
    let L := crossoverCyclicRelog (Equiv.addLeft r) r
    let E (z : (Fin (m+1)→ℝ)×(Fin (m+1)→ℝ)) := z.1-z.2
    have hG : Continuous G := continuous_pi fun i : Fin (m+1) ↦
      continuous_eval_const (crossoverGridEndpoint m i.castSucc)
    have hL : Measurable L := measurable_crossoverCyclicRelog _ _
    have hE : Continuous E := continuous_fst.sub continuous_snd
    have hComm : L ∘ E=E ∘ Prod.map L L := by
      funext z i
      change (z.1 (r+i)-z.2 (r+i))-(z.1 r-z.2 r)=(z.1 (r+i)-z.1 r)-(z.2 (r+i)-z.2 r)
      ring
    have hMap : γ=((μ.map G).prod (ν.map G)).map E := by
      change (Q:Measure P).map G=_
      rw [hQ,Measure.map_map hG.measurable hD.measurable,Measure.map_prod_map μ ν hG.measurable hG.measurable,
        Measure.map_map hE.measurable (hG.measurable.prodMap hG.measurable)]
      rfl
    rw [hMap,Measure.map_map hL hE.measurable,hComm,
      ← Measure.map_map hE.measurable (hL.prodMap hL),
      ← Measure.map_prod_map _ _ hL hL]
    rw [show (μ.map G).map L=μ.map G from map_crossoverBrownianBridge_grid_reanchored hS m r,
      show (ν.map G).map L=ν.map G from map_crossoverBrownianBridge_grid_reanchored hT m r]
  let H (p : P) := Real.exp (2*‖p‖)
  have hH : Continuous H := Real.continuous_exp.comp (continuous_norm.const_mul 2)
  have hInt : Integrable H (Q:Measure P) := by
    rw [hQ,integrable_map_measure hH.aestronglyMeasurable hD.measurable.aemeasurable]
    refine ((integrable_exp_norm_crossoverBrownianBridgePathLaw S 2).mul_prod
      (integrable_exp_norm_crossoverBrownianBridgePathLaw T 2)).mono'
      (hH.comp hD).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    change ‖Real.exp (2*‖p.1-p.2‖)‖≤_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [norm_sub_le p.1 p.2]
  have h := integral_crossoverBrownianScalarReturn_of_grid_invariance Q hInv hInt
  have hMeas : AEStronglyMeasurable crossoverBrownianScalarReturn (Q:Measure P) := by
    apply Integrable.aestronglyMeasurable
    exact Integrable.of_integral_ne_zero (by rw [h]; norm_num)
  rwa [hQ,integral_map hD.measurable.aemeasurable (hQ ▸ hMeas)] at h

end NHBandPoisson
