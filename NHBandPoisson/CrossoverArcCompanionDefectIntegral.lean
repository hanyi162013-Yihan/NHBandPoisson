module

public import NHBandPoisson.CrossoverArcCompanionMixedDeterminant
public import NHBandPoisson.CrossoverArcCompanionDefectOrdinary

/-! Absolute integration of the physical spatial companion over the unresolved
radials. The local angular penalty survives the determinant weight. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

/-- Integrate a test against site-dependent ordinary radial weights.
A quadratic factor at each site can be absorbed in its one-dimensional integral. -/
theorem lintegral_crossoverArcDefectRadialTest_le (S : Finset J) (k : ℕ)
    (q : J → ℝ) (T : J → ℂ) (f : (S → ℝ) → ℝ≥0∞) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ r, f r ≤ ENNReal.ofReal (M*(∏ i : S, (1+|r i|))^2)) :
    let W := (k+1:ℝ)
    (∫⁻ r : S → ℝ, (∏ i : S, ENNReal.ofReal (‖(q i:ℂ)+T i*(r i:ℂ)‖^k))*f r
      ∂Measure.pi (fun _ : S ↦ expMeasure W)) ≤
      ENNReal.ofReal M * ∏ i∈S,
        ∫⁻ r, crossoverRankOneDefectRadialDensity k (q i) (T i) r ∂expMeasure W := by
  intro W
  let F (i : S) := crossoverRankOneDefectRadialDensity k (q i) (T i)
  have hF (i : S) : Measurable (F i) := measurable_crossoverRankOneDefectRadialDensity _ _ _
  have hp (r : S → ℝ) :
      (∏ i : S, ENNReal.ofReal (‖(q i:ℂ)+T i*(r i:ℂ)‖^k))*f r ≤
        ENNReal.ofReal M * ∏ i : S, F i (r i) := by
    refine (mul_le_mul' le_rfl (hf r)).trans_eq ?_
    rw [ENNReal.ofReal_mul hM, ← Finset.prod_pow,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ sq_nonneg _), ← mul_assoc,
      mul_comm _ (ENNReal.ofReal M), mul_assoc, ← Finset.prod_mul_distrib]
    apply congrArg (ENNReal.ofReal M * ·)
    apply Finset.prod_congr rfl
    intro i _
    unfold F crossoverRankOneDefectRadialDensity
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hprod : (∫⁻ r : S → ℝ, ∏ i : S, F i (r i) ∂Measure.pi (fun _ : S ↦ expMeasure W)) =
      ∏ i : S, ∫⁻ r, F i r ∂expMeasure W := by
    let : MeasureSpace ℝ := { toMeasurableSpace := inferInstance, volume := expMeasure W }
    let : IsProbabilityMeasure (volume : Measure ℝ) := isProbabilityMeasure_expMeasure (by unfold W; positivity)
    exact lintegral_pi_prod F hF
  refine (lintegral_mono hp).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hprod]
  congr 1
  rw [← Finset.prod_attach S]
  rfl

def crossoverArcCompanionMixedDefectIntegral (D : Finset J) (k : ℕ) (b y : J → ℝ)
    (a g : J → ℂ) (w : ℂ) : ℝ≥0∞ :=
  let S := crossoverRankOneRadialDefectSites D
  let m := crossoverArcCompanionRadialMean k a g w y
  let q (i : J) : ℝ := ‖a i+w*g i‖^2
  let T (i : J) := crossoverRankOneAngularFactor (y (prev i)) (y i)
  let c := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/(ginibreFlatAugmentedSiteEdge (l+1) 0).det
  ∫⁻ r : S → ℝ,
    (∏ i : S, ENNReal.ofReal (‖(q i:ℂ)+T i*(r i:ℂ)‖^k))*
      ENNReal.ofReal ‖c*(crossoverArcCenteredCompanionMatrix b y a g w
        (crossoverRankOneReplaceRadials S (fun i ↦ (r i:ℂ)) m)).det‖
      ∂Measure.pi (fun _ : S ↦ expMeasure (k+1:ℝ))

/-- At small spatial source energy the regular sites can use their exact radial means.
Every unresolved radius is integrated, retaining Gaussian suppression of its angles. -/
theorem exists_crossoverArcCompanionMixedDefectIntegral_le :
    ∃ ε δ A C K H r c C₁ : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < A ∧ 0 < C ∧ 0 < K ∧ 0 < H ∧
      0 < r ∧ r < 1 ∧ 0 < c ∧ 0 < C₁ ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ l : ℕ, 3 ≤ l+1 →
      ∀ (D : Finset (Fin (l+1))) (x : Fin l → ℝ) (y : Fin (l+1) → ℝ) (a g : Fin (l+1) → ℂ)
        (w : ℂ) (B Q : ℝ),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i, x i)
      let S := crossoverRankOneRadialDefectSites D
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      let q (i : Fin (l+1)) := ‖a i+w*g i‖^2
      let e (i : Fin (l+1)) := (y ((finRotate (l+1)).symm i))^2+(y i)^2
      (∀ i ∉ D, |b i| ≤ ε ∧ |y i| ≤ ε) → (∀ i, |y i| ≤ Real.pi) →
      (∀ i, ‖g i‖ ≤ 1) → (∀ i, ‖a i‖ ≤ B) → (∀ i, q i ≤ Q) → Q ≤ δ →
      crossoverArcCompanionMixedDefectIntegral D k b y a g w ≤
        ENNReal.ofReal (A*(H*L)^(6*D.card)*Real.exp (C*crossoverArcDefectCutEnergy D b y
          (2*Q+2*r^(k+1)) + 4*(∑ i, |b i|) + 4*(∑ i∈D, |b i|) + K*L*(‖w‖+4*B)))*
        ENNReal.ofReal ((C₁*((k.factorial:ℝ)/W^k))^S.card*
          Real.exp (W*(∑ i∈S, q i)-c*W*(∑ i∈S, e i))) := by
  obtain ⟨η,A,C,K,H,hη,hA,hC,hK,hH,hdet⟩ := exists_norm_det_crossoverArcMixedCompanion_le
  obtain ⟨ρ,r,_,hρ,hr,hr',_,N₀,hmean⟩ := exists_crossoverArcCompanionRadialMean_regular
  obtain ⟨c,C₁,hc,hC₁,hordinary⟩ := exists_prod_crossoverArcCompanionDefectRadialFactors_le
  let ε := min η (ρ/2)
  let δ := min (1/2) (η/4)
  have hε : 0 < ε := lt_min hη (half_pos hρ)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hdecay : Tendsto (fun k : ℕ ↦ r^(k+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp (tendsto_add_atTop_nat 1)
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (hdecay.eventually_le_const (show 0 < η/4 by positivity))
  refine ⟨ε,δ,A,C,K,H,r,c,C₁,hε,hδ,hA,hC,hK,hH,hr,hr',hc,hC₁,max (max N₀ N₁) 4,?_⟩
  intro k hk l hl D x y a g w B Q b S L W q e hsize hy hg ha hq hQ
  let m := crossoverArcCompanionRadialMean k a g w y
  let t := 2*Q+2*r^(k+1)
  have hQ₀ : 0 ≤ Q := (sq_nonneg _).trans (hq 0)
  have ht : 0 ≤ t := by unfold t; positivity
  have htη : t ≤ η := by
    have hpow := hN₁ k (by omega)
    unfold t
    linarith only [hpow,hQ.trans (min_le_right _ _)]
  have hreg (i : Fin (l+1)) (hi : i ∉ S) : ‖m i - 1‖ ≤ t := by
    have hi' : ¬((finRotate (l+1)).symm i ∈ D ∨ i ∈ D) := by
      simpa only [S,crossoverRankOneRadialDefectSites,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    have hp := (hsize _ (not_or.mp hi').1).2
    have hi₀ := (hsize _ (not_or.mp hi').2).2
    have hh := hmean k (by omega) l a g w y i ((hq i).trans (hQ.trans (min_le_left _ _)))
      (by linarith only [hp,hi₀,min_le_right η (ρ/2)])
    exact hh.2.2.trans (add_le_add (mul_le_mul_of_nonneg_left (hq i) (by norm_num)) le_rfl)
  let M := A*(H*L)^(6*D.card)*Real.exp (C*crossoverArcDefectCutEnergy D b y t +
    4*(∑ i, |b i|) + 4*(∑ i∈D, |b i|) + K*L*(‖w‖+4*B))
  let T (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  let z := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/(ginibreFlatAugmentedSiteEdge (l+1) 0).det
  let f (v : S → ℝ) := ENNReal.ofReal ‖z*(crossoverArcCenteredCompanionMatrix b y a g w
    (crossoverRankOneReplaceRadials S (fun i ↦ (v i:ℂ)) m)).det‖
  have hM : 0 ≤ M := by unfold M L; positivity
  have hf (v : S → ℝ) : f v ≤ ENNReal.ofReal (M*(∏ i : S, (1+|v i|))^2) := by
    let R := crossoverRankOneReplaceRadials S (fun i ↦ (v i:ℂ)) m
    have hR (i : S) : R i = (v i:ℂ) := by simp [R,crossoverRankOneReplaceRadials,i.property]
    have heq : crossoverArcDefectRadialField D m R = R := by
      funext i
      change (if i ∈ S then R i else m i) = R i
      by_cases hi : i ∈ S <;> simp [hi, R, crossoverRankOneReplaceRadials]
    have hprod : (∏ i∈S, (1+‖R i‖)) = ∏ i : S, (1+|v i|) := by
      rw [← Finset.prod_attach S]
      simp only [hR,Complex.norm_real,Real.norm_eq_abs]
      rfl
    have h := hdet l hl D x y g a w m R t B ht htη (fun i hi ↦
      ⟨(hsize i hi).1.trans (min_le_left _ _),(hsize i hi).2.trans (min_le_left _ _)⟩) hreg hg ha
    change ‖z*(crossoverArcCenteredCompanionMatrix b y a g w (crossoverArcDefectRadialField D m R)).det‖ ≤
      M*(∏ i∈S, (1+‖R i‖))^2 at h
    rw [heq,hprod] at h
    exact ENNReal.ofReal_le_ofReal h
  refine (lintegral_crossoverArcDefectRadialTest_le S k q T f hM hf).trans (mul_le_mul' le_rfl ?_)
  exact hordinary k (by omega) l S q y (W*(∑ i∈S,q i)) (fun i _ ↦
    ⟨sq_nonneg _,(hq i).trans (hQ.trans (min_le_left _ _))⟩) hy le_rfl

end NHBandPoisson
