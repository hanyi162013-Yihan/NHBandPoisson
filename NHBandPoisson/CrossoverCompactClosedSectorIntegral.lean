module

public import NHBandPoisson.CrossoverCompactClosedSectorWeight
public import NHBandPoisson.CrossoverCompactDefectProductChart
public import NHBandPoisson.CrossoverCompactDefectRelativeVolume
public import NHBandPoisson.CrossoverCompactRetainedStepCoordinates

/-! At a prescribed defect set containing the closing step, the
closed angular integral has the pinned tangent volume and an
exponential penalty at each bad increment. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set WithLp
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin (k + 1))
local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "V[" k "]" => (Fin (k + 1) × Fin (k + 1) → ℝ)

set_option maxHeartbeats 12000000 in
theorem exists_crossoverCompactClosedAngularCutIntegral_le (k : ℕ) {c p G : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hG₀ : 0 ≤ G) :
    ∃ q C C₀ W₀ a : ℝ, 0 < q ∧ 0 < C ∧ 0 < C₀ ∧ 0 < W₀ ∧ 0 < a ∧
      ∀ (n W : ℕ), 3 ≤ n + 1 → W₀ ≤ (W : ℝ) → p*W + 2*G ≤ c*W →
      ∀ (D : Finset (Fin (n + 1))), Fin.last n ∈ D →
      ∀ q' ≤ q, ∀ δ : Fin (n+1) → ℝ,
      let d := Fintype.card K[k]
      let θ := ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
      let Z := (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight 0 (W:ℝ) y)^d
      let P := ENNReal.ofReal (Real.sqrt ((min ((1 : ℝ)/9) a)⁻¹ ^ (3*D.card)))^d
      let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * (n+1 : ℝ)/W))^d
      (∫⁻ x : Fin n → U[k], crossoverCompactClosedAngularCutWeight D W c q' G δ x
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) ≤
      ENNReal.ofReal (Real.exp (-(p*W) * δ (Fin.last n))) *
        (V⁻¹ * (∏ i : D.erase (Fin.last n),
          ENNReal.ofReal (C₀ * Real.exp (-(p/2)*(W:ℝ)*δ i.val)) * θ⁻¹) *
          ENNReal.ofReal (Real.exp (C * ((n+1 : ℝ)/W))) * P * R * (θ^n * Z)) := by
  obtain ⟨d₀,T,hd₀,hT,HWeight⟩ := exists_crossoverCompactClosedAngularCutWeight_le (k := k)
  obtain ⟨s,hs,L,hL,hRead⟩ := exists_measurable_crossoverCompactFrobeniusChartReadout (k+1)
  obtain ⟨r,B,hr,hrs,hB,hChartSet,HChart⟩ := exists_crossoverCompactFrobeniusProductHaarChart_le (k+1) hs
  let a := min 1 (c * (4 / Real.pi^2))
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have hReserve : a ≤ c * (4 / Real.pi^2) := min_le_right _ _
  have hBG : 0 ≤ B+2*G := by positivity
  obtain ⟨ε₀,C,C₀,W₀,hε₀,hC,hC₀,hW₀,HVolume⟩ :=
    exists_crossoverCompactDefect_sitewiseRelativeVolume_le k ha ha₁ hp hBG hT.le
  let ε := min ε₀ (min (Real.pi/(k+1 : ℝ)) (d₀/(k+1 : ℝ)^2))
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) (by positivity))
  have hε₁ : ε ≤ ε₀ := min_le_left _ _
  have hε₂ : (k+1 : ℝ) * ε ≤ Real.pi := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ : (k+1 : ℝ)^2 * ε ≤ d₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨q,hq,HRead⟩ := exists_crossoverCompactRetainedStep_readout (k+1) hr hε L
    (fun x hx => hRead x (Metric.ball_subset_ball hrs hx))
  refine ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,?_⟩
  intro n W hN hW hRate D hD q' hq' δ d θ V Z P R
  classical
  let Good := {i : Fin (n+1) // i ∉ D}
  let Bad := D.erase (Fin.last n)
  let μ := complexUnitaryHaar (Fin (k+1))
  let A := crossoverPositiveDefectPrecision k 0 a D
  let Q := crossoverSourcePositiveDefectClippedQuartic (k := k) (n := n+1) ε
  let u := crossoverPositiveDefectZeroExtend (k := k) D
  let e := ginibreHermitianRealIndex (k+1)
  let M (y : Good → K[k] → ℝ) := ENNReal.ofReal (Real.exp
    (-(W:ℝ) * (u y ⬝ᵥ A *ᵥ u y) + T * (W:ℝ) * Q (toLp 2 (u y)) +
      2*G*(∑ p, (u y p)^2)))
  let g (y : Good → U[k]) := M (fun i p => L (y i) (e p))
  let F (y : Bad → U[k]) := ∏ i, crossoverCompactDamagedStep (k+1) (p*W) (δ i.val) (y i)
  let Chart := ginibreHermitianCoordinateExp '' Metric.ball (0 : V[k]) r
  let g₀ := (Set.univ.pi (fun _ : Good => Chart)).indicator g
  have hu : Measurable u := measurable_crossoverPositiveDefectZeroExtend D
  have hQ : Measurable (fun y => Q (toLp 2 (u y))) :=
    (continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin (n+1) × K[k] => ℝ)).measurable.comp hu)
  have hm : Measurable M := by
    have hQuad : Continuous (fun x : Fin (n+1) × K[k] → ℝ => x ⬝ᵥ A *ᵥ x) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    have hSq : Measurable (fun y : Good → K[k] → ℝ => ∑ p : Fin (n+1) × K[k], (u y p)^2) :=
      Finset.measurable_fun_sum _ fun p _ => ((measurable_pi_apply p).comp hu).pow_const 2
    exact ((((hQuad.measurable.comp hu).const_mul _).add (hQ.const_mul _)).add
      (hSq.const_mul _)).exp.ennreal_ofReal
  have hCoord : Measurable (fun y : Good → U[k] => fun i p => L (y i) (e p)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun p =>
      ((measurable_pi_apply (e p)).comp hL).comp (measurable_pi_apply i)
  have hg : Measurable g := hm.comp hCoord
  have hg₀ : Measurable g₀ := hg.indicator (MeasurableSet.univ_pi fun _ => hChartSet)
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_crossoverCompactDamagedStep _ _ _).comp (measurable_pi_apply i)
  let fBad (x : Fin n → U[k]) (i : Bad) := x (crossoverCompactClosedFreeBadIndex D i)
  let fGood (x : Fin n → U[k]) (i : Good) := x (crossoverCompactClosedFreeGoodIndex D hD i)
  let h := ENNReal.ofReal (Real.exp (-(p*W) * δ (Fin.last n)))
  have hPoint (x : Fin n → U[k]) : crossoverCompactClosedAngularCutWeight D W c q' G δ x ≤
      h * (F (fBad x) * g₀ (fGood x)) := by
    by_cases hx : x ∈ crossoverCompactClosedAngularCutSector D q' δ
    · let z (i : Good) := L (fGood x i)
      have hStep (i : Good) : ginibreAngularStepEnergy (fGood x i) < q := by
        have hCast : (crossoverCompactClosedFreeGoodIndex D hD i).castSucc = i.val := Fin.ext rfl
        have he := congrArg (ginibreClosedIncrements x) hCast
        rw [ginibreClosedIncrements, Fin.snoc_castSucc] at he
        rw [show fGood x i = ginibreClosedIncrements x i.val from he]
        exact (hx.1 i.val i.property).trans_le hq'
      have hRead' (i : Good) := HRead _ (hStep i)
      have hMem : fGood x ∈ Set.univ.pi (fun _ : Good => Chart) := fun i _ => (hRead' i).1
      have hPointSize (i : Good) := crossoverCompactFrobeniusCoordinates_size_of_abs_le (k+1) (z i)
        hε.le (hRead' i).2.2
      have hSmall (i : Good) :
          (fGood x i).val = ginibreMatrixExponential (Complex.I • crossoverCompactFrobeniusCoordinates (k+1) (z i)) ∧
          ginibreHilbertSchmidtSq (crossoverCompactFrobeniusCoordinates (k+1) (z i)) ≤ Real.pi^2 ∧
          ginibreMatrixOperatorNorm (crossoverCompactFrobeniusCoordinates (k+1) (z i)) ≤ d₀ ∧
          ∀ p, |z i p| ≤ ε := by
        refine ⟨(hRead' i).2.1, (hPointSize i).1.trans ?_, (hPointSize i).2.trans ?_, (hRead' i).2.2⟩
        · simpa only [Nat.cast_add, Nat.cast_one] using pow_le_pow_left₀ (by positivity : 0 ≤ (k+1:ℝ)*ε) hε₂ 2
        · simpa only [Nat.cast_add,Nat.cast_one] using hε₃
      rw [show g₀ (fGood x) = g (fGood x) from indicator_of_mem hMem _]
      have hb := HWeight hN D hD W hc.le hReserve hG₀ (show 0 ≤ p*W by positivity)
        hRate δ x z hx hSmall
      exact hb.trans_eq (by change (h * F (fBad x)) * g (fGood x) = _; rw [mul_assoc])
    · unfold crossoverCompactClosedAngularCutWeight
      rw [indicator_of_notMem hx]
      exact bot_le
  have hInt : (∫⁻ x : Fin n → U[k], crossoverCompactClosedAngularCutWeight D W c q' G δ x ∂Measure.pi (fun _ => μ)) ≤
      h * ((∫⁻ y, F y ∂Measure.pi (fun _ => μ)) * ∫⁻ y, g₀ y ∂Measure.pi (fun _ => μ)) := by
    refine (lintegral_mono hPoint).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_crossoverCompactClosedSectorCoordinates_mul D hD (k+1) F hF g₀ hg₀]
  let M₁ := ∫⁻ y : Good → K[k] → ℝ, ENNReal.ofReal (Real.exp
    (-(W:ℝ) * (u y ⬝ᵥ A *ᵥ u y) + (B+2*G) * (∑ p, (u y p)^2) + T * (W:ℝ) * Q (toLp 2 (u y))))
  have hG : (∫⁻ y, g₀ y ∂Measure.pi (fun _ => μ)) ≤ θ^Fintype.card Good * M₁ := by
    let U := crossoverCompactHeatCoordinates (k := k+1) 1
    let E := @ginibreHermitianCoordinateExp (k+1)
    let PBox := Set.univ.pi (fun _ : Good => U ⁻¹' Metric.ball (0 : V[k]) r)
    let R (x : Good → V[k]) : Good → K[k] → ℝ := fun i p => x i (e p)
    have hPerm : MeasurePreserving R (volume : Measure (Good → V[k])) volume := by
      let J := MeasurableEquiv.piCongrLeft (fun _ : Fin (k+1) × Fin (k+1) => ℝ) e
      have hJ := (volume_measurePreserving_piCongrLeft (fun _ : Fin (k+1) × Fin (k+1) => ℝ) e).symm
      have hR₀ := volume_preserving_pi (f := fun _ : Good => J.symm) (fun _ => hJ)
      convert hR₀ using 1
      funext x i p
      have h := congrFun (J.apply_symm_apply (x i)) (e p)
      rw [show J (J.symm (x i)) (e p) = J.symm (x i) p from MeasurableEquiv.piCongrLeft_apply_apply e _ p] at h
      exact h.symm
    let m (y : Good → K[k] → ℝ) := ENNReal.ofReal (Real.exp
      (-(W:ℝ) * (u y ⬝ᵥ A *ᵥ u y) + (B+2*G) * (∑ p, (u y p)^2) + T * (W:ℝ) * Q (toLp 2 (u y))))
    have hmm : Measurable m := by
      have hQuad : Continuous (fun x : Fin (n+1) × K[k] → ℝ => x ⬝ᵥ A *ᵥ x) := by
        unfold dotProduct Matrix.mulVec
        fun_prop
      have hSq : Measurable (fun y : Good → K[k] → ℝ => ∑ p : Fin (n+1) × K[k], (u y p)^2) :=
        Finset.measurable_fun_sum _ fun p _ => ((measurable_pi_apply p).comp hu).pow_const 2
      exact ((((hQuad.measurable.comp hu).const_mul _).add (hSq.const_mul (B+2*G))).add
        (hQ.const_mul _)).exp.ennreal_ofReal
    have hL₁ := HChart g hg
    rw [show g₀ = (Set.univ.pi (fun _ : Good => Chart)).indicator g from rfl,
      lintegral_indicator (MeasurableSet.univ_pi fun _ => hChartSet)]
    refine hL₁.trans (mul_le_mul' le_rfl ?_)
    change (∫⁻ x in PBox,
      ENNReal.ofReal (Real.exp (B * ∑ i, ∑ p, (x i p)^2)) * g (fun i => E (U (x i)))) ≤
        ∫⁻ y, m y
    rw [← hPerm.lintegral_comp hmm]
    have hU : Continuous U := by unfold U crossoverCompactHeatCoordinates; fun_prop
    have hPBox : MeasurableSet PBox := MeasurableSet.univ_pi
      fun _ => hU.measurable Metric.isOpen_ball.measurableSet
    refine (setLIntegral_mono' hPBox ?_).trans (setLIntegral_le_lintegral _ _)
    · intro x hx
      have hRead' (i : Good) : L (E (U (x i))) = x i :=
        hRead _ (Metric.ball_subset_ball hrs (hx i (by simp)))
      have hEq : ∑ p, (u (R x) p)^2 = ∑ i, ∑ p, (x i p)^2 := by
        rw [Fintype.sum_prod_type]
        let hSq (i : Fin (n+1)) := ∑ p : K[k], (u (R x) (i,p))^2
        have hBadSq : (∑ i ∈ D, hSq i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          unfold hSq u crossoverPositiveDefectZeroExtend
          simp [hi]
        have hGoodSq : (∑ i : Good, hSq i.val) = ∑ i : Good, ∑ p, (x i p)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          unfold hSq u crossoverPositiveDefectZeroExtend
          simp only [dite_eq_right i.property, R]
          exact Equiv.sum_comp e (fun p : Fin (k+1) × Fin (k+1) => (x i p)^2)
        change (∑ i, hSq i) = _
        rw [← Finset.sum_sdiff (Finset.subset_univ D), hBadSq, add_zero]
        exact (Finset.sum_subtype (p := fun i => i ∉ D) (Finset.univ \ D) (fun i => by simp) hSq).trans hGoodSq
      have hRR : (fun i p => L (E (U (x i))) (e p)) = R x := by
        funext i p
        rw [hRead' i]
      change ENNReal.ofReal (Real.exp (B * ∑ i, ∑ p, (x i p)^2)) *
        M (fun i p => L (E (U (x i))) (e p)) ≤ m (R x)
      rw [hRR, ← hEq, show M (R x) = ENNReal.ofReal (Real.exp _) from rfl,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact le_of_eq (by ring)
  have hV := HVolume n hW hε hε₁ D δ
  dsimp only at hV
  rw [show insert (Fin.last n) D = D from Finset.insert_eq_of_mem hD] at hV
  have hBound : (∫⁻ y, F y ∂Measure.pi (fun _ => μ)) * θ^Fintype.card Good * M₁ ≤
      V⁻¹ * (∏ i : D.erase (Fin.last n), ENNReal.ofReal (C₀ * Real.exp (-(p/2)*(W:ℝ)*δ i.val)) * θ⁻¹) *
        ENNReal.ofReal (Real.exp (C * ((n+1 : ℝ)/W))) * P * R * (θ^n * Z) := hV
  refine hInt.trans (mul_le_mul' le_rfl ?_)
  exact (mul_le_mul' le_rfl hG).trans (by simpa only [mul_assoc] using hBound)

set_option maxHeartbeats 11000000 in
theorem exists_crossoverCompactClosedDefectAngularIntegral_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ q C C₀ W₀ a : ℝ, 0 < q ∧ 0 < C ∧ 0 < C₀ ∧ 0 < W₀ ∧ 0 < a ∧
      ∀ (n W : ℕ), 3 ≤ n + 1 → W₀ ≤ (W : ℝ) →
      ∀ (D : Finset (Fin (n + 1))), Fin.last n ∈ D →
      let d := Fintype.card K[k]
      let θ := ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
      let Z := (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight 0 (W:ℝ) y)^d
      let P := ENNReal.ofReal (Real.sqrt ((min ((1 : ℝ)/9) a)⁻¹ ^ (3*D.card)))^d
      let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * (n+1 : ℝ)/W))^d
      (∫⁻ x : Fin n → U[k], crossoverCompactClosedDefectAngularWeight D W c q x
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) ≤
      ENNReal.ofReal (Real.exp (-c * (W : ℝ) * q)) *
        (V⁻¹ * (ENNReal.ofReal (C₀ * Real.exp (-(c/2)*(W:ℝ)*q)) * θ⁻¹)^(D.erase (Fin.last n)).card *
          ENNReal.ofReal (Real.exp (C * ((n+1 : ℝ)/W))) * P * R * (θ^n * Z)) := by
  obtain ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,H⟩ :=
    exists_crossoverCompactClosedAngularCutIntegral_le k hc hc (G := 0) le_rfl
  refine ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,?_⟩
  intro n W hL hW D hD
  have h := H n W hL hW (by simp) D hD q le_rfl (fun _ => q)
  simpa only [crossoverCompactClosedAngularCutWeight_const_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, neg_mul] using h

end NHBandPoisson
