module

public import NHBandPoisson.CrossoverCompactBridgeGaussianBlockLimit
public import NHBandPoisson.CrossoverCompactFrobeniusTracePairing

/-! Fixed integer-lag empirical Frobenius products of the standardized
compact heat-bridge logarithms converge to white-noise covariances. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

local notation "F[" k "]" => Fin k × Fin k
local notation "V[" k "]" => (F[k] → ℝ)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactFrobeniusDot {k : ℕ} (x y : V[k]) : ℝ := ∑ p, x p*y p

theorem continuous_crossoverCompactFrobeniusDot {k : ℕ} :
    Continuous (fun x : V[k] × V[k] ↦ crossoverCompactFrobeniusDot x.1 x.2) := by
  unfold crossoverCompactFrobeniusDot
  fun_prop

theorem norm_crossoverCompactFrobeniusDot_le {k : ℕ} (x y : V[k]) :
    ‖crossoverCompactFrobeniusDot x y‖ ≤ (k:ℝ)^2*‖x‖*‖y‖ := by
  unfold crossoverCompactFrobeniusDot
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ : F[k] ↦ ‖x‖*‖y‖) fun p _ ↦ ?_).trans_eq ?_)
  · rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x p) (norm_le_pi_norm y p) (norm_nonneg _) (norm_nonneg _)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring

set_option maxHeartbeats 4400000 in
theorem integral_crossoverCompactFrobeniusDot_gaussianProduct (k : ℕ) {I : Type*} [Fintype I]
    [DecidableEq I] (i j : I) :
    let γ := Measure.pi (fun _ : F[k] ↦ gaussianReal 0 1)
    let μ := Measure.pi (fun _ : I ↦ γ)
    (∫ x : I → V[k], crossoverCompactFrobeniusDot (x i) (x j) ∂μ) =
      if i=j then (k:ℝ)^2 else 0 := by
  intro γ μ
  let η := gaussianReal 0 1
  let e (i : I) (p : F[k]) (x : I → V[k]) := x i p
  have he (i : I) (p : F[k]) : MeasurePreserving (e i p) μ η :=
    (measurePreserving_eval (fun _ : F[k] ↦ η) p).comp
      (measurePreserving_eval (fun _ : I ↦ γ) i)
  have hLp (i : I) (p : F[k]) : MemLp (e i p) 2 μ :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (he i p)
  have hZero (i : I) (p : F[k]) : (∫ x, e i p x ∂μ)=0 := by
    have h := integral_map (he i p).aemeasurable continuous_id.aestronglyMeasurable
    change (∫ y : ℝ, y ∂Measure.map (e i p) μ) = _ at h
    rw [(he i p).map_eq] at h
    exact h.symm.trans integral_id_gaussianReal
  have hSq (i : I) (p : F[k]) : (∫ x, (e i p x)^2 ∂μ)=1 := by
    have h := integral_map (he i p).aemeasurable (continuous_id.pow 2).aestronglyMeasurable
    change (∫ y : ℝ, y^2 ∂Measure.map (e i p) μ) = (∫ x, (e i p x)^2 ∂μ) at h
    rw [(he i p).map_eq] at h
    simpa only [NNReal.coe_one] using h.symm.trans (integral_sq_gaussianReal_zero 1)
  have hP (p : F[k]) : (∫ x, e i p x*e j p x ∂μ) = if i=j then 1 else 0 := by
    by_cases h : i=j
    · subst j
      simpa only [ite_true, pow_two] using hSq i p
    · have hInd : iIndepFun (fun i (x : I → V[k]) ↦ x i) μ :=
        iIndepFun_pi (X:=fun _ ↦ id) (fun _ ↦ aemeasurable_id)
      have hM : Measurable (Function.eval p : V[k] → ℝ) := measurable_pi_apply p
      have hE := ((hInd.indepFun h).comp hM hM).integral_mul_eq_mul_integral
        (hLp i p).aestronglyMeasurable (hLp j p).aestronglyMeasurable
      change (∫ x, e i p x*e j p x ∂μ)=(∫ x, e i p x ∂μ)*(∫ x, e j p x ∂μ) at hE
      simpa only [h, ite_false, hZero, zero_mul] using hE
  change (∫ x, ∑ p, e i p x*e j p x ∂μ) = _
  have hInt (p : F[k]) : Integrable (fun x ↦ e i p x*e j p x) μ :=
    (hLp i p).integrable_mul (hLp j p)
  rw [integral_finsetSum _ fun p _ ↦ hInt p]
  simp only [hP, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  split_ifs <;> simp [nsmul_eq_mul, Nat.cast_mul, pow_two]

def crossoverCompactFrobeniusLagSum {k L : ℕ} [NeZero L] (d : Fin L) (z : Fin L → V[k]) : ℝ :=
  ∑ i, crossoverCompactFrobeniusDot (z i) (z (i+d))

theorem crossoverCompactFrobeniusLagSum_neg {k L : ℕ} [NeZero L]
    (d : Fin L) (z : Fin L → V[k]) :
    crossoverCompactFrobeniusLagSum (-d) z = crossoverCompactFrobeniusLagSum d z := by
  unfold crossoverCompactFrobeniusLagSum
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun i : Fin L ↦ crossoverCompactFrobeniusDot (z i) (z (i+ -d)))]
  simp only [Equiv.coe_addRight, add_assoc, add_neg_cancel, add_zero,
    crossoverCompactFrobeniusDot, mul_comm]

set_option maxHeartbeats 7300000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_frobeniusLag
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]), 0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u, ζ u⁻¹= -ζ u) ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u, ‖ζ u‖≤s) ∧
      (∀ j : ℕ, 0<j → ∃ C>0, ∀ t : ℝ, 0<t → t≤1 →
        let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (d : ℤ) (e : ℝ), 0<e →
        Tendsto (fun n ↦ (ginibreSpectralHeatBridge k (t n) (l n)).real
          {x | e < |t n*crossoverCompactFrobeniusLagSum (Int.cast d)
            (crossoverCompactStandardizedLog ζ (t n) ∘ x)-(if d=0 then T*(k:ℝ)^2 else 0)|})
          atTop (𝓝 0) := by
  have hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(t n)^2) atTop (𝓝 0) := by
    simpa only [pow_two,mul_assoc,mul_zero] using hTime.mul ht₀
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hBlock⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_gaussianBlockScore
      k hk hδ hs hT l t t ht ht₀ hTime hl hTime hSmall
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro d e he
  let N := d.natAbs
  let f (z : Fin (N+1) → V[k]) := crossoverCompactFrobeniusDot (z 0) (z (Fin.last N))
  have hf : Continuous f := by
    unfold f crossoverCompactFrobeniusDot
    fun_prop
  have hGrowth (z : Fin (N+1) → V[k]) : ‖f z‖≤(k:ℝ)^2*∑ i, ‖z i‖^2 := by
    let S := ∑ i, ‖z i‖^2
    have hS : 0≤S := by unfold S; positivity
    have hOne (i : Fin (N+1)) : ‖z i‖≤Real.sqrt S :=
      (Real.le_sqrt (norm_nonneg _) hS).2
        (Finset.single_le_sum (f:=fun i ↦ ‖z i‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _))
    refine (norm_crossoverCompactFrobeniusDot_le _ _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change ‖z 0‖*‖z (Fin.last N)‖≤S
    rw [← Real.sq_sqrt hS, pow_two]
    exact mul_le_mul (hOne _) (hOne _) (norm_nonneg _) (Real.sqrt_nonneg _)
  have h := hBlock N 2 (by norm_num) ((k:ℝ)^2) (sq_nonneg _) f hf hGrowth e he
  have hMean := integral_crossoverCompactFrobeniusDot_gaussianProduct k (0:Fin (N+1)) (Fin.last N)
  have hLast : (0:Fin (N+1))=Fin.last N ↔ d=0 := by
    rw [Fin.ext_iff, Fin.val_zero, Fin.val_last, eq_comm, Int.natAbs_eq_zero]
  simp only [f, hMean, hLast, mul_ite, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually_ge_atTop N] with n hn
  have hLarge : N+1≤l n+1 := by omega
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,dite_eq_left hLarge]
  have hScore : (∑ i, crossoverCyclicBlockScore hLarge (fun z ↦
      f (crossoverCompactStandardizedLog ζ (t n) ∘ z)) x i) =
      crossoverCompactFrobeniusLagSum (Int.cast d) (crossoverCompactStandardizedLog ζ (t n) ∘ x) := by
    have hAtZero (i : Fin (l n+1)) : ginibreCyclicWindowIndex hLarge i 0=i := by
      simp [ginibreCyclicWindowIndex,finCycle_apply]
    have hAtLast (i : Fin (l n+1)) : ginibreCyclicWindowIndex hLarge i (Fin.last N) =
        i+(N:Fin (l n+1)) := by
      unfold ginibreCyclicWindowIndex
      rw [finCycle_apply, add_comm (Fin.castLE hLarge (Fin.last N)) i]
      congr 1
      exact Fin.ext (by rw [Fin.val_castLE,Fin.val_last,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
    have hLag : (∑ i, crossoverCyclicBlockScore hLarge (fun z ↦
        f (crossoverCompactStandardizedLog ζ (t n) ∘ z)) x i) =
        crossoverCompactFrobeniusLagSum (N:Fin (l n+1)) (crossoverCompactStandardizedLog ζ (t n) ∘ x) := by
      simp only [crossoverCyclicBlockScore, f, Function.comp_apply,hAtZero,hAtLast,
        crossoverCompactFrobeniusLagSum]
    rw [hLag]
    cases d with
    | ofNat d => rfl
    | negSucc d =>
      change _ = crossoverCompactFrobeniusLagSum (-(N:Fin (l n+1)))
        (crossoverCompactStandardizedLog ζ (t n) ∘ x)
      rw [crossoverCompactFrobeniusLagSum_neg]
  rw [hScore]

end NHBandPoisson
