module

public import NHBandPoisson.GinibreOrbitalDeterminantRecursion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The determinant recursion for powers on a positive interlacing box
is the integration step for principal-minor transforms of Haar orbits. -/

public noncomputable section

open Function Matrix MeasureTheory Set

namespace NHBandPoisson

local notation "V[" n "]" => Fin n → ℝ

private theorem integral_Ioo_crossoverPower {l r c : ℝ} (hl : 0<l) (hlr : l≤r) (hc : c≠0) :
    (∫ t in Ioo l r, Real.exp ((c-1)*Real.log t)) =
      (Real.exp (c*Real.log r)-Real.exp (c*Real.log l))/c := by
  have h₀ : (0:ℝ) ∉ Set.uIcc l r := by
    rw [Set.uIcc_of_le hlr]
    exact fun h ↦ (not_le_of_gt hl) h.1
  have h₁ : c-1 ≠ (-1:ℝ) := by intro h; apply hc; linarith
  have h := integral_rpow (a := l) (b := r) (r := c-1) (Or.inr ⟨h₁,h₀⟩)
  rw [intervalIntegral.integral_of_le hlr,integral_Ioc_eq_integral_Ioo,sub_add_cancel,
    Real.rpow_def_of_pos (hl.trans_le hlr),Real.rpow_def_of_pos hl,mul_comm (Real.log r),
    mul_comm (Real.log l)] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change Real.exp ((c-1)*Real.log t) = t ^ (c-1)
  rw [Real.rpow_def_of_pos (hl.trans ht.1),mul_comm]

theorem integral_crossoverConePowerAlternant_interlace {n : ℕ} (a : V[n+1])
    (ha : Monotone a) (ha₀ : ∀ i, 0<a i) (c : V[n]) (hc : ∀ j, c j≠0) :
    (∫ b in ginibreInterlaceDomain a,
      (ginibreOrbitalExpMatrix (Real.log ∘ b) (fun j ↦ c j-1)).det) =
      (Matrix.of fun i j : Fin n ↦
        (Real.exp (c j*Real.log (a i.succ))-Real.exp (c j*Real.log (a i.castSucc)))/c j).det := by
  rw [ginibreInterlaceDomain_eq_box]
  let μ (i : Fin n) : Measure ℝ := volume.restrict (Ioo (a i.castSucc) (a i.succ))
  have hμ : (volume : Measure V[n]).restrict
      (univ.pi (fun i : Fin n ↦ Ioo (a i.castSucc) (a i.succ))) = Measure.pi μ :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _
  rw [hμ]
  change (∫ b, (Matrix.of fun i j : Fin n ↦ Real.exp ((c j-1)*Real.log (b i))).det ∂Measure.pi μ) = _
  have hF (i j : Fin n) : Integrable (fun t ↦ Real.exp ((c j-1)*Real.log t)) (μ i) := by
    have hL : ContinuousOn Real.log (Icc (a i.castSucc) (a i.succ)) :=
      fun t ht ↦ (Real.continuousAt_log ((ha₀ i.castSucc).trans_le ht.1).ne').continuousWithinAt
    exact ((Real.continuous_exp.comp_continuousOn (hL.const_mul _)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_ginibreDet_rows μ (fun _ j t ↦ Real.exp ((c j-1)*Real.log t)) hF]
  congr 1
  ext i j
  exact integral_Ioo_crossoverPower (ha₀ i.castSucc) (ha Fin.castSucc_lt_succ.le) (hc j)

theorem det_crossoverConePowerAlternant_recursion {n : ℕ} (a x : V[n+1])
    (ha : Monotone a) (ha₀ : ∀ i, 0<a i) (hx : StrictMono x) :
    (ginibreOrbitalExpMatrix (Real.log ∘ a) x).det =
      Real.exp (x (Fin.last n)*(∑ i, Real.log (a i))) *
      ((∫ b in ginibreInterlaceDomain a,
          (ginibreOrbitalExpMatrix (Real.log ∘ b) (fun j ↦ x j.castSucc-x (Fin.last n)-1)).det) *
        ∏ j : Fin n, (x (Fin.last n)-x j.castSucc)) := by
  let t := x (Fin.last n)
  let c (j : Fin n) := x j.castSucc-t
  let g (j : Fin n) := t-x j.castSucc
  let A := ginibreOrbitalExpMatrix (Real.log ∘ a) x
  let B := ginibreOrbitalExpMatrix (Real.log ∘ a) (fun i ↦ x i-t)
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (Real.exp (c j*Real.log (a i.succ))-Real.exp (c j*Real.log (a i.castSucc)))/c j
  have hA : A = Matrix.diagonal (fun i ↦ Real.exp (t*Real.log (a i)))*B := by
    ext i j
    rw [Matrix.diagonal_mul]
    change Real.exp (x j*Real.log (a i)) =
      Real.exp (t*Real.log (a i))*Real.exp ((x j-t)*Real.log (a i))
    rw [← Real.exp_add]
    congr 1
    ring
  have hB₀ (i : Fin (n+1)) : B i (Fin.last n)=1 := by
    simp [B,ginibreOrbitalExpMatrix,t]
  have hg (j : Fin n) : g j≠0 := (sub_pos.mpr (hx j.isLt)).ne'
  have hc (j : Fin n) : c j≠0 := sub_ne_zero.mpr (hx j.isLt).ne
  have hB : B.det = (E*Matrix.diagonal g).det := by
    rw [det_ginibreAdjacentRows B hB₀]
    congr 1
    ext i j
    rw [Matrix.mul_diagonal]
    change Real.exp (c j*Real.log (a i.castSucc))-Real.exp (c j*Real.log (a i.succ)) =
      ((Real.exp (c j*Real.log (a i.succ))-Real.exp (c j*Real.log (a i.castSucc)))/c j)*g j
    have hcg : c j = -g j := by unfold c g; ring
    rw [hcg,div_neg,← neg_div,div_mul_cancel₀ _ (hg j)]
    ring
  have hE : (∫ b in ginibreInterlaceDomain a, (ginibreOrbitalExpMatrix (Real.log ∘ b)
      (fun j ↦ c j-1)).det) = E.det :=
    integral_crossoverConePowerAlternant_interlace a ha ha₀ c hc
  change A.det = Real.exp (t*∑ i, Real.log (a i)) * (_*∏ j, g j)
  rw [hA,Matrix.det_mul,Matrix.det_diagonal,← Real.exp_sum,← Finset.mul_sum,hB,
    Matrix.det_mul,Matrix.det_diagonal,hE]

end NHBandPoisson
