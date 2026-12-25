module

public import NHBandPoisson.CrossoverCriticalAngularWindows
public import NHBandPoisson.GinibreSpectralBridgeEnergyMoments
public import Mathlib.Analysis.Convex.Jensen

/-! Averaging over cyclic windows bounds every fixed exponential
moment of the total angular energy along a positive-time bridge. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

private theorem sum_ginibreCyclicWindowIndex {L m : ℕ} [NeZero L]
    (h : m≤L) (i : Fin m) (f : Fin L→ℝ) :
    ∑ s, f (ginibreCyclicWindowIndex h s i)=∑ s, f s := by
  simpa only [ginibreCyclicWindowIndex,finCycle_apply,add_comm] using
    (Equiv.sum_comp (finCycle (Fin.castLE h i)) f)

set_option maxHeartbeats 3300000 in
theorem exists_ginibreSpectralHeatBridge_total_energy_fixed_exp_le (k : ℕ) (hk : 0<k)
    {a b A : ℝ} (ha : 0<a) (hab : a≤b) (hA : 0≤A) :
    ∃ t₀ C : ℝ, 0<t₀ ∧ 0<C ∧ ∀ {t : ℝ}, 0<t → t≤t₀ →
      ∀ l : ℕ, 1≤l → a≤(l+1:ℝ)*t → (l+1:ℝ)*t≤b →
      (∫⁻ x, ENNReal.ofReal (Real.exp (A*ginibreTotalStepEnergy x))
        ∂ginibreSpectralHeatBridge k t l)≤ENNReal.ofReal C := by
  obtain ⟨C₀,hC₀,Hwin⟩ := exists_ginibreSpectralHeatBridge_window_bound_of_time_mem k ha hab
  obtain ⟨t₀,B,ht₀,hB,Hstep⟩ :=
    exists_ginibreSpectralHeatStep_fixed_exponentialEnergy_le k hk (A:=3*A) (by positivity)
  refine ⟨t₀,C₀*Real.exp (B*b),ht₀,by positivity,?_⟩
  intro t ht hCut
  have hCore (m n : ℕ) (hm₀ : 0<m) (hm₃ : m+n+1≤3*m) (hn₃ : m+n+1≤3*(n+1))
      (hLow : a≤((m+n:ℕ)+1:ℝ)*t) (hUp : ((m+n:ℕ)+1:ℝ)*t≤b) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (A*ginibreTotalStepEnergy x))
        ∂ginibreSpectralHeatBridge k t (m+n))≤ENNReal.ofReal (C₀*Real.exp (B*b)) := by
    let l := m+n
    have hmL : m≤l+1 := by dsimp only [l]; omega
    let L := (l+1:ℝ)
    let c := A*L/(m:ℝ)
    let ν := ginibreSpectralHeatBridge k t l
    let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
    let e (s : Fin (l+1)) := ginibreCyclicWindowIndex hmL s
    let F (x : Fin m→G[k]) := ENNReal.ofReal (Real.exp (c*ginibreTotalStepEnergy x))
    let G (u : G[k]) := ENNReal.ofReal (Real.exp ((3*A)*ginibreAngularStepEnergy u))
    have hL : 0<L := by dsimp only [L]; positivity
    have hm : 0<(m:ℝ) := by exact_mod_cast hm₀
    have hmT : (m:ℝ)*t≤b := by
      have hh : (m:ℝ)≤L := by dsimp only [L]; exact_mod_cast hmL
      exact (mul_le_mul_of_nonneg_right hh ht.le).trans hUp
    have hc : c≤3*A := by
      have hh : L≤3*(m:ℝ) := by dsimp only [L]; exact_mod_cast hm₃
      apply (div_le_iff₀ hm).mpr
      exact (mul_le_mul_of_nonneg_left hh hA).trans_eq (by ring)
    have hF : Measurable F := ((measurable_ginibreTotalStepEnergy k m).const_mul c).exp.ennreal_ofReal
    have hG : Measurable G := (measurable_ginibreAngularStepEnergy.const_mul (3*A)).exp.ennreal_ofReal
    let _ : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
    have hi : (∫⁻ x, F x ∂Measure.pi (fun _ : Fin m ↦ η))≤ENNReal.ofReal (Real.exp (B*b)) := by
      have hDom (x : Fin m→G[k]) : F x≤∏ i, G (x i) := by
        refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hc (ginibreTotalStepEnergy_nonneg x)))).trans_eq ?_
        unfold G ginibreTotalStepEnergy
        rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
      refine (lintegral_mono hDom).trans ?_
      let _ : MeasureSpace (G[k]) := ⟨η⟩
      have hProd : (∫⁻ x : Fin m→G[k], ∏ i,G (x i) ∂Measure.pi (fun _ : Fin m ↦ η))=
          ∏ _i : Fin m, ∫⁻ x,G x ∂η := lintegral_pi_prod (fun _ : Fin m ↦ G) (fun _ ↦ hG)
      rw [hProd,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      refine (pow_le_pow_left' (Hstep ht hCut) m).trans ?_
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact (show (m:ℝ)*(B*t)=B*((m:ℝ)*t) by ring).le.trans (mul_le_mul_of_nonneg_left hmT hB)
    have hW (s : Fin (l+1)) : (∫⁻ x, F (x ∘ e s) ∂ν)≤
        ENNReal.ofReal C₀*(∫⁻ x, F x ∂Measure.pi (fun _ : Fin m ↦ η)) := by
      have hh : ((m+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) := by exact_mod_cast hn₃
      exact Hwin ht m n hh hLow hUp s F hF
    have hWeights : (∑ _ : Fin (l+1), L⁻¹)=1 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact mul_inv_cancel₀ hL.ne'
    let J (s : Fin (l+1)) (x : Fin (l+1)→G[k]) := ENNReal.ofReal L⁻¹*F (x ∘ e s)
    have hJ₀ (s : Fin (l+1)) : Measurable (fun x : Fin (l+1)→G[k] ↦ F (x ∘ e s)) :=
      hF.comp (measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (e s i)))
    have hJ (s : Fin (l+1)) : Measurable (J s) := measurable_const.mul (hJ₀ s)
    have hPoint (x : Fin (l+1)→G[k]) :
        ENNReal.ofReal (Real.exp (A*ginibreTotalStepEnergy x))≤∑ s, J s x := by
      have hsum : (∑ s : Fin (l+1), ginibreTotalStepEnergy (x ∘ e s))=
          (m:ℝ)*ginibreTotalStepEnergy x := by
        unfold ginibreTotalStepEnergy
        rw [Finset.sum_comm]
        calc
          _ = ∑ _i : Fin m, ∑ s : Fin (l+1), ginibreAngularStepEnergy (x s) :=
            Finset.sum_congr rfl (fun i _ ↦ sum_ginibreCyclicWindowIndex hmL i
              (fun s ↦ ginibreAngularStepEnergy (x s)))
          _ = _ := by simp [nsmul_eq_mul]
      have havg : (∑ s : Fin (l+1), L⁻¹*(c*ginibreTotalStepEnergy (x ∘ e s)))=
          A*ginibreTotalStepEnergy x := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum,hsum]
        dsimp only [c]
        field_simp
      have hj := ConvexOn.map_sum_le convexOn_exp (t:=Finset.univ)
        (w:=fun _ : Fin (l+1) ↦ L⁻¹) (p:=fun s ↦ c*ginibreTotalStepEnergy (x ∘ e s))
        (fun _ _ ↦ inv_nonneg.mpr hL.le) hWeights (fun _ _ ↦ mem_univ _)
      simp only [smul_eq_mul] at hj
      rw [havg] at hj
      refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hL.le) (Real.exp_nonneg _))]
      apply Finset.sum_congr rfl
      intro s _
      exact ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)
    refine (lintegral_mono hPoint).trans ?_
    rw [lintegral_finsetSum Finset.univ (fun s _ ↦ hJ s)]
    calc
      _ ≤ ∑ _ : Fin (l+1), ENNReal.ofReal L⁻¹*(ENNReal.ofReal C₀*ENNReal.ofReal (Real.exp (B*b))) := by
        apply Finset.sum_le_sum
        intro s _
        unfold J
        rw [lintegral_const_mul _ (hJ₀ s)]
        exact mul_le_mul' le_rfl ((hW s).trans (mul_le_mul' le_rfl hi))
      _ = _ := by
        rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ inv_nonneg.mpr hL.le),hWeights,
          ENNReal.ofReal_one,one_mul,ENNReal.ofReal_mul hC₀.le]

  intro l hl hLow hUp
  let m := (l+1)/2
  let n := l-m
  have hmn : m+n=l := by
    have hm : m≤l := by dsimp only [m]; omega
    exact Nat.add_sub_of_le hm
  have hm₀ : 0<m := by dsimp only [m]; omega
  have hm₃ : m+n+1≤3*m := by rw [hmn]; dsimp only [m]; omega
  have hn₃ : m+n+1≤3*(n+1) := by rw [hmn]; dsimp only [m,n]; omega
  let P (l : ℕ) : Prop :=
    (∫⁻ x, ENNReal.ofReal (Real.exp (A*ginibreTotalStepEnergy x))
      ∂ginibreSpectralHeatBridge k t l)≤ENNReal.ofReal (C₀*Real.exp (B*b))
  have h' : P (m+n) := hCore m n hm₀ hm₃ hn₃ (by simpa only [hmn] using hLow)
    (by simpa only [hmn] using hUp)
  change P l
  exact hmn ▸ h'

end NHBandPoisson
