module

public import NHBandPoisson.CrossoverCompactCubicPhasePrefixError

/-! At the critical scale, opening the ring at a safely retained
prefix changes the phase by the square root of the discarded
diffusion time, up to the deterministic lag errors. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

set_option maxHeartbeats 24000000 in
theorem exists_integral_abs_crossoverCompactCubicPhaseCriticalPrefix_le
    (k : ℕ) {D A H r : ℝ} (hD : 0≤D) (hA : 0≤A) (hH : 0≤H) (hr₀ : 0≤r) (hr : r<1) :
    ∃ C>0,∀ {L m N : ℕ} [NeZero L] [NeZero m]
      {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (hm : m<L) (hN : 2*N≤m)
      (z : Fin L→Ω→Matrix (Fin k) (Fin k) ℂ) (hz : ∀ i,MemLp (z i) 6 μ)
      {t W q : ℝ} (ht : 0<t) (ht₁ : t≤1) (hW : 0≤W) (hWt : W*t≤H)
      (hNorm : ∀ i,eLpNorm (z i) 6 μ≤ENNReal.ofReal (A*Real.sqrt t)),
      let len := L-m+2*N
      let start : Fin L := ⟨m-N,by omega⟩
      let e := ginibreCyclicWindowIndex (show len≤L by omega) start
      let b := 1-ginibreAngularIncrementWeight q
      let a := -ginibreAngularIncrementWeight q/b
      let U (x : Ω) := ∑ i∈Finset.univ.filter (fun i : Fin len ↦ N≤ i.val),
        ginibreCyclicAngularCubic a N (fun j ↦ z j x) (e i)
      let F (x : Ω) := crossoverCompactLinearCubicPhase q W (fun j ↦ z j x)
      let P (x : Ω) := crossoverCompactLinearCubicPhase q W (fun j : Fin m ↦ z (Fin.castLE hm.le j) x)
      1/2≤b → |a|≤r → MemLp U 2 μ → (∫ x,(U x)^2 ∂μ)≤D*(len:ℝ)*t^3 →
        (∫ x,|F x-P x| ∂μ)≤C*((L:ℝ)*r^N+Real.sqrt (((len:ℝ)+(N:ℝ)^2)*t)) := by
  let B := 192*(k:ℝ)*(A/(1-r))^3
  let K := (3*(2/(1-r))^3+8)/54
  let C₁ := 2*H*B*K
  let C₂ := H*(8/54)*Real.sqrt (2*(D+B^2))
  have hB : 0≤B := by unfold B; positivity
  have hK : 0≤K := by unfold K; positivity
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hC₂ : 0≤C₂ := by unfold C₂; positivity
  refine ⟨C₁+C₂+1,by linarith only [hC₁,hC₂],?_⟩
  intro L m N instL instM Ω instΩ μ instμ hm hN z hz t W q ht ht₁ hW hWt hNorm len start e b a U F P hb ha hU hU₂
  have hb₀ : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hb' : b⁻¹≤2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hb
    simpa only [one_div,inv_div,div_one,inv_inv] using h
  have hb₃ : (b⁻¹)^3≤8 := by
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hb' 3).trans_eq (by norm_num)
  have hA' : 0≤A*Real.sqrt t := mul_nonneg hA (Real.sqrt_nonneg _)
  have h := integral_abs_crossoverCompactCubicPhase_sub_prefix_le hm hN z hz hW hA' hNorm
    (D*(len:ℝ)*t^3) hb ha hr hU hU₂
  let B' := 192*(k:ℝ)*(A*Real.sqrt t/(1-r))^3
  let K' := (3*(2/(1-r))^3+(b⁻¹)^3)/54
  let d := (b⁻¹)^3/54
  change (∫ x,|F x-P x| ∂μ)≤
    2*(W*(L:ℝ)*B'*K'*r^N)+(W*d)*Real.sqrt (2*(D*(len:ℝ)*t^3+((N:ℝ)*B')^2)) at h
  have hB' : B'=B*(Real.sqrt t)^3 := by
    unfold B' B
    ring
  have hK' : K'≤K := by unfold K' K; linarith only [hb₃]
  have hSqrt : Real.sqrt t≤1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
  have hTail : 2*(W*(L:ℝ)*B'*K'*r^N)≤C₁*((L:ℝ)*r^N) := by
    rw [hB',show (Real.sqrt t)^3=t*Real.sqrt t by
      rw [pow_succ,Real.sq_sqrt ht.le]]
    calc
      _ = (2*(W*t)*B)*(Real.sqrt t*K')*((L:ℝ)*r^N) := by ring
      _ ≤ _ := by
        have hK'₀ : 0≤K' := by unfold K'; positivity
        have hk : Real.sqrt t*K'≤K := (mul_le_of_le_one_left hK'₀ hSqrt).trans hK'
        unfold C₁
        gcongr
  have hRt : (Real.sqrt t)^6=t^3 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,Real.sq_sqrt ht.le]
  have hZ : D*(len:ℝ)*t+((N:ℝ)*B)^2*t≤(D+B^2)*(((len:ℝ)+(N:ℝ)^2)*t) := by
    have h₁ : 0≤D*(N:ℝ)^2*t := by positivity
    have h₂ : 0≤B^2*(len:ℝ)*t := by positivity
    nlinarith only [h₁,h₂]
  have hInside : 2*(D*(len:ℝ)*t^3+((N:ℝ)*B')^2)≤
      t^2*(2*(D+B^2)*(((len:ℝ)+(N:ℝ)^2)*t)) := by
    rw [hB',show ((N:ℝ)*(B*(Real.sqrt t)^3))^2=((N:ℝ)*B)^2*(Real.sqrt t)^6 by ring,hRt]
    have h'' := mul_le_mul_of_nonneg_left hZ (show 0≤2*t^2 by positivity)
    nlinarith only [h'']
  have hMid :
      (W*d)*Real.sqrt (2*(D*(len:ℝ)*t^3+((N:ℝ)*B')^2))≤
        C₂*Real.sqrt (((len:ℝ)+(N:ℝ)^2)*t) := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hInside) (show 0≤W*d by unfold d; positivity)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le,Real.sqrt_mul (show 0≤2*(D+B^2) by positivity)]
    calc
      _ = (W*t)*d*Real.sqrt (2*(D+B^2))*Real.sqrt (((len:ℝ)+(N:ℝ)^2)*t) := by ring
      _ ≤ _ := by
        have hd : d≤8/54 := div_le_div_of_nonneg_right hb₃ (by norm_num)
        unfold C₂
        gcongr
  refine h.trans ((add_le_add hTail hMid).trans ?_)
  have h₁ : 0≤(L:ℝ)*r^N := by positivity
  have h₂ : 0≤Real.sqrt (((len:ℝ)+(N:ℝ)^2)*t) := Real.sqrt_nonneg _
  nlinarith only [mul_nonneg hC₂ h₁,mul_nonneg hC₁ h₂,h₁,h₂]

end NHBandPoisson
