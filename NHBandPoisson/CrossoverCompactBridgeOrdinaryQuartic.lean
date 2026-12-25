module

public import NHBandPoisson.CrossoverCompactBridgeAdjacentVarying
public import NHBandPoisson.CrossoverCompactStandardizedQuartic
public import NHBandPoisson.CrossoverCompactStandardFilterCoordinates
public import NHBandPoisson.CrossoverProbabilityEnergyTransfer

/-! The ordinary compact action quartic averaged along the bridge
converges to its stationary adjacent Gaussian mean at critical width. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => (Fin k×Fin k→ℝ)

set_option maxHeartbeats 13000000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_ordinaryQuartic
    (k : ℕ) (hk : 0<k) {δ s T S qMax q₀ : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (l : ℕ→ℕ) (t W q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax) (hq₀ : q₀∈Icc (0:ℝ) qMax) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
      let a₀ := ginibreAngularIncrementWeight q₀
      let b₀ := 1-a₀
      let d := -a₀/b₀
      let r := Real.sqrt ((b₀⁻¹)^2/(1-d^2))
      let c := (T*S)*(∫ x,crossoverCompactStandardizedQuartic q₀
        (r • x.2,b₀⁻¹ • x.1+(d*r) • x.2) ∂γ.prod γ)
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let Z n (x : Fin (l n+1)→G[k]) :=
        let p : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        let y := ginibreCyclicLinearFilterInverse p a (1-a) (l n+1) (ζ ∘ x)
        W n*∑ i,(crossoverCompactAngularLogQuartic (q n) (y (p i)) (y i)).re
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x-c| }) atTop (𝓝 0) := by
  let w n := W n*(t n)^2
  let a n := ginibreAngularIncrementWeight (q n)
  let b n := 1-a n
  let a₀ := ginibreAngularIncrementWeight q₀
  let b₀ := 1-a₀
  have ha : Tendsto a atTop (𝓝 a₀) :=
    tendsto_ginibreAngularIncrementWeight_of_bulk (hq₀.2.trans_lt hqMax₁) q hq
  have hb : Tendsto b atTop (𝓝 b₀) := ha.const_sub 1
  have hβ (n : ℕ) : 1/2≤b n :=
    (ginibreAngularIncrementWeight_contracts (q n) (hRange n).1 ((hRange n).2.trans_lt hqMax₁)).1
  obtain ⟨hβ₀,hα₀⟩ := ginibreAngularIncrementWeight_contracts q₀ hq₀.1 (hq₀.2.trans_lt hqMax₁)
  have hScale : Tendsto (fun n ↦ (l n+1:ℝ)*w n) atTop (𝓝 (T*S)) := by
    convert hTime.mul hWidth using 1
    funext n
    dsimp only [w]
    ring
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [w,pow_two,← mul_assoc,mul_zero] using hWidth.mul ht₀
  have hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(w n)^2) atTop (𝓝 0) := by
    simpa only [pow_two,mul_assoc,mul_zero] using hScale.mul hw
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hAdjacent⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_adjacentVaryingScore
      k hk hδ hs hT l t w ht ht₀ hTime hl hScale hSmall a b ha hb
      (Eventually.of_forall hβ) hβ₀ hα₀
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro γ _ _ d r c ν Z e he
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let F (q' : ℝ) := crossoverCompactStandardizedQuartic (k:=k) q'
  let p (n : ℕ) : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
  let y n := crossoverCompactStandardizedLog ζ (t n)
  let v n (x : Fin (l n+1)→G[k]) := ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (y n ∘ x)
  let U n (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) := (v n x (p n i),v n x i)
  let X n (x : Fin (l n+1)→G[k]) := w n*∑ i,F (q n) (U n i x)
  let Y n (x : Fin (l n+1)→G[k]) := w n*∑ i,F q₀ (U n i x)
  have hZ (n : ℕ) (x : Fin (l n+1)→G[k]) : Z n x=X n x := by
    change W n*(∑ i,(crossoverCompactAngularLogQuartic (q n)
      (ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (ζ ∘ x) (p n i))
      (ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (ζ ∘ x) i)).re)=_
    have hRead (i : Fin (l n+1)) := cyclicInverse_log_eq_crossoverCompactFrobeniusCoordinates
      (p n) (ht n) (a n) (b n) (l n+1) ζ hHerm x i
    have hPow : (Real.sqrt (t n))^4=(t n)^2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (ht n).le]
    simp_rw [hRead,crossoverCompactAngularLogQuartic_real_smul,hPow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← Finset.mul_sum]
    dsimp only [X,w,F,U,v,crossoverCompactStandardizedQuartic]
    ring
  simp only [hZ]
  obtain ⟨D,hD,hScore⟩ := exists_norm_crossoverCompactStandardizedQuartic_bounds hk
  have hY : ∀ b>0,Tendsto (fun n ↦ (ν n).real {x | b < |Y n x-c| }) atTop (𝓝 0) :=
    hAdjacent 3 (by decide) D hD (F q₀) (continuous_crossoverCompactStandardizedQuartic q₀)
      (hScore q₀ hq₀.1 (hq₀.2.trans hqMax₁.le)).1 (hScore q₀ hq₀.1 (hq₀.2.trans hqMax₁.le)).2
  have hDiff (q' : ℝ) (x : V[k]×V[k]) : |F q' x-F q₀ x|≤(2*D*|q'-q₀|)*‖x‖^4 := by
    rw [crossoverCompactStandardizedQuartic_parameter_sub,abs_mul]
    have h₁ : |F 1 x|≤D*‖x‖^4 := by rw [← Real.norm_eq_abs]; exact (hScore 1 zero_le_one le_rfl).1 x
    have h₀ : |F 0 x|≤D*‖x‖^4 := by rw [← Real.norm_eq_abs]; exact (hScore 0 le_rfl zero_le_one).1 x
    have h := (abs_sub (F 1 x) (F 0 x)).trans (add_le_add h₁ h₀)
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  obtain ⟨C,hC,hMom₄⟩ := hMom 4 (by decide)
  obtain ⟨B,hB,hMarg⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ 4 hC.le hMom₄
  obtain ⟨ρ,⟨hρ₀,hρ⟩,hRatio⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  let B₀ := 4*B/(1-ρ)^2
  have hB₀ : 0≤B₀ := by dsimp only [B₀]; positivity
  let M := (|T*S|+1)*B₀^4
  let E n (x : Fin (l n+1)→G[k]) := |w n| *(∑ i,‖U n i x‖^4)
  have hW : ∀ᶠ n in atTop,|w n| *(l n+1:ℝ)≤|T*S|+1 := by
    have h := hScale.abs.eventually_le_const (show |T*S| < |T*S| + 1 by linarith)
    filter_upwards [h] with n hn
    rwa [abs_mul,abs_of_nonneg (by positivity : 0≤(l n+1:ℝ)),mul_comm] at hn
  have hE : ∀ᶠ n in atTop,Integrable (E n) (ν n) ∧ (∫ x,E n x ∂ν n)≤M := by
    filter_upwards [hW,hMarg] with n hWn hn
    have hSite (i : Fin (l n+1)) :
        Integrable (fun x ↦ ‖U n i x‖^4) (ν n) ∧ (∫ x,‖U n i x‖^4 ∂ν n)≤B₀^4 := by
      have h := (memLp_and_eLpNorm_crossoverAdjacentInverse_tail_le (ν n)
        (by norm_num : (1:ℝ≥0∞)≤4) (p n) (fun i x ↦ y n (x i)) hB hn
        (hβ n) (hRatio (q n) (hRange n)) hρ (show 0+1≤l n+1 by omega) i).1
      exact ⟨h.1.integrable_norm_pow',integral_norm_pow_le_of_eLpNorm_le_ofReal
        (ν n) (show 0<(4:ℕ) by decide) hB₀ h.1 h.2⟩
    refine ⟨(integrable_finsetSum _ fun i _ ↦ (hSite i).1).const_mul _,?_⟩
    dsimp only [E]
    rw [integral_const_mul,integral_finsetSum _ fun i _ ↦ (hSite i).1]
    calc
      _ ≤ |w n| *(∑ _i : Fin (l n+1),B₀^4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hSite i).2) (abs_nonneg _)
      _ = (|w n| *(l n+1:ℝ))*B₀^4 := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,nsmul_eq_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hWn (by positivity)
  apply tendsto_measureReal_abs_of_energy_error ν X Y E (fun _ ↦ ∅) (by positivity : 0≤M)
    (fun _ ↦ 0) tendsto_const_nhds (by simp) (fun _ _ ↦ by dsimp only [E]; positivity) hE hY _ he
  intro u hu
  have hCoeff := (hq.sub_const q₀).abs.const_mul (2*D)
  rw [sub_self,abs_zero,mul_zero] at hCoeff
  filter_upwards [hCoeff.eventually_le_const hu] with n hn x _
  dsimp only [X,Y,E]
  rw [← mul_sub,abs_mul,← Finset.sum_sub_distrib,add_zero]
  have hBound : |∑ i,(F (q n) (U n i x)-F q₀ (U n i x))|≤u*(∑ i,‖U n i x‖^4) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (hDiff (q n) _).trans (mul_le_mul_of_nonneg_right hn (by positivity)))
  exact (mul_le_mul_of_nonneg_left hBound (abs_nonneg _)).trans_eq (by ring)

end NHBandPoisson
