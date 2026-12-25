module

public import NHBandPoisson.GinibreOutsideChartSourceCombination

/-! The radial failure and the angular defect have exponential decay
after factoring the volume of the angular Gaussian. -/

@[expose] public noncomputable section

open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem ginibreWishartRadialFailureEnvelope_eq_real (k l W p : ℕ) (ε : ℝ) :
    let b := 4*(k:ℝ)^2
    let r := ginibreWishartTwoSidedRate ε
    ginibreWishartRadialFailureEnvelope k (l+1) W p ε=
      ENNReal.ofReal ((l+1:ℝ)*Real.sqrt b*
        Real.exp (2*(k:ℝ)*(p:ℝ)+((l:ℝ)/2)*Real.log (1+b)-r*(W:ℝ)/4)) := by
  intro b r
  let L := (l+1:ℝ)
  have hL : 0≤L := by unfold L; positivity
  have hb : 0≤b := by unfold b; positivity
  have hB : 0<1+b := by linarith only [hb]
  let X := L*Real.exp (4*(k:ℝ)*(p:ℝ))
  let Y := L*(b*Real.exp (-r*(W:ℝ)/2)*(1+b)^l)
  have hX : 0≤X := by unfold X; positivity
  have hY : 0≤Y := by unfold Y; positivity
  have hXC : ((l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (4*(k:ℝ)*(p:ℝ)))=ENNReal.ofReal X := by
    unfold X L
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_succ]
  have hYC : ((l+1:ℕ):ℝ≥0∞)*(ENNReal.ofReal (b*Real.exp (-r*(W:ℝ)/2))*
      (1+ENNReal.ofReal b)^l)=ENNReal.ofReal Y := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hb,← ENNReal.ofReal_pow hB.le,
      ← ENNReal.ofReal_mul (mul_nonneg hb (Real.exp_nonneg _)),← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_succ]
  unfold ginibreWishartRadialFailureEnvelope
  dsimp only
  rw [Nat.add_sub_cancel,hXC,hYC,ENNReal.ofReal_rpow_of_nonneg hX (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hY (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hX _),← Real.mul_rpow hX hY,← Real.sqrt_eq_rpow]
  congr 1
  let E := 2*(k:ℝ)*(p:ℝ)+((l:ℝ)/2)*Real.log (1+b)-r*(W:ℝ)/4
  have hPow : (1+b)^l=Real.exp ((l:ℝ)*Real.log (1+b)) := by
    rw [Real.exp_nat_mul,Real.exp_log hB]
  have hXY : X*Y=(L*L)*(b*Real.exp (2*E)) := by
    unfold X Y
    rw [hPow]
    calc
      _ = (L*L)*(b*(Real.exp (4*(k:ℝ)*(p:ℝ))*Real.exp (-r*(W:ℝ)/2)*
        Real.exp ((l:ℝ)*Real.log (1+b)))) := by ring
      _ = _ := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 3
        unfold E
        ring
  rw [hXY,Real.sqrt_mul (mul_nonneg hL hL),Real.sqrt_mul hb,Real.sqrt_mul_self hL]
  have hS : Real.sqrt (Real.exp (2*E))=Real.exp E := by
    rw [show 2*E=E+E by ring,Real.exp_add,Real.sqrt_mul_self (Real.exp_nonneg _)]
  rw [hS,mul_assoc]

theorem ginibreHaarGaussianStepEnvelope_le_width
    (k n : ℕ) {c : ℝ} (hc : 0<c) (hn : 0<n) (hKn : k≤n) {t : ℝ}
    (ht : c*(n:ℝ)≤t) :
    let b := ((k*k:ℕ):ℝ)/2
    let A := (20*(k:ℝ)^3)^(k*k)*Real.Gamma (b+1)*(c/2)^(-b)
    ginibreHaarGaussianStepEnvelope k t≤ENNReal.ofReal (A*((k+n:ℕ):ℝ)^(-b)) := by
  intro b A
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hW : 0<((k+n:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.add_pos_right k hn)
  have hbase : (c/2)*((k+n:ℕ):ℝ)≤t := by
    refine le_trans ?_ ht
    rw [Nat.cast_add]
    have hk : (k:ℝ)≤n := Nat.cast_le.mpr hKn
    nlinarith only [mul_le_mul_of_nonneg_left hk hc.le]
  have hb : 0≤b := by unfold b; positivity
  have hA : 0≤(20*(k:ℝ)^3)^(k*k)*Real.Gamma (b+1) :=
    mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
  unfold ginibreHaarGaussianStepEnvelope
  apply ENNReal.ofReal_le_ofReal
  change (20*(k:ℝ)^3)^(k*k)*Real.Gamma (b+1)*t^(-b)≤_
  calc
    _ ≤ (20*(k:ℝ)^3)^(k*k)*Real.Gamma (b+1)*(((c/2)*((k+n:ℕ):ℝ))^(-b)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr hb)) hA
    _ = _ := by rw [Real.mul_rpow (by positivity : 0≤c/2) hW.le,mul_assoc]; unfold A; ac_rfl


theorem exists_ginibreOutsideChartAngularRadialEnvelope_le
    (k : ℕ) {c ε θ : ℝ} (hc : 0<c) (hε : 0<ε) (hε₁ : ε<1) (hθ : 0≤θ) :
    ∃ C : ℝ, 0<C ∧ ∀ (l n : ℕ), 0<n → k≤n →
      let W := k+n
      let p := 2*ginibreRingSpecialDimension k l
      let d := ((k*k:ℕ):ℝ)/2
      let u := min (ginibreWishartTwoSidedRate ε/4) (c*θ/2)
      ginibreOutsideChartAngularRadialEnvelope k (l+1) W p (c*(n:ℝ)) ε θ≤
        ENNReal.ofReal ((((W:ℝ)^(-d))^l)*Real.exp (-u*(W:ℝ)+C*(l+1:ℝ))) := by
  let d := ((k*k:ℕ):ℝ)/2
  let A := (20*(k:ℝ)^3)^(k*k)*Real.Gamma (d+1)*(c/2)^(-d)
  let b := 4*(k:ℝ)^2
  let C₀ := 8*(k:ℝ)^3+Real.log (1+b)/2
  let C := C₀+1+Real.sqrt b+A
  have hb : 0≤b := by unfold b; positivity
  have hA : 0≤A := by
    unfold A
    exact mul_nonneg (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by unfold d; positivity)).le)
      (Real.rpow_nonneg (by positivity) _)
  have hLog : 0≤Real.log (1+b) := Real.log_nonneg (le_add_of_nonneg_right hb)
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro l n hn hKn W p d' u
  let t := c*(n:ℝ)
  let L := (l+1:ℝ)
  let Q := (W:ℝ)^(-d)
  let τ := Real.exp (-u*(W:ℝ)+C₀*L)
  let r := ginibreWishartTwoSidedRate ε
  let G := 2*(k:ℝ)*(p:ℝ)+((l:ℝ)/2)*Real.log (1+b)
  have hQ : 0≤Q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA' : 0≤A*Q := mul_nonneg hA hQ
  have hW : 0≤(W:ℝ) := Nat.cast_nonneg _
  have hL : 1≤L := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hL₀ : 0≤L := zero_le_one.trans hL
  have ht : 0<t := mul_pos hc (Nat.cast_pos.mpr hn)
  have hG : G=C₀*(l:ℝ) := by
    unfold G C₀ p ginibreRingSpecialDimension
    push_cast
    ring
  have hGL : G≤C₀*L := by
    rw [hG]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC₀
  have hFail : ginibreWishartRadialFailureEnvelope k (l+1) W p ε≤
      ENNReal.ofReal (L*Real.sqrt b*τ) := by
    rw [ginibreWishartRadialFailureEnvelope_eq_real]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hu : u≤r/4 := min_le_left _ _
    have hh := mul_le_mul_of_nonneg_right hu hW
    change G-r*(W:ℝ)/4≤-u*(W:ℝ)+C₀*L
    nlinarith only [hh,hGL]
  have hMom : ginibreWishartRadialMomentEnvelope k (l+1) p*
      ENNReal.ofReal (Real.exp (-t*θ))≤ENNReal.ofReal (L*τ) := by
    unfold ginibreWishartRadialMomentEnvelope
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_succ,
      ← ENNReal.ofReal_mul (mul_nonneg hL₀ (Real.exp_nonneg _)),mul_assoc,← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL₀
    have hnt : (c/2)*(W:ℝ)≤t := by
      unfold W t
      rw [Nat.cast_add]
      nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hKn : (k:ℝ)≤n) hc.le]
    have hu : u≤c*θ/2 := min_le_right _ _
    have hθ' := mul_le_mul_of_nonneg_right hnt hθ
    have hu' := mul_le_mul_of_nonneg_right hu hW
    have hG' : 2*(k:ℝ)*(p:ℝ)≤G := by unfold G; exact le_add_of_nonneg_right (by positivity)
    nlinarith only [hθ',hu',hG',hGL]
  have hC₁ := ginibreHaarGaussianStepEnvelope_le_width k n hc hn hKn (show t≤2*t by linarith only [ht])
  have hC₂ := ginibreHaarGaussianStepEnvelope_le_width k n hc hn hKn (show t≤t from le_rfl)
  change ginibreHaarGaussianStepEnvelope k (2*t)≤ENNReal.ofReal (A*Q) at hC₁
  change ginibreHaarGaussianStepEnvelope k t≤ENNReal.ofReal (A*Q) at hC₂
  unfold ginibreOutsideChartAngularRadialEnvelope
  rw [Nat.add_sub_cancel]
  refine (add_le_add (mul_le_mul' hFail (pow_le_pow_left' hC₁ l))
    (mul_le_mul' hMom (pow_le_pow_left' hC₂ l))).trans ?_
  rw [← ENNReal.ofReal_pow hA',← ENNReal.ofReal_mul (show 0≤L*Real.sqrt b*τ by positivity),
    ← ENNReal.ofReal_mul (show 0≤L*τ by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hAe : A^l≤Real.exp (A*L) := by
    calc
      _ ≤ (Real.exp A)^l := pow_le_pow_left₀ hA (by linarith only [Real.add_one_le_exp A]) _
      _ = Real.exp ((l:ℝ)*A) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold L; nlinarith only [hA])
  have hLe : L≤Real.exp L := by linarith only [Real.add_one_le_exp L]
  have hBe : Real.sqrt b+1≤Real.exp (Real.sqrt b*L) := by
    refine (Real.add_one_le_exp _).trans ?_
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_right (Real.sqrt_nonneg _) hL)
  calc
    _ = Q^l*(τ*L*(Real.sqrt b+1)*A^l) := by rw [mul_pow]; ring
    _ ≤ Q^l*(τ*Real.exp L*Real.exp (Real.sqrt b*L)*Real.exp (A*L)) := by gcongr
    _ = _ := by
      unfold τ C
      simp only [← Real.exp_add]
      congr 2
      ring

end NHBandPoisson
