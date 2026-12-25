module

public import NHBandPoisson.CrossoverShiftedSchurAngularWeight
public import NHBandPoisson.CrossoverSourceCompactRadialEnvelope

/-! The angular source exponent is quadratic on each real affine line.
Its absolute envelope therefore controls changes of the microscopic
offset on the same compact chart. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F

set_option maxHeartbeats 3100000 in
theorem exists_crossoverSchurShiftedRadialExponent_affine (a : ℂ) (d e : F→ℂ)
    (W : ℝ) (Y : J→G) :
    ∃ B C : ℂ, ∀ t : ℝ,
      crossoverSchurShiftedRadialExponent a (d+t • e) W Y =
        crossoverSchurShiftedRadialExponent a d W Y+(t:ℂ)*B+(t:ℂ)^2*C := by
  let ε := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  let D := diagonal (fun i ↦ a+(ε:ℂ)*d i)
  let E := diagonal (fun i ↦ (ε:ℂ)*e i)
  let K (i : J) := (ginibreRingAngularLower Y i)⁻¹
  let V (i : J) := (Y i).valᴴ
  let b (i : J) := (E*K i*Dᴴ*V i).trace+(D*K i*Eᴴ*V i).trace
  let c (i : J) := (E*K i*Eᴴ*V i).trace
  refine ⟨((W-k:ℝ):ℂ)*∑ i,b i,((W-k:ℝ):ℂ)*∑ i,c i,?_⟩
  intro t
  have hD : diagonal (fun i ↦ a+(ε:ℂ)*(d+t • e) i)=D+(t:ℂ) • E := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [D,E,diagonal_apply_eq,Pi.add_apply,Pi.smul_apply,Complex.real_smul,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul]
      ring
    · simp [D,E,diagonal_apply_ne _ h]
  have hAdj : (D+(t:ℂ) • E)ᴴ=Dᴴ+(t:ℂ) • Eᴴ := by
    simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal]
  have hAt (i : J) :
      ((D+(t:ℂ) • E)*K i*(D+(t:ℂ) • E)ᴴ*V i).trace =
        (D*K i*Dᴴ*V i).trace+(t:ℂ)*b i+(t:ℂ)^2*c i := by
    rw [hAdj]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,b,c]
    simp only [smul_eq_mul]
    ring
  unfold crossoverSchurShiftedRadialExponent
  change ((W-k:ℝ):ℂ)*(∑ i,
    ((ginibreRingRadialShift (fun i ↦ a+(ε:ℂ)*(d+t • e) i) Y i).trace-
      (ginibreRingRadialShift (fun _ ↦ a) Y i).trace)) = _
  have hShift (i : J) :
      (ginibreRingRadialShift (fun i ↦ a+(ε:ℂ)*(d+t • e) i) Y i).trace =
        (ginibreRingRadialShift (fun i ↦ a+(ε:ℂ)*d i) Y i).trace+(t:ℂ)*b i+(t:ℂ)^2*c i := by
    unfold ginibreRingRadialShift
    rw [hD]
    exact hAt i
  simp only [hShift,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem norm_sub_crossoverSchurShiftedRadialExponent_le_of_source_envelope
    (a : ℂ) (d₀ d₁ : F→ℂ) (W : ℝ) (Y : J→G) {V B : ℝ}
    (hV : ‖d₀‖≤V) (ht₁ : ‖d₁-d₀‖≤1) (hB : 0≤B)
    (h₀ : (diagonal d₀).trace=0) (h₁ : (diagonal d₁).trace=0)
    (hBound : ∀ d : F→ℂ,‖d‖≤V+1 → (diagonal d).trace=0 →
      ‖crossoverSchurShiftedRadialExponent a d W Y‖≤B) :
    ‖crossoverSchurShiftedRadialExponent a d₁ W Y-crossoverSchurShiftedRadialExponent a d₀ W Y‖ ≤
      3*‖d₁-d₀‖*B := by
  let t := ‖d₁-d₀‖
  by_cases ht : t=0
  · have hh : d₁=d₀ := sub_eq_zero.mp (norm_eq_zero.mp ht)
    simp [hh]
  have ht₀ : 0<t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
  let e := t⁻¹ • (d₁-d₀)
  have he : ‖e‖=1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht₀.le)]
    exact inv_mul_cancel₀ ht
  have hsum₀ : ∑ i,d₀ i=0 := by simpa only [trace,diag_apply,diagonal_apply_eq] using h₀
  have hsum₁ : ∑ i,d₁ i=0 := by simpa only [trace,diag_apply,diagonal_apply_eq] using h₁
  have heTrace : (diagonal e).trace=0 := by
    unfold e
    rw [diagonal_smul,trace_smul]
    simp only [trace,diag_apply,diagonal_apply_eq,Pi.sub_apply,Finset.sum_sub_distrib,
      hsum₀,hsum₁,sub_self,smul_zero]
  have hsumE : ∑ i,e i=0 := by simpa only [trace,diag_apply,diagonal_apply_eq] using heTrace
  have hd : d₀+t • e=d₁ := by
    unfold e
    rw [smul_smul,mul_inv_cancel₀ ht,one_smul,add_sub_cancel]
  let f := fun d ↦ crossoverSchurShiftedRadialExponent a d W Y
  obtain ⟨b,c,hPoly⟩ := exists_crossoverSchurShiftedRadialExponent_affine a d₀ e W Y
  have hPos : f (d₀+e)=f d₀+b+c := by simpa using hPoly 1
  have hNeg : f (d₀-e)=f d₀-b+c := by simpa [sub_eq_add_neg] using hPoly (-1)
  have hP : ‖f (d₀+e)‖≤B :=
    hBound _ ((norm_add_le _ _).trans (by rw [he]; gcongr))
      (by simp only [trace,diag_apply,diagonal_apply_eq,Pi.add_apply,Finset.sum_add_distrib,hsum₀,hsumE,add_zero])
  have hN : ‖f (d₀-e)‖≤B :=
    hBound _ ((norm_sub_le _ _).trans (by rw [he]; gcongr))
      (by simp only [trace,diag_apply,diagonal_apply_eq,Pi.sub_apply,Finset.sum_sub_distrib,hsum₀,hsumE,sub_zero])
  have hF : ‖f d₀‖≤B := hBound _ (hV.trans (le_add_of_nonneg_right zero_le_one)) h₀
  have hb : ‖b‖≤B := by
    have hh : (2:ℂ)*b=f (d₀+e)-f (d₀-e) := by rw [hPos,hNeg]; ring
    have h := (norm_sub_le (f (d₀+e)) (f (d₀-e))).trans (add_le_add hP hN)
    rw [← hh,norm_mul] at h
    norm_num at h
    linarith only [h]
  have hc : ‖c‖≤2*B := by
    have hh : (2:ℂ)*c=f (d₀+e)+f (d₀-e)-(2:ℂ)*f d₀ := by rw [hPos,hNeg]; ring
    have h := norm_sub_le (f (d₀+e)+f (d₀-e)) ((2:ℂ)*f d₀)
    rw [← hh,norm_mul,norm_mul] at h
    norm_num at h
    have hsum := (norm_add_le (f (d₀+e)) (f (d₀-e))).trans (add_le_add hP hN)
    linarith only [h,hsum,hF]
  have hD : f d₁-f d₀=(t:ℂ)*b+(t:ℂ)^2*c := by
    unfold f
    rw [← hd,hPoly]
    ring
  change ‖f d₁-f d₀‖≤3*t*B
  rw [hD]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht₀.le]
  have h := add_le_add (mul_le_mul_of_nonneg_left hb ht₀.le)
    (mul_le_mul_of_nonneg_left hc (sq_nonneg t))
  have ht₂ : t^2≤t := by rw [pow_two]; exact mul_le_of_le_one_right ht₀.le ht₁
  have hB₂ : 0≤2*B := by positivity
  nlinarith only [h,mul_le_mul_of_nonneg_right ht₂ hB₂]

set_option maxHeartbeats 4600000 in
theorem exists_norm_exp_crossoverBulkMovingAngularSource_sub_le
    (hk : 0<k) {A B V : ℝ} (hA : 0≤A) (hB : 0≤B) (hV : 0≤V) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (d₀ d₁ : F→ℂ),‖d₀‖≤V → ‖d₁-d₀‖≤1 →
      (diagonal d₀).trace=0 → (diagonal d₁).trace=0 →
      ∀ (u₀ : G) (l : ℕ),3≤l+1 → ∀ (a : ℂ),‖a‖≤A →
      ∀ (ξ : Fin (l+1)→M) (hHerm : ∀ i,(ξ i).IsHermitian),
      (∀ i,ginibreMatrixOperatorNorm (ξ i)≤δ) →
      let γ i := ginibreHermitianExponential (ξ i) (hHerm i)
      ginibreOrderedFinProduct γ=1 → ∀ W : ℝ,0<W → (k:ℝ)≤W →
      W*(Real.sqrt (W*(l+1:ℝ)))⁻¹≤B →
      let Y (i : Fin (l+1)) := u₀*ginibreGroupIntervalProduct γ 0 i.val
      let f (d : F→ℂ) := crossoverSchurShiftedRadialExponent a d W Y
      ‖Complex.exp (f d₁)-Complex.exp (f d₀)‖ ≤
        3*‖d₁-d₀‖*Real.exp (C*(1+∑ i,ginibreMatrixOperatorNorm (ξ i)^2)) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := exists_norm_crossoverSourceCompactRadialExponent_le_anchored_uniform
    hk hA hB (show 0≤V+1 by positivity)
  refine ⟨δ,5*C,hδ,by positivity,?_⟩
  intro d₀ d₁ hd₀ hd₁ hTr₀ hTr₁ u₀ l hl a ha ξ hHerm hSmall γ hClosed W hW hRank hScale Y f
  let M₀ := C*(1+∑ i,ginibreMatrixOperatorNorm (ξ i)^2)
  have hM₀ : 0≤M₀ := by unfold M₀; positivity
  have hBound d (hd : ‖d‖≤V+1) (ht : (diagonal d).trace=0) : ‖f d‖≤M₀ :=
    H d hd ht u₀ l hl a ha ξ hHerm hSmall hClosed W hW hRank hScale
  have hW₀ := hBound d₀ (hd₀.trans (le_add_of_nonneg_right zero_le_one)) hTr₀
  have hDiff : ‖f d₁-f d₀‖≤3*‖d₁-d₀‖*M₀ :=
    norm_sub_crossoverSchurShiftedRadialExponent_le_of_source_envelope a d₀ d₁ W Y
      hd₀ hd₁ hM₀ hTr₀ hTr₁ hBound
  have he : ‖Complex.exp (f d₁-f d₀)-1‖≤‖f d₁-f d₀‖*Real.exp ‖f d₁-f d₀‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (f d₁-f d₀) 1
  rw [show Complex.exp (f d₁)-Complex.exp (f d₀)=
    Complex.exp (f d₀)*(Complex.exp (f d₁-f d₀)-1) by
      rw [mul_sub,mul_one,← Complex.exp_add,add_sub_cancel]]
  rw [norm_mul]
  have h₁ : ‖Complex.exp (f d₀)‖≤Real.exp M₀ :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hW₀)
  have h₂ : ‖f d₁-f d₀‖≤3*M₀ := hDiff.trans
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤3) hd₁) hM₀))
  have h₃ : Real.exp ‖f d₁-f d₀‖≤Real.exp (3*M₀) := Real.exp_le_exp.mpr h₂
  calc
    _ ≤ Real.exp M₀*(3*‖d₁-d₀‖*M₀*Real.exp (3*M₀)) :=
      mul_le_mul h₁ (he.trans (mul_le_mul hDiff h₃ (Real.exp_nonneg _) (by positivity)))
        (norm_nonneg _) (Real.exp_nonneg _)
    _ = 3*‖d₁-d₀‖*(M₀*(Real.exp M₀*Real.exp (3*M₀))) := by ring
    _ ≤ 3*‖d₁-d₀‖*(Real.exp M₀*(Real.exp M₀*Real.exp (3*M₀))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by have hh := Real.add_one_le_exp M₀; linarith only [hh]) (by positivity))
        (by positivity)
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 2
      unfold M₀
      ring

open Filter MeasureTheory
open scoped Topology ENNReal

set_option maxHeartbeats 4000000 in
theorem exists_tendsto_lintegral_exp_crossoverBulkMovingAngularSource_sub
    (hk : 0<k) {A B V : ℝ} (hA : 0≤A) (hB : 0≤B) (hV : 0≤V) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧
      ∀ (d : ℕ→F→ℂ) (d₀ : F→ℂ), Tendsto d atTop (𝓝 d₀) → ‖d₀‖≤V →
      (diagonal d₀).trace=0 → (∀ n,(diagonal (d n)).trace=0) →
      ∀ (l : ℕ→ℕ), (∀ᶠ n in atTop,3≤l n+1) →
      ∀ (a : ℕ→ℂ), (∀ᶠ n in atTop,‖a n‖≤A) →
      ∀ (W : ℕ→ℝ), (∀ᶠ n in atTop,0<W n ∧ (k:ℝ)≤W n ∧ W n*(Real.sqrt (W n*(l n+1:ℝ)))⁻¹≤B) →
      ∀ {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
        (ξ : ∀ n,Ω n→Fin (l n+1)→M) (hHerm : ∀ n x i,(ξ n x i).IsHermitian),
      let γ n x i := ginibreHermitianExponential (ξ n x i) (hHerm n x i)
      (∀ᶠ n in atTop,∀ᵐ x ∂μ n,ginibreOrderedFinProduct (γ n x)=1 ∧
        ∀ i,ginibreMatrixOperatorNorm (ξ n x i)≤δ) →
      (∃ M₀ : ℝ≥0∞,M₀≠⊤ ∧ ∀ᶠ n in atTop,
        (∫⁻ x,ENNReal.ofReal (Real.exp (C*(1+∑ i,ginibreMatrixOperatorNorm (ξ n x i)^2))) ∂μ n)≤M₀) →
      ∀ (u : ℕ→G),
      let Y (n : ℕ) (x : Ω n) (i : Fin (l n+1)) := u n*ginibreGroupIntervalProduct (γ n x) 0 i.val
      let f (n : ℕ) (x : Ω n) (d : F→ℂ) := Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n) (Y n x))
      Tendsto (fun n ↦ ∫⁻ x,‖f n x (d n)-f n x d₀‖ₑ ∂μ n) atTop (𝓝 0) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := exists_norm_exp_crossoverBulkMovingAngularSource_sub_le hk hA hB hV
  refine ⟨δ,C,hδ,hC,?_⟩
  intro d d₀ hd hd₀ hTr₀ hTr l hL a ha W hW Ω _ μ ξ hHerm γ hChart hMom u Y f
  obtain ⟨M₀,hM₀,hMom⟩ := hMom
  have hd' : Tendsto (fun n ↦ ‖d n-d₀‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hd.sub_const d₀).norm
  let g n := ENNReal.ofReal (3*‖d n-d₀‖)*M₀
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g,Function.comp_def,mul_zero,ENNReal.ofReal_zero,zero_mul] using
      ENNReal.Tendsto.mul_const
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd'.const_mul 3)) (Or.inr hM₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hL,ha,hW,hChart,hMom,hd'.eventually_le_const zero_lt_one] with n hL ha hW hChart hMom hD
  have hPoint : ∀ᵐ x ∂μ n,‖f n x (d n)-f n x d₀‖ₑ ≤
      ENNReal.ofReal (3*‖d n-d₀‖)*
      ENNReal.ofReal (Real.exp (C*(1+∑ i,ginibreMatrixOperatorNorm (ξ n x i)^2))) := by
    filter_upwards [hChart] with x hx
    rw [← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (H d₀ (d n) hd₀ hD hTr₀ (hTr n) (u n) (l n) hL (a n) ha
        (ξ n x) (hHerm n x) hx.2 hx.1 (W n) hW.1 hW.2.1 hW.2.2)
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl hMom

end NHBandPoisson
