module

public import NHBandPoisson.GinibreFramePartitionComparison
public import NHBandPoisson.GinibreFrameTangentNormalization

/-! The true positive-frame partition has relative error of order
the number of sites divided by the width in the small-ratio regime. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

theorem ginibreTangentFourierDeterminant_le {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (n : ℕ) :
    ginibreTangentFourierDeterminant n q ≤ (4:ℝ)^n := by
  unfold ginibreTangentFourierDeterminant
  rw [← show (∏ _ ∈ Finset.range n, (4:ℝ))=4^n by simp]
  apply Finset.prod_le_prod₀
  · intro j hj
    obtain ⟨_,hp⟩ := cycleAveragingFourierValue_mem (n+1) (j+1)
    obtain ⟨h,_⟩ := cycleAveraging_massive_factor_bounds hδ hq hBulk (n+1) (j+1)
    exact mul_nonneg (sub_nonneg.mpr hp) ((by positivity : 0≤min (2/3:ℝ) (2*δ)).trans h)
  · intro j hj
    obtain ⟨h₀,h₁⟩ := cycleAveragingFourierValue_mem (n+1) (j+1)
    obtain ⟨hBase,h₂⟩ := cycleAveraging_massive_factor_bounds hδ hq hBulk (n+1) (j+1)
    have h₃ : 1-cycleAveragingFourierValue (n+1) (j+1)≤(2:ℝ) := by linarith
    have h₄ := (show 0≤min (2/3:ℝ) (2*δ) by positivity).trans hBase
    exact (mul_le_mul h₃ h₂ h₄ (by norm_num)).trans_eq (by norm_num)

theorem exists_ginibrePositiveFramePartition_relative_error_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ W₀ : ℕ, ∃ η > (0:ℝ), ∃ C > (0:ℝ),
      ∀ (n W : ℕ), 3≤n+1 → W₀≤W → ((n+1:ℝ)/W)≤η →
        ∀ {q : ℝ}, 0≤q → q≤1-δ →
        let P := ginibrePositiveFramePartition (k:=k+1) (n:=n) W q
        let Z := ginibreFrameTangentFreePartition (k+1) n q W
        P≠⊤ ∧ |P.toReal/Z.toReal-1|≤C*((n+1:ℝ)/W) := by
  obtain ⟨C,hC,t,ht,hPartition⟩ := exists_ginibrePositiveFramePartition_bounds hδ hδ' k
  let a := δ/24
  let d := (k+1)*(k+1)
  let R := ginibreFrameTailRate (k+1) a+(d:ℝ)*Real.log 2
  let B := 1+|R|
  let b := δ*t/4
  let η := min 1 (b/B)
  obtain ⟨W₀,hW₀⟩ := exists_nat_ge (24*(2*((k+1:ℕ):ℝ)+1)/δ)
  have ha : 0<a := by unfold a; positivity
  have hB : 0<B := by unfold B; positivity
  have hb : 0<b := by unfold b; positivity
  have hη : 0<η := lt_min (by norm_num) (div_pos hb hB)
  have hR : R≤B := (le_abs_self R).trans (by unfold B; linarith)
  have hW₀' : 24*(2*((k+1:ℕ):ℝ)+1)≤δ*(W₀:ℝ) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp hW₀
  refine ⟨W₀,η,hη,C+b⁻¹,add_pos hC (inv_pos.mpr hb),?_⟩
  intro n W hL hW hh q hq hBulk P Z
  have hBig : 24*(2*((k+1:ℕ):ℝ)+1)≤δ*(W:ℝ) :=
    hW₀'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hW) hδ.le)
  have hWp : 0<W := by
    by_contra! hz
    have he : W=0 := by omega
    rw [he,Nat.cast_zero,mul_zero] at hBig
    linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]
  have hW' : 0<(W:ℝ) := by exact_mod_cast hWp
  let w := ⌊δ*(W:ℝ)/12⌋₊
  let c := δ*(W:ℝ)/2
  let h := (n+1:ℝ)/W
  have hWup : (w:ℝ)≤δ*(W:ℝ)/12 := Nat.floor_le (by positivity)
  have hWlo : δ*(W:ℝ)/12<(w:ℝ)+1 := Nat.lt_floor_add_one _
  have hAW : a*(W:ℝ)≤w := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]
  have hKW : 2*(k+1)≤w := by
    exact_mod_cast (show 2*((k+1:ℕ):ℝ) ≤ (w:ℝ) by unfold a at hAW; linarith)
  have hWidth : ((6*w:ℕ):ℝ)+c≤(1-q)*W := by
    have hg := mul_le_mul_of_nonneg_right (show δ≤1-q by linarith) hW'.le
    push_cast
    unfold c
    linarith
  have hSmall : h≤1 := hh.trans (min_le_left _ _)
  obtain ⟨hLo,hHi⟩ := hPartition n W w hL hWp (by omega) hKW ha hAW hq hBulk
    (by unfold c; positivity) hWidth hSmall
  let D := ginibreTangentFourierDeterminant n q
  let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (n+1) W
  let z := G*(Real.sqrt D)⁻¹^d
  let E := Real.exp (-c*t+(n:ℝ)*ginibreFrameTailRate (k+1) a)
  have hD : 0<D := ginibreTangentFourierDeterminant_pos hq hδ hδ' hBulk n
  have hG : 0<G := ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hWp
  have hz : 0<z := by unfold z; positivity
  have hZ : Z=ENNReal.ofReal z :=
    ginibreFrameTangentFreePartition_eq_fourierNormalization (k+1) n W hq hδ hδ' hBulk hWp
  have hSqrt : Real.sqrt D≤(2:ℝ)^n := by
    refine (Real.sqrt_le_sqrt (ginibreTangentFourierDeterminant_le hq hδ hBulk n)).trans_eq ?_
    rw [show (4:ℝ)^n=((2:ℝ)^n)^2 by rw [pow_two,← mul_pow]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hDP : (Real.sqrt D)^d≤Real.exp ((n:ℝ)*((d:ℝ)*Real.log 2)) := by
    apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt _).trans_eq
    calc
      _ = (Real.exp (Real.log 2))^(n*d) := by
        rw [Real.exp_log (by norm_num : (0:ℝ)<2),pow_mul _ n d]
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hMul : z*(Real.sqrt D)^d=G := by
    unfold z
    rw [mul_assoc,← mul_pow,inv_mul_cancel₀ (Real.sqrt_pos.2 hD).ne',one_pow,mul_one]
  have hTail₀ : G*E≤z*Real.exp (-c*t+(n:ℝ)*R) := by
    rw [← hMul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hz.le
    unfold E R
    rw [mul_add,← add_assoc,Real.exp_add (-c*t+(n:ℝ)*ginibreFrameTailRate (k+1) a)]
    exact (mul_le_mul_of_nonneg_right hDP (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have hRatio : (n+1:ℝ)≤(b/B)*(W:ℝ) :=
    (div_le_iff₀ hW').mp (hh.trans (min_le_right _ _))
  have hNR : (n:ℝ)*R≤b*(W:ℝ) := calc
    _ ≤ (n:ℝ)*B := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
    _ ≤ (n+1:ℝ)*B := by gcongr; linarith
    _ ≤ ((b/B)*(W:ℝ))*B := mul_le_mul_of_nonneg_right hRatio hB.le
    _ = b*(W:ℝ) := by field_simp
  have hExp : Real.exp (-c*t+(n:ℝ)*R)≤b⁻¹*h := by
    have hNeg : -c*t+(n:ℝ)*R≤-(b*(W:ℝ)) := by unfold b c at *; nlinarith only [hNR]
    refine (Real.exp_le_exp.mpr hNeg).trans ?_
    rw [Real.exp_neg]
    have hPos : 0<b*(W:ℝ) := mul_pos hb hW'
    have he := inv_le_inv₀ (Real.exp_pos (b*W)) hPos
    refine (he.mpr (by linarith [Real.add_one_le_exp (b*W)])).trans ?_
    rw [mul_inv,← div_eq_mul_inv]
    unfold h
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hW']
    exact le_mul_of_one_le_right (inv_nonneg.mpr hb.le) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hTail : G*E≤z*(b⁻¹*h) := hTail₀.trans (mul_le_mul_of_nonneg_left hExp hz.le)
  change Z*ENNReal.ofReal (1-C*h)≤P at hLo
  change P≤Z*ENNReal.ofReal (1+C*h)+ENNReal.ofReal (G*E) at hHi
  rw [hZ] at hLo hHi ⊢
  have hP : P≠⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩) hHi
  rw [ENNReal.toReal_ofReal hz.le]
  have hh₀ : 0≤h := div_nonneg (by positivity) hW'.le
  have hLow := ENNReal.toReal_mono hP hLo
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hz.le,ENNReal.toReal_ofReal'] at hLow
  have hLower := (le_max_left (1-C*h) 0)
  have hRLo := ((mul_le_mul_of_nonneg_left hLower hz.le).trans hLow)
  have hRHi := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩) hHi
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hz.le,ENNReal.toReal_ofReal (by positivity : 0≤1+C*h),
    ENNReal.toReal_ofReal (by unfold E; positivity)] at hRHi
  refine ⟨hP,abs_le.mpr ⟨?_,?_⟩⟩
  · have hDiv : 1-C*h≤P.toReal/z := (le_div_iff₀ hz).mpr (by simpa only [mul_comm] using hRLo)
    nlinarith only [hDiv,mul_nonneg (inv_nonneg.mpr hb.le) hh₀]
  · have hAbs : P.toReal≤(1+(C+b⁻¹)*h)*z :=
      (hRHi.trans (add_le_add_right hTail _)).trans_eq (by ring)
    have hDiv := (div_le_iff₀ hz).mpr hAbs
    linarith only [hDiv]

end NHBandPoisson
