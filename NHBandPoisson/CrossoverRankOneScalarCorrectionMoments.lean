module

public import NHBandPoisson.CrossoverRankOneScalarCorrection
public import NHBandPoisson.CrossoverRankOneReferenceNormalMoments

/-! The regular scalar likelihood has bounded absolute moments
with explicit quadratic and quartic winding costs. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => (J → ℝ) × (J → ℝ)

def crossoverRankOneMixedScalarLogReference (k : ℕ) (a z : ℂ) (m : ℤ) (x : V) : ℂ :=
  let q := ‖a‖^2
  let W := ((k+1:ℕ):ℝ)
  let q' := ‖z‖^2
  let b := crossoverRankOneScalarReference q W
  let y i := crossoverRankOneScalarReference q' W x.2 i+crossoverRankOneWindingMean (l+1) m
  (crossoverRankOnePositiveScalarCorrection q W (b x.1):ℂ)+
    crossoverRankOneAngularScalarCorrection q' W y

theorem measurable_crossoverRankOneMixedScalarLogReference (k : ℕ) (a z : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneMixedScalarLogReference (l:=l) k a z m) := by
  let q := ‖a‖^2
  let W := ((k+1:ℕ):ℝ)
  let q' := ‖z‖^2
  let B := crossoverRankOneScalarReference (l:=l) q W
  let Y := crossoverRankOneScalarReference (l:=l) q' W
  let y (x : V) : J → ℝ := fun i ↦ Y x.2 i+crossoverRankOneWindingMean (l+1) m
  have hB : Continuous B := continuous_crossoverRankOneScalarReference (l:=l) q W
  have hY : Continuous Y := continuous_crossoverRankOneScalarReference (l:=l) q' W
  have hy : Continuous y := continuous_pi fun i ↦
    (((continuous_apply i).comp hY).comp continuous_snd).add_const _
  exact (Complex.ofRealCLM.continuous.measurable.comp
    ((measurable_crossoverRankOnePositiveScalarCorrection q W).comp (hB.comp continuous_fst).measurable)).add
    ((measurable_crossoverRankOneAngularScalarCorrection q' W).comp hy.measurable)

def crossoverRankOneScalarLogReference (k : ℕ) (a : ℂ) (m : ℤ) (x : V) : ℂ :=
  let q := ‖a‖^2
  let W := ((k+1:ℕ):ℝ)
  let z := crossoverRankOneScalarReference q W
  let y i := z x.2 i+crossoverRankOneWindingMean (l+1) m
  (crossoverRankOnePositiveScalarCorrection q W (z x.1):ℂ)+
    crossoverRankOneAngularScalarCorrection q W y

theorem measurable_crossoverRankOneScalarLogReference (k : ℕ) (a : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneScalarLogReference (l:=l) k a m) :=
  measurable_crossoverRankOneMixedScalarLogReference k a a m

def crossoverRankOneCutScalarLikelihood (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) : V → ℂ :=
  (crossoverRankOneRegularChartReference ρ k a m).indicator
    (fun x ↦ Complex.exp (crossoverRankOneScalarLogReference k a m x))

theorem measurable_crossoverRankOneCutScalarLikelihood (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneCutScalarLikelihood (l:=l) ρ k a m) :=
  (Complex.continuous_exp.measurable.comp (measurable_crossoverRankOneScalarLogReference k a m)).indicator
    (measurableSet_crossoverRankOneRegularChartReference ρ k a m)

private theorem shift_fourth_le (b d : ℝ) : (b+d)^4≤16*(b^4+d^4) := by
  have h := abs_add_le b d
  rcases le_total |b| |d| with hbd|hdb
  · have h₁ : |b+d| ≤ 2*|d| := by linarith only [h,hbd]
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 4
    rw [mul_pow,← abs_pow,← abs_pow,abs_of_nonneg (show 0≤(b+d)^4 by positivity),
      abs_of_nonneg (show 0≤d^4 by positivity)] at h₂
    nlinarith only [h₂,pow_nonneg (sq_nonneg b) 2]
  · have h₁ : |b+d| ≤ 2*|b| := by linarith only [h,hdb]
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 4
    rw [mul_pow,← abs_pow,← abs_pow,abs_of_nonneg (show 0≤(b+d)^4 by positivity),
      abs_of_nonneg (show 0≤b^4 by positivity)] at h₂
    nlinarith only [h₂,pow_nonneg (sq_nonneg d) 2]

theorem abs_crossoverPinnedShift_le_of_chart {q W ρ d : ℝ} (x : J → ℝ)
    (hx : ∀ i, |crossoverRankOneScalarReference q W x i+d|≤ρ) : |d|≤ρ := by
  have hSum : (∑ i, (crossoverRankOneScalarReference q W x i+d))=((l+1:ℕ):ℝ)*d := by
    rw [Finset.sum_add_distrib,sum_crossoverRankOneScalarReference,zero_add,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h := (Finset.abs_sum_le_sum_abs (fun i ↦ crossoverRankOneScalarReference q W x i+d) Finset.univ).trans
    (Finset.sum_le_sum fun i _ ↦ hx i)
  rw [hSum,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (Nat.succ_pos l))

private theorem exp_add_le_half_exp_two (x y : ℝ) :
    Real.exp (x+y)≤(Real.exp (2*x)+Real.exp (2*y))/2 := by
  rw [Real.exp_add,two_mul,two_mul,Real.exp_add,Real.exp_add]
  nlinarith only [sq_nonneg (Real.exp x-Real.exp y)]

set_option maxHeartbeats 2500000 in
theorem exists_integral_cut_crossoverRankOneMixedScalarLikelihood_pow_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (p : ℕ) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∃ N : ℕ, ∀ k≥N,
      ∀ (l : ℕ), 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 → ∀ m : ℤ,
      ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      let W := ((k+1:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let d := crossoverRankOneWindingMean (l+1) m
      let ν := crossoverGaussianBlockLaw (l+1)
      let F (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) :=
        (crossoverRankOneMixedRegularChartReference ρ k a z m).indicator
          (fun x ↦ ‖Complex.exp (crossoverRankOneMixedScalarLogReference k a z m x)‖^p) x
      Integrable F (ν.prod ν) ∧
        (∫ x, F x ∂ν.prod ν)≤Real.exp (C*(L/W+W*L*d^4+L*d^2)) := by
  obtain ⟨rA,D,hrA,hD,hAngle⟩ := exists_crossoverRankOneAngularScalarCorrection_re_le
  let s := (8/3)*(p:ℝ)
  let B := s*(24/δ^2)^2
  let P := 1+4*(p:ℝ)+64*(p:ℝ)*D
  have hP : 0<P := by unfold P; positivity
  obtain ⟨rP,CP,hrP,hCP,hPos⟩ := exists_crossoverPinnedAffineClippedTilt_bounds hδ hδ₁ hP
    crossoverPositiveScalarRemainder crossoverPositiveScalarRemainder_affine
    (contDiffAt_crossoverPositiveScalarRemainder 0) (contDiffAt_crossoverPositiveScalarRemainder 1)
    (isBigO_crossoverPositiveScalarRemainder (by norm_num) (by norm_num))
    (isBigO_crossoverPositiveScalarRemainder (by norm_num) (by norm_num))
  obtain ⟨rQ,CQ,hrQ,hCQ,hQuartic⟩ := exists_crossoverPinnedAffineClippedTilt_bounds hδ hδ₁ hP
    (fun _ ↦ crossoverScalarAdjacentFourth) (by intros; ring)
    contDiff_crossoverScalarAdjacentFourth.contDiffAt contDiff_crossoverScalarAdjacentFourth.contDiffAt
    isBigO_crossoverScalarAdjacentFourth isBigO_crossoverScalarAdjacentFourth
  let C := 1+CP+CQ+8*B+s+32*(p:ℝ)*D
  let r := min rA (min rP (rQ/2))
  obtain ⟨N,hN⟩ := exists_nat_gt (4*B)
  refine ⟨r,C,lt_min hrA (lt_min hrP (by positivity)),by unfold C B s; positivity, N,?_⟩
  intro k hk l hL a z hBulk hBulkZ m ρ hρ hr W L d ν F
  let q := ‖a‖^2
  let q' := ‖z‖^2
  let b := crossoverRankOneScalarReference (l:=l) q W
  let g := crossoverRankOneScalarReference (l:=l) q' W
  let w := crossoverScalarARWeight q' (l+1)
  let w' := crossoverPinnedScalarFilter (l+1) w
  let E := crossoverRankOneReferenceEnergy (L:=l+1) w' W d
  let A (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) :=
    -(p:ℝ)*W*crossoverPinnedAdjacentClippedSum (crossoverPositiveScalarRemainder q) q W ρ x.1
  let Q (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) :=
    (p:ℝ)*16*D*W*crossoverPinnedAdjacentClippedSum crossoverScalarAdjacentFourth q' W (2*ρ) x.2
  let H (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) := (s/2)*E x
  let v := 32*(p:ℝ)*D*W*L*d^4
  have hq : 0≤q := sq_nonneg _
  have hBulk' : q≤1-δ := by unfold q; linarith only [hBulk]
  have hq' : 0≤q' := sq_nonneg _
  have hBulkZ' : q'≤1-δ := by unfold q'; linarith only [hBulkZ]
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hWts : (∑ j ∈ Finset.range (l+1), |w' j|)≤24/δ^2 := by
    have hw := sum_abs_crossoverScalarARWeight_tail_le hq' hδ hδ₁ hBulkZ' (Nat.succ_pos l) (Nat.zero_le (l+1))
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at hw
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos l) w).trans
      ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans_eq (by ring))
  have hs : 0≤s := by unfold s; positivity
  have hB : s*(∑ j ∈ Finset.range (l+1), |w' j|)^2/W≤B/W := by
    unfold B
    gcongr
  have hWbig : 4*B≤W := hN.le.trans ((Nat.cast_le.mpr hk).trans (Nat.cast_le.mpr (Nat.le_succ k)))
  have hSmall : s*(∑ j ∈ Finset.range (l+1), |w' j|)^2/W≤1/4 :=
    hB.trans (by apply (div_le_iff₀ hW).mpr; linarith only [hWbig])
  have hSlopeP : |4*(-(p:ℝ)*W)|≤P*W := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_of_nonneg hW.le,
      abs_neg,abs_of_nonneg (Nat.cast_nonneg p),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hW.le
    unfold P
    nlinarith only [mul_nonneg (Nat.cast_nonneg p) hD.le]
  have hSlopeQ : |4*((p:ℝ)*16*D*W)|≤P*W := by
    rw [abs_of_nonneg (by positivity),show 4*((p:ℝ)*16*D*W)=64*(p:ℝ)*D*W by ring]
    apply mul_le_mul_of_nonneg_right _ hW.le
    unfold P
    linarith only [Nat.cast_nonneg (α:=ℝ) p]
  have hA := hPos l hL hq hBulk' hW hρ
    (hr.trans ((min_le_right _ _).trans (min_le_left _ _))) _ hSlopeP
  have hQ := hQuartic l hL hq' hBulkZ' hW (mul_pos two_pos hρ)
    (by linarith only [hr.trans ((min_le_right rA _).trans (min_le_right rP (rQ/2)))]) _ hSlopeQ
  have hJa := integrable_and_integral_exp_crossoverRankOneReferenceEnergy_le w hW hs d hSmall
  have hAe :
      (fun x ↦ Real.exp (4*A x)) =
        fun x ↦ Real.exp ((4*(-(p:ℝ)*W))*
          crossoverPinnedAdjacentClippedSum (crossoverPositiveScalarRemainder q) q W ρ x.1) := by
    funext x
    unfold A
    rw [← mul_assoc]
  have hQe :
      (fun x ↦ Real.exp (4*Q x)) =
        fun x ↦ Real.exp ((4*((p:ℝ)*16*D*W))*
          crossoverPinnedAdjacentClippedSum crossoverScalarAdjacentFourth q' W (2*ρ) x.2) := by
    funext x
    unfold Q
    rw [← mul_assoc]
  have hJe : (fun x ↦ Real.exp (2*H x)) = fun x ↦ Real.exp (s*E x) := by
    funext x
    unfold H
    congr 1
    ring
  have hAi : Integrable (fun x ↦ Real.exp (4*A x)) (ν.prod ν) := by
    rw [hAe]
    exact (Integrable.comp_fst_iff ((show ν≠0 from IsProbabilityMeasure.ne_zero _ ))).mpr hA.1
  have hQi : Integrable (fun x ↦ Real.exp (4*Q x)) (ν.prod ν) := by
    rw [hQe]
    exact (Integrable.comp_snd_iff ((show ν≠0 from IsProbabilityMeasure.ne_zero _ ))).mpr hQ.1
  have hJi : Integrable (fun x ↦ Real.exp (2*H x)) (ν.prod ν) := hJe ▸ hJa.1
  let G (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) :=
    Real.exp v*((Real.exp (4*A x)+Real.exp (4*Q x))/4+Real.exp (2*H x)/2)
  have hGi : Integrable G (ν.prod ν) :=
    (((hAi.add hQi).div_const _).add (hJi.div_const _)).const_mul _
  have hDom (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) : F x≤G x := by
    by_cases hx : x∈crossoverRankOneMixedRegularChartReference ρ k a z m
    · let y (i : Fin (l+1)) := g x.2 i+d
      have hx₀ : ∀ i, |b x.1 i|+|y i|≤ρ := hx
      have hb (i : Fin (l+1)) : |b x.1 i|≤ρ := le_trans
        (le_add_of_nonneg_right (abs_nonneg (y i))) (hx₀ i)
      have hy (i : Fin (l+1)) : |y i|≤ρ := le_trans
        (le_add_of_nonneg_left (abs_nonneg (b x.1 i))) (hx₀ i)
      have hd := abs_crossoverPinnedShift_le_of_chart x.2 hy
      have hz (i : Fin (l+1)) : |g x.2 i|≤2*ρ := by
        have hh := (abs_sub (y i) d).trans (add_le_add (hy i) hd)
        rw [show y i-d=g x.2 i by unfold y; ring] at hh
        linarith only [hh]
      have hY4 : (∑ i, (y i)^4)≤16*((∑ i, (g x.2 i)^4)+L*d^4) := by
        refine (Finset.sum_le_sum fun i _ ↦ shift_fourth_le (g x.2 i) d).trans_eq ?_
        rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
      have hY2 : (∑ i, (y i)^2)≤E x := by
        unfold E crossoverRankOneReferenceEnergy
        exact Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_left (sq_nonneg _)
      have hYR := hAngle hq' (hBulkZ'.trans (sub_le_self _ hδ.le)) hW.le
        (hr.trans (min_le_left _ _)) y hy
      have hPosId := crossoverRankOnePositiveScalarCorrection_eq_clipped q W ρ x.1 hb
      have hQid := crossoverPinnedAdjacentFourth_eq x.2 hz
      have hLog : (p:ℝ)*(crossoverRankOneMixedScalarLogReference k a z m x).re≤A x+Q x+H x+v := by
        change (p:ℝ)*(crossoverRankOnePositiveScalarCorrection q W (b x.1)+
          (crossoverRankOneAngularScalarCorrection q' W y).re)≤_
        rw [hPosId]
        unfold A Q H v
        rw [hQid]
        have hSub := add_le_add (mul_le_mul_of_nonneg_left hY4
          (show 0≤2*D*W by positivity)) (mul_le_mul_of_nonneg_left hY2 (by norm_num : (0:ℝ)≤4/3))
        have hBound := mul_le_mul_of_nonneg_left (hYR.trans hSub) (Nat.cast_nonneg (α:=ℝ) p)
        unfold s
        linarith only [hBound]
      change (crossoverRankOneMixedRegularChartReference ρ k a z m).indicator _ x≤G x
      rw [Set.indicator_of_mem hx,Complex.norm_exp,← Real.exp_nat_mul]
      refine (Real.exp_le_exp.mpr hLog).trans ?_
      unfold G
      rw [Real.exp_add,mul_comm (Real.exp (A x+Q x+H x))]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have h₁ := exp_add_le_half_exp_two (A x+Q x) (H x)
      have h₂ := exp_add_le_half_exp_two (2*A x) (2*Q x)
      rw [show 2*(2*A x)=4*A x by ring,show 2*(2*Q x)=4*Q x by ring] at h₂
      rw [mul_add] at h₁
      refine h₁.trans ?_
      linarith only [h₂]
    · change (crossoverRankOneMixedRegularChartReference ρ k a z m).indicator _ x≤G x
      rw [Set.indicator_of_notMem hx]
      unfold G
      positivity
  have hF₀ (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) : 0≤F x := by
    change 0≤(crossoverRankOneMixedRegularChartReference ρ k a z m).indicator _ x
    by_cases hx : x∈crossoverRankOneMixedRegularChartReference ρ k a z m
    · rw [Set.indicator_of_mem hx]
      positivity
    · rw [Set.indicator_of_notMem hx]
  have hFm : Measurable F :=
    (((Complex.continuous_exp.measurable.comp (measurable_crossoverRankOneMixedScalarLogReference k a z m)).norm).pow_const p).indicator
      (measurableSet_crossoverRankOneMixedRegularChartReference ρ k a z m)
  have hFi : Integrable F (ν.prod ν) := hGi.mono' hFm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hF₀ x)]
    exact hDom x)
  refine ⟨hFi,(integral_mono hFi hGi hDom).trans ?_⟩
  let M := CP+CQ+8*B+s
  let U := Real.exp (M*(L/W+L*d^2))
  have hB₀ : 0≤B := by unfold B; positivity
  have hMp : CP≤M := by unfold M; linarith only [hCQ,hB₀,hs]
  have hMq : CQ≤M := by unfold M; linarith only [hCP,hCQ,hB₀,hs]
  have hMb : 8*B≤M := by unfold M; linarith only [hCP,hCQ,hB₀,hs]
  have hMs : s≤M := by unfold M; linarith only [hCP,hCQ,hB₀,hs]
  have hMU : 0≤M := hCP.le.trans hMp
  have hAU : (∫ x, Real.exp (4*A x) ∂ν.prod ν)≤U := by
    rw [hAe,integral_fun_fst (μ:=ν) (ν:=ν) (fun x ↦ Real.exp ((4*(-(p:ℝ)*W))*
      crossoverPinnedAdjacentClippedSum (crossoverPositiveScalarRemainder q) q W ρ x)),probReal_univ,one_smul]
    exact hA.2.trans (Real.exp_le_exp.mpr (by calc
      _ ≤ M*L/W := by gcongr
      _ ≤ _ := by rw [mul_add,← mul_div_assoc]; exact le_add_of_nonneg_right (by positivity)))
  have hQU : (∫ x, Real.exp (4*Q x) ∂ν.prod ν)≤U := by
    rw [hQe,integral_fun_snd (μ:=ν) (ν:=ν) (fun x ↦ Real.exp ((4*((p:ℝ)*16*D*W))*
      crossoverPinnedAdjacentClippedSum crossoverScalarAdjacentFourth q' W (2*ρ) x)),probReal_univ,one_smul]
    exact hQ.2.trans (Real.exp_le_exp.mpr (by calc
      _ ≤ M*L/W := by gcongr
      _ ≤ _ := by rw [mul_add,← mul_div_assoc]; exact le_add_of_nonneg_right (by positivity)))
  have hJU : (∫ x, Real.exp (2*H x) ∂ν.prod ν)≤U := by
    rw [hJe]
    refine hJa.2.trans (Real.exp_le_exp.mpr ?_)
    have hOne := mul_le_mul_of_nonneg_right hB (show 0≤8*L by positivity)
    have hTwo : (8*B)*(L/W)≤M*(L/W) := by gcongr
    have hThree : s*(L*d^2)≤M*(L*d^2) := by gcongr
    let vE := s*(∑ j ∈ Finset.range (l+1), |w' j|)^2/W
    change s*L*d^2+8*vE*L≤M*(L/W+L*d^2)
    calc
      _ = s*(L*d^2)+vE*(8*L) := by ring
      _ ≤ s*(L*d^2)+(B/W)*(8*L) := add_le_add_right hOne _
      _ = s*(L*d^2)+(8*B)*(L/W) := by ring
      _ ≤ M*(L*d^2)+M*(L/W) := add_le_add hThree hTwo
      _ = _ := by ring
  have hAdd :
      (∫ x, (Real.exp (4*A x)+Real.exp (4*Q x))/4+Real.exp (2*H x)/2 ∂ν.prod ν) =
        (∫ x, (Real.exp (4*A x)+Real.exp (4*Q x))/4 ∂ν.prod ν)+
          (∫ x, Real.exp (2*H x)/2 ∂ν.prod ν) :=
    integral_add ((hAi.add hQi).div_const _) (hJi.div_const _)
  have hSum :
      (∫ x, Real.exp (4*A x)+Real.exp (4*Q x) ∂ν.prod ν) =
        (∫ x, Real.exp (4*A x) ∂ν.prod ν)+(∫ x, Real.exp (4*Q x) ∂ν.prod ν) :=
    integral_add hAi hQi
  unfold G
  rw [integral_const_mul,hAdd,integral_div,integral_div,hSum]
  calc
    _ ≤ Real.exp v*U := mul_le_mul_of_nonneg_left (by linarith only [hAU,hQU,hJU]) (Real.exp_nonneg _)
    _ ≤ _ := by
      unfold U
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hC₁ : M≤C := by unfold M C; linarith only [mul_nonneg (Nat.cast_nonneg p) hD.le]
      have hC₂ : 32*(p:ℝ)*D≤C := by unfold C; linarith only [hCP,hCQ,hs,hB₀]
      have hC₁' : M*(L/W+L*d^2)≤C*(L/W+L*d^2) := by gcongr
      have hC₂' : 32*(p:ℝ)*D*(W*L*d^4)≤C*(W*L*d^4) := by gcongr
      unfold v
      nlinarith only [hC₁',hC₂']

set_option maxHeartbeats 2500000 in
theorem exists_integral_cut_crossoverRankOneScalarLikelihood_pow_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (p : ℕ) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∃ N : ℕ, ∀ k≥N,
      ∀ (l : ℕ), 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ m : ℤ,
      ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      let W := ((k+1:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let d := crossoverRankOneWindingMean (l+1) m
      let ν := crossoverGaussianBlockLaw (l+1)
      let F (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) :=
        (crossoverRankOneRegularChartReference ρ k a m).indicator
          (fun x ↦ ‖Complex.exp (crossoverRankOneScalarLogReference k a m x)‖^p) x
      Integrable F (ν.prod ν) ∧
        (∫ x, F x ∂ν.prod ν)≤Real.exp (C*(L/W+W*L*d^4+L*d^2)) := by
  obtain ⟨r,C,hr,hC,N,H⟩ := exists_integral_cut_crossoverRankOneMixedScalarLikelihood_pow_le hδ hδ₁ p
  refine ⟨r,C,hr,hC,N,?_⟩
  intro k hk l hl a ha
  exact H k hk l hl a a ha ha

end NHBandPoisson
