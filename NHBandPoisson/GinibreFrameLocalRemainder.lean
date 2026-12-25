module

public import NHBandPoisson.GinibreAnalyticCubicRemainder
public import NHBandPoisson.GinibrePositiveFrameSmoothAction
public import NHBandPoisson.GinibreFrameQuadraticComparison

/-! The two-increment local remainder has an odd cubic and a quartic error. -/

@[expose] public noncomputable section

open Matrix Asymptotics Filter
open scoped ComplexConjugate Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

private theorem ginibreFramePairGram_bounds (x : X) {s : ℝ} (hs : 0≤s) (hSmall : s≤1/40)
    (hN : ‖ginibreFrameShear x‖≤s) (ha : ∀ i, |x.1 i/2|≤s) :
    let Y := hermitianMatrixOfCoordinates x
    let A := ginibreFramePairLeftDeviation x
    let B := ginibreFramePairRightDeviation x
    ‖Y‖≤4*s ∧ ‖A-Y‖≤28*s^2 ∧ ‖B-Y‖≤28*s^2 ∧ ‖A‖≤5*s ∧ ‖B‖≤5*s := by
  let Y := hermitianMatrixOfCoordinates x
  let A := ginibreFramePairLeftDeviation x
  let B := ginibreFramePairRightDeviation x
  let H := ginibreFrameLinearPart x
  have hS : s≤1/4 := hSmall.trans (by norm_num)
  have hH : ‖H‖≤2*s := (ginibreFrameTriangular_taylor x hs hS hN ha).1
  have hY : ‖Y‖≤4*s := by
    rw [show Y=H+Hᴴ from (ginibreFrameLinearPart_add_conjTranspose x).symm]
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    linarith only [hH]
  obtain ⟨hL,hR⟩ := ginibreFrameTriangular_gram_taylor x hs hS hN ha
  change ‖A-Y‖≤28*s^2 at hL
  change ‖B-Y‖≤28*s^2 at hR
  have hBound (G : M) (h : ‖G-Y‖≤28*s^2) : ‖G‖≤5*s := by
    rw [show G=(G-Y)+Y by abel]
    refine (norm_add_le _ _).trans ((add_le_add h hY).trans ?_)
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hSmall)]
  exact ⟨hY,hL,hR,hBound A hL,hBound B hR⟩

theorem abs_ginibreFramePairRemainder_le (x y : X) {q s t : ℝ} (hq : 0≤q) (hq' : q≤1)
    (hs : 0≤s) (hs' : s≤1/40) (ht : 0≤t) (ht' : t≤1/40)
    (hNx : ‖ginibreFrameShear x‖≤s) (hax : ∀ i, |x.1 i/2|≤s)
    (hNy : ‖ginibreFrameShear y‖≤t) (hay : ∀ i, |y.1 i/2|≤t) :
    |ginibreFramePairRemainder q (x,y)|≤1000*(k+1:ℝ)*(s+t)^3 := by
  let Y := hermitianMatrixOfCoordinates y
  let Z := hermitianMatrixOfCoordinates x
  let A := ginibreFramePairLeftDeviation x
  let B := ginibreFramePairRightDeviation y
  let P := ginibrePositiveGramQuadratic q A B
  let u := s+t
  let c := (k+1:ℝ)
  have hu : 0≤u := add_nonneg hs ht
  have hc : 0≤c := by positivity
  obtain ⟨hZ,hL,_,hA,_⟩ := ginibreFramePairGram_bounds x hs hs' hNx hax
  change ‖Z‖≤4*s at hZ
  change ‖A-Z‖≤28*s^2 at hL
  change ‖A‖≤5*s at hA
  obtain ⟨hY,_,hR,_,hB⟩ := ginibreFramePairGram_bounds y ht ht' hNy hay
  change ‖Y‖≤4*t at hY
  change ‖B-Y‖≤28*t^2 at hR
  change ‖B‖≤5*t at hB
  have hSize : ‖A‖+‖B‖≤5*u := by unfold u; linarith
  have hChart : ‖A‖+‖B‖≤1/4 := hSize.trans (by unfold u; linarith)
  have hAH : A.IsHermitian := (Matrix.isHermitian_mul_conjTranspose_self _).sub Matrix.isHermitian_one
  have hBH : B.IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self _).sub Matrix.isHermitian_one
  have hRaw : |ginibreFramePairAction q (x,y)-P|≤6*c*(‖A‖+‖B‖)^3 :=
    abs_ginibrePositiveLocalAction_sub_gramQuadratic _ _ hAH hBH hq hq' hChart
  have hAction : |ginibreFramePairAction q (x,y)-P|≤750*c*u^3 := by
    refine hRaw.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0≤‖A‖+‖B‖ by positivity) hSize 3) (by positivity)).trans_eq ?_)
    ring
  have hSq (C D : M) (hN : ‖C‖+‖D‖≤9*u) (hD : ‖C-D‖≤28*u^2) :
      |(C*C).trace.re-(D*D).trace.re|≤252*c*u^3 := by
    refine (abs_trace_sq_sub_le _ _).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul hN hD (norm_nonneg _) (mul_nonneg (by norm_num) hu)) hc).trans_eq ?_)
    ring
  have hTr₁ := hSq B Y (by unfold u; linarith)
    (hR.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (le_add_of_nonneg_left hs) 2) (by norm_num)))
  have h12 : ‖A-B‖+‖Z-Y‖≤9*u := by
    have h₁ := (norm_sub_le A B).trans hSize
    have h₂ := (norm_sub_le Z Y).trans (add_le_add hZ hY)
    unfold u at *
    linarith
  have hDiff : ‖(A-B)-(Z-Y)‖≤28*u^2 := by
    rw [show (A-B)-(Z-Y)=(A-Z)-(B-Y) by abel]
    refine (norm_sub_le _ _).trans ((add_le_add hL hR).trans ?_)
    unfold u
    nlinarith [mul_nonneg hs ht]
  have hTr₂ := hSq _ _ h12 hDiff
  have he : P-ginibreFramePairTangentModel q (x,y) =
      ((1-q)/3)*((B*B).trace.re-(Y*Y).trace.re)+
      ((2*q-1)/18)*(((A-B)*(A-B)).trace.re-((Z-Y)*(Z-Y)).trace.re) := by
    dsimp only [P,ginibrePositiveGramQuadratic,ginibreFramePairTangentModel,A,B,Y,Z]
    ring
  have hModel : |P-ginibreFramePairTangentModel q (x,y)|≤250*c*u^3 := by
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ : |(1-q)/3|≤1/3 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h₂ : |(2*q-1)/18|≤1/18 := abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ ≤ (1/3:ℝ)*(252*c*u^3)+(1/18)*(252*c*u^3) :=
        add_le_add (mul_le_mul h₁ hTr₁ (abs_nonneg _) (by norm_num))
          (mul_le_mul h₂ hTr₂ (abs_nonneg _) (by norm_num))
      _ ≤ _ := by nlinarith [mul_nonneg hc (pow_nonneg hu 3)]
  rw [ginibreFramePairRemainder,
    show ginibreFramePairAction q (x,y)-ginibreFramePairTangentModel q (x,y)=
      (ginibreFramePairAction q (x,y)-P)+(P-ginibreFramePairTangentModel q (x,y)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hAction hModel).trans_eq (by unfold c u; ring))

private def ginibreFrameShearLinear : X →ₗ[ℝ] M where
  toFun := ginibreFrameShear
  map_add' x y := by
    ext i j
    by_cases h : j < i <;> simp [ginibreFrameShear,h]
  map_smul' a x := by
    ext i j
    by_cases h : j < i
    · simp only [ginibreFrameShear,Matrix.of_apply,dite_eq_left h,Matrix.smul_apply,RingHom.id_apply]
      change Complex.conjLIE (a • x.2 _) = a • Complex.conjLIE (x.2 _)
      exact Complex.conjLIE.map_smul a _
    · simp [ginibreFrameShear,h]

theorem isBigO_ginibreFramePairRemainder {q : ℝ} (hq : 0≤q) (hq' : q≤1) :
    ginibreFramePairRemainder (k:=k) q =O[𝓝 (0:X×X)] (fun p ↦ ‖p‖^3) := by
  let L := (ginibreFrameShearLinear (k:=k)).toContinuousLinearMap
  let K := ‖L‖+1
  let r := 1/(40*K)
  have hK : 0<K := by unfold K; positivity
  have hr : 0<r := by unfold r; positivity
  have hS (x : X) : ‖ginibreFrameShear x‖≤K*‖x‖ :=
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (norm_nonneg _))
  have hD (x : X) (i : I) : |x.1 i/2|≤K*‖x‖ := by
    have h : |x.1 i|≤‖x‖ := (by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.1 i : |x.1 i|≤‖x.1‖).trans (norm_fst_le x)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (div_le_self (abs_nonneg _) (by norm_num)).trans (h.trans ?_)
    exact le_mul_of_one_le_left (norm_nonneg _) (by unfold K; linarith [norm_nonneg L])
  apply IsBigO.of_bound (1000*(k+1:ℝ)*(2*K)^3)
  filter_upwards [Metric.ball_mem_nhds (0:X×X) hr] with p hp
  have hp' : ‖p‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hm : K*‖p‖≤1/40 := by
    refine (mul_le_mul_of_nonneg_left hp'.le hK.le).trans_eq ?_
    unfold r
    field_simp
  have hX := mul_le_mul_of_nonneg_left (norm_fst_le p) hK.le
  have hY := mul_le_mul_of_nonneg_left (norm_snd_le p) hK.le
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  refine (abs_ginibreFramePairRemainder_le p.1 p.2 hq hq'
    (by positivity) (hX.trans hm) (by positivity) (hY.trans hm)
    (hS _) (hD _) (hS _) (hD _)).trans ?_
  have h := (add_le_add hX hY).trans_eq (by ring : K*‖p‖+K*‖p‖=2*K*‖p‖)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) (by positivity)).trans_eq ?_
  ring

theorem exists_ginibreFramePairRemainder_cubic {q : ℝ} (hq : 0≤q) (hq' : q≤1) :
    ∃ P : (X×X) [×3]→L[ℝ] ℝ,
      ((fun p ↦ ginibreFramePairRemainder q p-P (fun _ ↦ p)) =O[𝓝 (0:X×X)] (fun p ↦ ‖p‖^4)) ∧
      (fderiv ℝ (ginibreFramePairRemainder q) =O[𝓝 (0:X×X)] (fun p ↦ ‖p‖^2)) :=
  exists_ginibreCubicTaylor_and_gradient (contDiffAt_ginibreFramePairRemainder q ⊤)
    (isBigO_ginibreFramePairRemainder hq hq')

/-- Replacing the trace coboundary by the Gram logarithm leaves this
third-order one-site term after symmetrizing the pair quadratic. -/
def ginibreFrameLogGramCoboundary (x : X) : ℝ :=
  let A := ginibreFramePairLeftDeviation x
  let Y := hermitianMatrixOfCoordinates x
  A.trace.re - Real.log ((1:M)+A).det.re - (Y*Y).trace.re/2

theorem contDiffAt_ginibreFrameLogGramCoboundary :
    ContDiffAt ℝ ⊤ (ginibreFrameLogGramCoboundary (k := k)) 0 := by
  let A := ginibreFramePairLeftDeviation (k := k)
  let Y := (hermitianMatrixOfCoordinatesLinear (k+1)).toContinuousLinearMap
  have hg : ContDiffAt ℝ ⊤ (ginibreFrameTriangular (k := k+1)) 0 :=
    (contDiff_ginibreFrameTriangular ⊤).contDiffAt
  have hA : ContDiffAt ℝ ⊤ A 0 :=
    (hg.mul (contDiffAt_ginibreMatrix_conjTranspose hg)).sub contDiffAt_const
  have hI : ContDiffAt ℝ ⊤ (fun x ↦ (1:M)+A x) 0 := contDiffAt_const.add hA
  have hDet : ContDiffAt ℝ ⊤ (fun x ↦ ((1:M)+A x).det.re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0
      (contDiffAt_det_of_entries (contDiffAt_ginibreMatrix_entry hI))
  have h0 : ((1:M)+A 0).det.re ≠ 0 := by simp [A,ginibreFramePairLeftDeviation]
  let tr := Complex.reCLM.comp (Matrix.traceLinearMap (n := I) (α := ℝ) (R := ℂ)).toContinuousLinearMap
  exact ((tr.contDiff.contDiffAt.comp 0 hA).sub ((Real.contDiffAt_log.mpr h0).comp 0 hDet)).sub
    ((tr.contDiff.contDiffAt.comp 0 (Y.contDiff.contDiffAt.mul Y.contDiff.contDiffAt)).div_const 2)

theorem isBigO_ginibreFrameLogGramCoboundary :
    ginibreFrameLogGramCoboundary (k := k) =O[𝓝 (0:X)] (fun x ↦ ‖x‖^3) := by
  let L := (ginibreFrameShearLinear (k := k)).toContinuousLinearMap
  let K := ‖L‖+1
  let r := 1/(40*K)
  have hK : 0 < K := by unfold K; positivity
  have hr : 0 < r := by unfold r; positivity
  apply IsBigO.of_bound (626*(k+1:ℝ)*K^3)
  filter_upwards [Metric.ball_mem_nhds (0:X) hr] with x hx
  let s := K*‖x‖
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ 1/40 := by
    have hNorm : ‖x‖ ≤ r := le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
    refine (mul_le_mul_of_nonneg_left hNorm hK.le).trans_eq ?_
    unfold r
    field_simp
  have hS : ‖ginibreFrameShear x‖ ≤ s := (L.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (by unfold K; linarith) (norm_nonneg _))
  have hD (i : I) : |x.1 i/2| ≤ s := by
    have h : |x.1 i|≤‖x‖ := (by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.1 i : |x.1 i|≤‖x.1‖).trans (norm_fst_le x)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (h.trans
      (le_mul_of_one_le_left (norm_nonneg _) (by unfold K; linarith [norm_nonneg L])))
  let A := ginibreFramePairLeftDeviation x
  let Y := hermitianMatrixOfCoordinates x
  have hA : A.IsHermitian := (Matrix.isHermitian_mul_conjTranspose_self _).sub Matrix.isHermitian_one
  obtain ⟨hY,hDiff,_,hAN,_⟩ := ginibreFramePairGram_bounds x hs hs' hS hD
  change ‖Y‖≤4*s at hY
  change ‖A-Y‖≤28*s^2 at hDiff
  change ‖A‖≤5*s at hAN
  have hEig (i : I) : |hA.eigenvalues i| ≤ 5*s :=
    (abs_eigenvalue_le_l2_opNorm A hA i).trans hAN
  have hLog := abs_ginibrePositiveLogTrace_sub_quadratic A hA (q := 0)
    le_rfl (by norm_num) (fun i ↦ (hEig i).trans (by linarith only [hs']))
  have hLog' : |Real.log ((1:M)+A).det.re - (A.trace.re - (A*A).trace.re/2)| ≤
      500*(k+1:ℝ)*s^3 := by
    have hSum : (∑ i : I, |hA.eigenvalues i|^3) ≤ ∑ _ : I, (5*s)^3 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hEig i) 3
    have h := hLog.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))
    simpa only [zero_mul,add_zero,sub_zero,one_mul,zero_sub,neg_mul,← sub_eq_add_neg,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      show -(1/2:ℝ)*(A*A).trace.re = -((A*A).trace.re/2) by ring,
      show 4*((k+1:ℝ)*(5*s)^3) = 500*(k+1:ℝ)*s^3 by ring] using h
  have hSq : |(A*A).trace.re-(Y*Y).trace.re| ≤ 252*(k+1:ℝ)*s^3 := by
    refine (abs_trace_sq_sub_le A Y).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (show ‖A‖+‖Y‖≤9*s by linarith only [hY,hAN]) hDiff
        (norm_nonneg _) (by positivity)) (by positivity)).trans_eq ?_)
    ring
  have he : ginibreFrameLogGramCoboundary x =
      -(Real.log ((1:M)+A).det.re - (A.trace.re-(A*A).trace.re/2)) +
      ((A*A).trace.re-(Y*Y).trace.re)/2 := by
    unfold ginibreFrameLogGramCoboundary A Y
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add hLog' (div_le_div_of_nonneg_right hSq (by norm_num))).trans_eq (by unfold s; ring)

theorem exists_norm_ginibreFramePairLeftDeviation_sub_le_quadratic :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x : X, ‖x‖ ≤ r →
      ‖ginibreFramePairLeftDeviation x - hermitianMatrixOfCoordinates x‖ ≤ C*‖x‖^2 := by
  let L := (ginibreFrameShearLinear (k := k)).toContinuousLinearMap
  let K := ‖L‖+1
  let r := 1/(40*K)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨r,28*K^2,by unfold r; positivity,by positivity,?_⟩
  intro x hx
  let s := K*‖x‖
  have hs : 0 ≤ s := mul_nonneg hK.le (norm_nonneg _)
  have hs' : s ≤ 1/40 := by
    refine (mul_le_mul_of_nonneg_left hx hK.le).trans_eq ?_
    unfold r
    field_simp
  have hS : ‖ginibreFrameShear x‖≤s := (L.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (by unfold K; linarith) (norm_nonneg _))
  have hD (i : I) : |x.1 i/2| ≤ s := by
    have h : |x.1 i|≤‖x‖ := (by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.1 i : |x.1 i|≤‖x.1‖).trans (norm_fst_le x)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans
      (h.trans (le_mul_of_one_le_left (norm_nonneg _) (by unfold K; linarith [norm_nonneg L])))
  exact (ginibreFramePairGram_bounds x hs hs' hS hD).2.1.trans_eq (by unfold s; ring)

end NHBandPoisson
