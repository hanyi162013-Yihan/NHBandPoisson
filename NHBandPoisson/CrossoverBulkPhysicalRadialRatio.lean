module

public import NHBandPoisson.CrossoverBulkPhysicalSmallSteps
public import NHBandPoisson.CrossoverBulkRadialShift
public import NHBandPoisson.CrossoverSourceAngularLocal

/-! Shrinking physical steps and traceless microscopic offsets let the
extensive determinant use the scalar radial shift on retained charts. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 5200000 in
theorem tendsto_det_crossoverBulkPhysicalRadialShift_ratio_of_small_steps_movingOffsets
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : ℕ→F→ℂ) (hD : ∀ n,(Matrix.diagonal (d n)).trace=0)
    {Q : ℝ} (hQ : 0≤Q) (hNorm : ∀ n,‖Matrix.diagonal (d n)‖≤Q)
    (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n) {K : ℝ} (hK : 0≤K)
    (hScale : ∀ᶠ n in atTop,ε n≤K/(l n+1:ℝ))
    (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n)
    (hLocal : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) :
    let G (f : ℕ→F→ℂ) n := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x n))
      (ginibrePhysicalFrameForward (x n)) (fun i ↦ R n i-ginibreRingRadialShift (f n) (y n) i) (y n) (a n)
    Tendsto (fun n ↦ (G (fun n j ↦ a n+(ε n:ℂ)*d n j) n).det/(G (fun n _ ↦ a n) n).det) atTop (𝓝 1) := by
  intro G
  have ha' (n : ℕ) : ‖a n‖≤1 := le_of_sq_le_sq (by linarith only [hδ,ha n]) zero_le_one
  obtain ⟨r,hr,hEntry⟩ := exists_crossoverBulkPhysicalBase_entry_envelope_of_small_steps l hSize a ha'
    (fun n _ ↦ a n) (fun u hu ↦ .of_forall fun n _ ↦ ⟨ha' n,by simpa only [sub_self,norm_zero] using hu.le⟩)
    x y R s hs hLocal
  obtain ⟨C,hC,hG,hFreeze⟩ := exists_crossoverPhysicalBase_inverse_freeze l a hδ ha
    (fun n ↦ ginibrePhysicalFrameBackward (x n)) (fun n ↦ ginibrePhysicalFrameForward (x n))
    (fun n i ↦ R n i-ginibreRingRadialShift (fun _ ↦ a n) (y n) i) y r hr
    (.of_forall fun n ↦ (hEntry n).1) (.of_forall fun n ↦ (hEntry n).2)
  let Γ n (i : J[l n]) := ginibreRingRadialAngularFactor (y n) i
  let Δ n (i : J[l n]) : ℝ := ‖(Γ n i)⁻¹-(1:M)‖
  let u n := Finset.univ.sup' (show (Finset.univ : Finset J[l n]).Nonempty from ⟨0,Finset.mem_univ _⟩) (Δ n)
  have hu n (i : J[l n]) : Δ n i≤u n := Finset.le_sup' (Δ n) (Finset.mem_univ i)
  have hu₀ n : 0≤u n := (norm_nonneg _).trans (hu n 0)
  have hNear (b : ℝ) (hb : 0<b) : ∀ᶠ n in atTop,∀ i,
      IsUnit (Γ n i).det ∧ Δ n i<b := by
    let rank : ℝ := ((k+1:ℕ):ℝ)
    have hRank : 0<rank := by unfold rank; positivity
    obtain ⟨e,he,H⟩ := exists_ginibreInverse_near_one (k:=k+1) (ε:=b/rank) (div_pos hb hRank)
    let K₀ := 2*rank/3
    have hK₀ : 0<K₀ := by unfold K₀; positivity
    filter_upwards [hLocal,hs.eventually_le_const (div_pos he hK₀)] with n hn hsn i
    have hRadial' : ginibreRadialEntryNorm (Γ n i-(1:M))≤K₀*s n :=
      norm_ginibreRingRadialAngularFactor_sub_one_le (hSize n) (y n) (hs₀ n)
        (fun j ↦ (ginibreRadialEntryNorm_le_l2 _).trans (hn j).2.2) i
    have hRadial := hRadial'.trans ((mul_le_mul_of_nonneg_left hsn hK₀.le).trans_eq
      (mul_div_cancel₀ e hK₀.ne'))
    obtain ⟨hUnit,hInv⟩ := H (Γ n i) hRadial
    refine ⟨hUnit,?_⟩
    have hNorm : Δ n i≤rank*ginibreRadialEntryNorm ((Γ n i)⁻¹-1) :=
      l2_norm_le_ginibreRadialEntryNorm ((Γ n i)⁻¹-1)
    exact hNorm.trans_lt ((mul_lt_mul_of_pos_left hInv hRank).trans_eq (mul_div_cancel₀ b hRank.ne'))
  have huLim : Tendsto u atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro b hb
    filter_upwards [hNear (b/2) (half_pos hb)] with n hn
    rw [dist_zero_right,Real.norm_of_nonneg (hu₀ n)]
    exact ((Finset.sup'_le _ _ fun i _ ↦ (hn i).2.le) : u n≤b/2).trans_lt (half_lt_self hb)
  have hChart : ∀ᶠ n in atTop,∀ i,IsUnit (Γ n i).det ∧ Δ n i≤u n :=
    (hNear 1 zero_lt_one).mono fun n hn i ↦ ⟨(hn i).1,hu n i⟩
  exact tendsto_det_crossoverBulkRadialShift_ratio_movingOffsets l hl a hδ ha hC.le hK d hD hQ hNorm ε hε hScale y u huLim hChart
    (fun n ↦ ginibrePhysicalFrameBackward (x n)) (fun n ↦ ginibrePhysicalFrameForward (x n)) R hG hFreeze

set_option maxHeartbeats 4400000 in
theorem eventually_crossoverBulkPhysicalRadialShift_ratio_near_one_movingOffsets
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : ℕ→F→ℂ) (hD : ∀ n,(Matrix.diagonal (d n)).trace=0)
    {Q : ℝ} (hQ : 0≤Q) (hNorm : ∀ n,‖Matrix.diagonal (d n)‖≤Q)
    (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n) {K : ℝ} (hK : 0≤K)
    (hScale : ∀ᶠ n in atTop,ε n≤K/(l n+1:ℝ))
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n) {b : ℝ} (hb : 0<b) :
    ∀ᶠ n in atTop,∀ (x : X[l n]) (y : J[l n]→U) (R : J[l n]→M),
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤s n ∧
        ‖R i-1‖≤s n ∧ ‖(y (finRotate (l n+1) i)).val-(y i).val‖≤s n) →
      let G (f : F→ℂ) := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
        (ginibrePhysicalFrameForward x) (fun i ↦ R i-ginibreRingRadialShift f y i) y (a n)
      ‖(G (fun j ↦ a n+(ε n:ℂ)*d n j)).det/(G (fun _ ↦ a n)).det-1‖<b := by
  by_contra h
  have hBad := not_eventually.mp h
  push Not at hBad
  obtain ⟨f,hf,hWitness⟩ := extraction_of_frequently_atTop hBad
  have hf' := hf.tendsto_atTop
  choose x y R hLocal hFar using hWitness
  have h := tendsto_det_crossoverBulkPhysicalRadialShift_ratio_of_small_steps_movingOffsets (l ∘ f) (hl.comp hf')
    (fun n ↦ hSize (f n)) (a ∘ f) hδ (fun n ↦ ha (f n)) (d ∘ f) (fun n ↦ hD (f n)) hQ (fun n ↦ hNorm (f n)) (ε ∘ f)
    (fun n ↦ hε (f n)) hK (hf'.eventually hScale) x y R (s ∘ f) (hs.comp hf')
    (fun n ↦ hs₀ (f n)) (.of_forall hLocal)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp h b hb).exists
  exact hFar n (by simpa only [dist_eq_norm,Function.comp_apply] using hn)

set_option maxHeartbeats 5200000 in
theorem tendsto_det_crossoverBulkPhysicalRadialShift_ratio_of_small_steps
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : F→ℂ) (hD : (Matrix.diagonal d).trace=0)
    (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n) {K : ℝ} (hK : 0≤K)
    (hScale : ∀ᶠ n in atTop,ε n≤K/(l n+1:ℝ))
    (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n)
    (hLocal : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) :
    let G (f : ℕ→F→ℂ) n := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x n))
      (ginibrePhysicalFrameForward (x n)) (fun i ↦ R n i-ginibreRingRadialShift (f n) (y n) i) (y n) (a n)
    Tendsto (fun n ↦ (G (fun n j ↦ a n+(ε n:ℂ)*d j) n).det/(G (fun n _ ↦ a n) n).det) atTop (𝓝 1) :=
  tendsto_det_crossoverBulkPhysicalRadialShift_ratio_of_small_steps_movingOffsets l hl hSize a hδ ha (fun _ ↦ d) (fun _ ↦ hD)
    (norm_nonneg _) (fun _ ↦ le_rfl) ε hε hK hScale x y R s hs hs₀ hLocal

set_option maxHeartbeats 4400000 in
theorem eventually_crossoverBulkPhysicalRadialShift_ratio_near_one
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : F→ℂ) (hD : (Matrix.diagonal d).trace=0)
    (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n) {K : ℝ} (hK : 0≤K)
    (hScale : ∀ᶠ n in atTop,ε n≤K/(l n+1:ℝ))
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n) {b : ℝ} (hb : 0<b) :
    ∀ᶠ n in atTop,∀ (x : X[l n]) (y : J[l n]→U) (R : J[l n]→M),
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤s n ∧
        ‖R i-1‖≤s n ∧ ‖(y (finRotate (l n+1) i)).val-(y i).val‖≤s n) →
      let G (f : F→ℂ) := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
        (ginibrePhysicalFrameForward x) (fun i ↦ R i-ginibreRingRadialShift f y i) y (a n)
      ‖(G (fun j ↦ a n+(ε n:ℂ)*d j)).det/(G (fun _ ↦ a n)).det-1‖<b :=
  eventually_crossoverBulkPhysicalRadialShift_ratio_near_one_movingOffsets l hl hSize a hδ ha (fun _ ↦ d) (fun _ ↦ hD)
    (norm_nonneg _) (fun _ ↦ le_rfl) ε hε hK hScale s hs hs₀ hb


end NHBandPoisson
