module

public import NHBandPoisson.KernelTransmissionScale

/-! The translation scale and the geometric envelope on its full segment. -/

@[expose] public section

open Set

namespace NHBandPoisson

noncomputable def kernelTransmissionStep (W : ℕ) (q : ℝ) : ℝ :=
  (3/4)/((W : ℝ)*(2*(1-q)/3))

noncomputable def kernelTransmissionDecay (δ : ℝ) : ℝ := 14/(14+δ/1000)

theorem kernelTransmissionDecay_mem {δ : ℝ} (hδ : 0<δ) :
    0≤kernelTransmissionDecay δ ∧ kernelTransmissionDecay δ<1 := by
  unfold kernelTransmissionDecay
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only [hδ])⟩

theorem kernelTransmissionStep_bounds {W : ℕ} {q δ : ℝ} (hW : 0<W) (hq : 0≤q)
    (hδ : 0<δ) (hq' : q≤1-δ) :
    let h := kernelTransmissionStep W q
    0<h ∧ (W : ℝ)*(2*(1-q)/3)*h=3/4 ∧
      1≤(W : ℝ)*h ∧ (W : ℝ)*h≤9/(8*δ) ∧ h≤9/(8*δ*(W : ℝ)) := by
  let a := 2*(1-q)/3
  let h := kernelTransmissionStep W q
  have hW' : (0 : ℝ)<W := by exact_mod_cast hW
  have ha : 0<a := by unfold a; linarith only [hδ,hq']
  have hh : 0<h := by unfold h kernelTransmissionStep; exact div_pos (by norm_num) (mul_pos hW' ha)
  have hMain : (W : ℝ)*a*h=3/4 := by
    change (W : ℝ)*a*((3/4)/((W : ℝ)*a))=3/4
    exact mul_div_cancel₀ _ (mul_ne_zero hW'.ne' ha.ne')
  have hRe : (W : ℝ)*h=(3/4)/a := by
    apply (eq_div_iff ha.ne').mpr
    exact (by rw [mul_right_comm]; exact hMain)
  have hL : 1≤(W : ℝ)*h := by
    rw [hRe,le_div_iff₀ ha,one_mul]
    unfold a
    linarith only [hq]
  have hU : (W : ℝ)*h≤9/(8*δ) := by
    rw [hRe,div_le_div_iff₀ ha (by positivity : 0<8*δ)]
    unfold a
    linarith only [hq']
  refine ⟨hh,hMain,hL,hU,?_⟩
  rw [← div_div,le_div_iff₀ hW',mul_comm]
  exact hU

/-- Every point of the translation segment stays within the geometric
boundary envelope, with a width-dependent interior floor. -/
theorem kernelScoreSeed_uniformShift_envelope {k n : ℕ} (z : ℂ) (δ θ : ℝ)
    (hδ : 0<δ) (hδ' : δ≤1) (hz : ‖z‖^2≤1-δ) (hθ : 0≤θ) (hθ' : θ≤1)
    (hSmall : kernelTransmissionBulkFloor δ (k+1)≤1/4)
    (y : Fin n → ℝ) (hy : y∈kernelScoreSeed k n z θ) :
    ∀ t ∈ Icc 0 (kernelTransmissionStep (k+1) (‖z‖^2)), ∀ i,
      |y i+t|≤kernelTransmissionBulkFloor δ (k+1)+Real.log 20*(kernelTransmissionDecay δ)^pathBondDepth i := by
  let W := k+1
  let q := ‖z‖^2
  let Q := kernelTransmissionCoefficient k n z θ
  let g := kernelScoreSeedThreshold W
  let G := kernelTransmissionBulkFloor δ W
  let K := Real.log 20
  let τ := kernelTransmissionDecay δ
  let H := kernelTransmissionStep W q
  have hW : 0<W := by unfold W; omega
  have hq : 0≤q := sq_nonneg _
  have hq' : ‖z‖^2≤1 := by linarith only [hz,hδ]
  have hQ := kernelTransmissionCoefficient_mem (k := k) (n := n) z hq' θ hθ hθ'
  have hg : 0≤g := kernelScoreSeedThreshold_nonneg W
  have h_gG : g≤G := by
    have hm : 1≤1000/δ := (le_div_iff₀ hδ).mpr (by linarith only [hδ'])
    exact (le_mul_of_one_le_left hg hm).trans
      (le_add_of_nonneg_right (show 0≤9/(8*δ*(W : ℝ)) by positivity))
  have hH := (kernelTransmissionStep_bounds hW hq hδ hz).2.2.2.2
  have hBed := openPath_increment_le_of_scores Q y hδ hq hz
    (fun b ↦ (hQ b).1) (fun b ↦ (hQ b).2)
    (kernelTransmissionCoefficient_interior k z θ)
    hg (h_gG.trans hSmall) hy
  intro t ht i
  have hK : 0≤K := Real.log_nonneg (by norm_num)
  have hτ : 0≤τ := (kernelTransmissionDecay_mem hδ).1
  have hB : max ((1000/δ)*g) (K*τ^pathBondDepth i) ≤
      (1000/δ)*g+K*τ^pathBondDepth i := by
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have hI := (hBed i).trans hB
  have hY := (abs_add_le (y i) t).trans (add_le_add hI (show |t|≤H by rw [abs_of_nonneg ht.1]; exact ht.2))
  change |y i+t|≤G+K*τ^pathBondDepth i
  unfold G kernelTransmissionBulkFloor
  linarith only [hY,hH]

end NHBandPoisson
