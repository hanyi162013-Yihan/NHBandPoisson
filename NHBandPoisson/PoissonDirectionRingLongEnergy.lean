module

public import NHBandPoisson.PoissonDirectionRingLongProfile
public import NHBandPoisson.PoissonDirectionRingObservableTransfer
public import NHBandPoisson.PoissonDirectionRingMax

/-! The exponential tail in (C.2) for periodic deleted rows.
The test argument first gives the estimate almost everywhere in the
spectral variable. Openness of the strict violation event gives it
at every point of the prescribed bulk disk. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson.DirectionRing

variable {W n m k : ℕ}

def energyEvent (W n : ℕ) (c : ℝ) : OpenProfileEvent W n where
  vector := violation c
  open_vector := isOpen_violation c
  profile := fun z ↦ bad n (‖z‖^2) c
  measurable_profile := by
    change MeasurableSet {p : ℂ × RingIncrements n | ∃ i, 1-c < tilt i (‖p.1‖^2) p.2}
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const ?_
    unfold tilt ratio neighborhoodRatio
    have hy (j : Fin n) : Measurable (fun p : ℂ × RingIncrements n ↦ p.2.val j) :=
      (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)
    exact ((measurable_fst.norm.pow_const 2).const_mul _).div
      ((measurable_const.add (hy _).neg.exp).add (hy _).exp)

private theorem dimension_loss_exp {d b : ℝ} (hn : 0 < n)
    (h : 12*(((m+2)*n:ℕ):ℝ)^(5:ℝ)*Real.exp (-d*(m+2:ℕ)) ≤ Real.exp (-b*(m+2:ℕ))) :
    let w := ((m+2:ℕ):ℝ)
    let N := (((m+2)*n:ℕ):ℝ)
    ENNReal.ofReal 4 * (((m+1:ℕ):ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-d*w)) *
      ((((m+2)*n:ℕ):ℝ≥0∞) * ENNReal.ofReal (3*w*N^2 / Real.pi)))) ≤
    ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (Real.exp (-b*w)) := by
  intro w N
  have hw : w ≤ N := by unfold w N; exact_mod_cast Nat.le_mul_of_pos_right _ hn
  have hm : ((m+1:ℕ):ℝ) ≤ N := (Nat.cast_le.mpr (Nat.le_succ (m+1))).trans hw
  have hN : 0 ≤ N := by unfold N; positivity
  have hw₀ : 0 ≤ w := by unfold w; positivity
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_ofNat] at h
  calc
    _ ≤ 4*(N*(Real.exp (-d*w)*(N*(3*N*N^2/Real.pi)))) := by gcongr
    _ = Real.pi⁻¹ * (12*N^5*Real.exp (-d*w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

namespace OpenProfileEvent

set_option maxHeartbeats 1000000 in
theorem transfer_exp {δ d b : ℝ} (hδ : 0 < δ) (hn : 4 ≤ k+1)
    (hs : 12*(((m+2)*(k+1):ℕ):ℝ)^(5:ℝ)*Real.exp (-d*(m+2:ℕ)) ≤ Real.exp (-b*(m+2:ℕ)))
    (i : Site (m+2) (k+1)) {E : OpenProfileEvent (m+2) (k+1)}
    (hE : E.Compatible)
    (hT : E.Tail (δ/2) i (ENNReal.ofReal (Real.exp (-d*(m+2:ℕ)))))
    (z : ℂ) (hz : z ∈ bulk δ) :
    risk i E z ≤ ENNReal.ofReal (Real.exp (-b*(m+2:ℕ))) := by
  have hwp : 0 < m+2 := by omega
  apply risk_everywhere hwp i E (δ:=δ/2) _ z (lt_of_le_of_lt hz (by linarith))
  apply risk_of_tests i
  intro f hf hf₀
  have hSupp (z : ℂ) (hz : 1<‖z‖) : f z=0 := by
    apply hf₀
    intro hh
    change ‖z‖^2 ≤ 1-δ/2 at hh
    nlinarith [sq_nonneg (‖z‖-1)]
  have hB := row_gamma hwp hn i E hf hSupp
  simp_rw [cancel_row hwp hn i E _ hf] at hB
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_congr_ae (ae_lineTest hwp hn i hE hf)] at hB
  have hCount := count_le hn i ENNReal.ofReal_ne_top hT hf hf₀
  have hOrd := ordinary_bound hwp hn i hf
  have hDim := dimension_loss_exp (by omega) hs
  have hp : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.mul_le_mul_iff_right hp ENNReal.ofReal_ne_top).mp
  refine hB.trans ((mul_le_mul' le_rfl (hCount.trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hOrd)))).trans ?_)
  rw [← mul_assoc (ENNReal.ofReal Real.pi⁻¹)]
  refine le_trans ?_ (mul_le_mul' hDim le_rfl)
  apply le_of_eq
  ac_rfl

end OpenProfileEvent

theorem long_risk {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, 4 ≤ n → (n:ℝ) ≤ Real.exp (b*W) → ∀ z ∈ bulk δ, ∀ i : Site W n,
      risk i c z ≤ ENNReal.ofReal (Real.exp (-b*W)) := by
  obtain ⟨c,hc,d,hd,h⟩ := long_profile_tail (half_pos hδ) (by linarith only [hδ'])
  obtain ⟨b,hb,he⟩ := absorb_dimension hd (by norm_num : (0:ℝ)<12) (by norm_num : (0:ℝ)≤5)
  refine ⟨c,hc,b,hb.1,?_⟩
  filter_upwards [h,he,eventually_ge_atTop 2] with W hW he hw n hn hn' z hz i
  obtain ⟨m,rfl⟩ : ∃ m, W=m+2 := ⟨W-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have hd' := hn'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.2 (by positivity)))
  exact OpenProfileEvent.transfer_exp (E:=energyEvent _ _ c) hδ hn (he _ (by omega) hn') i
    (bad_iff c) (fun w hw u hu ↦ hW m k rfl hn hd' w hw i.1 u hu) z hz

end NHBandPoisson.DirectionRing

namespace NHBandPoisson

open DirectionRing

/-- The first inequality in (C.2) on the ring, for both the pinned
kernel line and the equivalent resolvent column. -/
theorem direction_ring_max_exponential {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, 4 ≤ n → (n:ℝ) ≤ Real.exp (b*W) → ∀ z ∈ bulk δ, ∀ i : Site W n,
      matrixLaw W n {X | ∃ a, 1-c < periodicColumnEnergy z (pinnedRowCandidate X z i) a} ≤
        ENNReal.ofReal (Real.exp (-b*W)) ∧
      matrixLaw W n {X | ∃ a, 1-c < periodicColumnEnergy z (revisedCoreColumn X z i) a} ≤
        ENNReal.ofReal (Real.exp (-b*W)) := by
  obtain ⟨c,hc,b,hb,h⟩ := long_risk hδ hδ'
  refine ⟨c,hc,b,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' z hz i
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have he := hW _ hn hn' z hz i
  refine ⟨le_trans (measure_mono ?_) he,(periodicColumn_max_le hw z i hc.2).trans he⟩
  rintro A ⟨a,ha⟩
  exact periodicColumnEnergy_violation z _ hc.2 a ha

/-- The logarithmic length condition of (C.2), with the same constant
in the length restriction and the exponential probability bound. -/
theorem direction_ring_C2_energy {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, W^2 < n → Real.log (2*n) ≤ b*W → ∀ z ∈ bulk δ, ∀ i : Site W n,
      matrixLaw W n {X | ∃ a, 1-c < periodicColumnEnergy z (pinnedRowCandidate X z i) a} ≤
        ENNReal.ofReal (Real.exp (-b*W)) ∧
      matrixLaw W n {X | ∃ a, 1-c < periodicColumnEnergy z (revisedCoreColumn X z i) a} ≤
        ENNReal.ofReal (Real.exp (-b*W)) := by
  obtain ⟨c,hc,b,hb,h⟩ := direction_ring_max_exponential hδ hδ'
  refine ⟨c,hc,b,hb,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with W hW hw n hn hn' z hz i
  have hn₀ : 0 < n := by omega
  have hs : (n:ℝ) ≤ Real.exp (b*W) :=
    (show (n:ℝ) ≤ 2*n by linarith).trans ((Real.log_le_iff_le_exp (by positivity)).mp hn')
  exact hW n (by nlinarith only [hw,hn]) hs z hz i

end NHBandPoisson
