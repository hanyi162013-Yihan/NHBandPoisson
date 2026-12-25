module

public import NHBandPoisson.GinibreSpectralBridgeDyadicMoments

/-! Every prescribed fixed moment of the maximum heat displacement
scales with the square root of the total bridge time. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)

def ginibreHeatPrefixMaximum {k L : ℕ} (x : Fin L → G[k]) : ℝ :=
  (Finset.univ : Finset (Fin (L+1))).sup' Finset.univ_nonempty (fun i ↦
    ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x 0 i.val))

theorem measurable_ginibreHeatPrefixMaximum (k L : ℕ) :
    Measurable (ginibreHeatPrefixMaximum (k:=k) (L:=L)) := by
  let f (i : Fin (L+1)) (x : Fin L → G[k]) := ginibreUnitaryChordalLength
    (ginibreGroupIntervalProduct x 0 i.val)
  have hf (i : Fin (L+1)) : Measurable (f i) :=
    measurable_ginibreUnitaryChordalLength.comp (measurable_ginibreGroupIntervalProduct L 0 i.val)
  have h := Finset.measurable_sup' (s:=Finset.univ) (f:=f) Finset.univ_nonempty (fun i _ ↦ hf i)
  convert h using 1
  funext x
  exact (Finset.sup'_apply Finset.univ_nonempty f x).symm

theorem ginibreHeatPrefixMaximum_nonneg {k L : ℕ} (x : Fin L → G[k]) : 0≤ginibreHeatPrefixMaximum x := by
  let f (i : Fin (L+1)) := ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x 0 i.val)
  exact (ginibreUnitaryChordalLength_nonneg _).trans
    (Finset.le_sup' f (Finset.mem_univ 0))

set_option maxHeartbeats 6500000 in
theorem exists_eLpNorm_ginibreSpectralHeatBridge_maximum_le (k : ℕ) (hk : 0<k) :
    ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, 2≤j → ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l : ℕ,
      (l+1:ℝ)*τ≤T →
      eLpNorm (ginibreHeatPrefixMaximum (k:=k) (L:=l+1)) ((2*j:ℕ):ℝ≥0∞)
        (ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*Real.sqrt ((l+1:ℝ)*τ)) := by
  obtain ⟨T,hT,hInt⟩ := exists_ginibreSpectralHeatBridge_interval_energy_moments_le k hk
  obtain ⟨K,hK,hSeries⟩ := exists_sum_ginibreDyadicMomentScale_le
  refine ⟨T,hT,fun j hj ↦ ?_⟩
  obtain ⟨C,hC,hInterval⟩ := hInt j (by omega)
  let A := C^(1/(2*(j:ℝ)))
  let B := 2*A*K*Real.sqrt 2
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro τ hτ l hSmall
  let Ω := Fin (l+1) → G[k]
  let ν := ginibreSpectralHeatBridge k τ l
  let p : ℝ≥0∞ := ((2*j:ℕ):ℝ≥0∞)
  have hp : 1≤p := by unfold p; exact_mod_cast (show 1≤2*j by omega)
  let d := Nat.clog 2 (l+1)
  let s := Finset.range (d+1)
  let m (b : ℕ) (x : Ω) := ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b
  let f (b : ℕ) (x : Ω) := 2*m b x
  let F : Ω → ℝ := ∑ b∈s, f b
  let q (b : ℕ) := ((2:ℝ)^(d-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b)
  have hm (b : ℕ) : eLpNorm (m b) p ν≤ENNReal.ofReal (A*q b*Real.sqrt τ) :=
    eLpNorm_ginibreDyadicHeatMaximum_le k l d b j hτ hC hj
      (fun a b hab hb ↦ hInterval τ hτ l a b hab hb hSmall)
  have hf (b : ℕ) : eLpNorm (f b) p ν≤ENNReal.ofReal (2*(A*q b*Real.sqrt τ)) := by
    have he : f b=m b+m b := by funext x; simp [f,Pi.add_apply,two_mul]
    rw [he]
    refine (eLpNorm_add_le hp).trans ((add_le_add (hm b) (hm b)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),two_mul]
  have hPt (x : Ω) : ginibreHeatPrefixMaximum x≤F x := by
    unfold ginibreHeatPrefixMaximum
    apply Finset.sup'_le
    intro i _
    have hL : l+1≤2^d := Nat.le_pow_clog (by decide) _
    have hOne : ginibreUnitaryChordalLength (1:G[k])=0 := by
      simp [ginibreUnitaryChordalLength,ginibreAngularStepEnergy,ginibreHilbertSchmidtSq_eq_sum]
    simpa only [F,s,f,m,Finset.sum_apply] using ginibreGroupIntervalProduct_length_le_dyadic
      ginibreUnitaryChordalLength ginibreUnitaryChordalLength_nonneg hOne ginibreUnitaryChordalLength_mul_le
      x (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt) ((Nat.le_of_lt_succ i.isLt).trans hL)
  have hF : eLpNorm F p ν≤ENNReal.ofReal (2*A*(K*Real.sqrt ((2:ℝ)^d))*Real.sqrt τ) := by
    unfold F
    refine (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum (fun b _ ↦ hf b)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he (b : ℕ) : 2*(A*q b*Real.sqrt τ)=(2*A*Real.sqrt τ)*q b := by ring
    simp_rw [he,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hSeries d) (by positivity : 0≤2*A*Real.sqrt τ)).trans_eq ?_
    ring
  have hPref : eLpNorm (ginibreHeatPrefixMaximum (k:=k) (L:=l+1)) p ν≤eLpNorm F p ν := by
    apply eLpNorm_mono_ae_real (measurable_ginibreHeatPrefixMaximum k (l+1)).aestronglyMeasurable
    exact ae_of_all _ (fun x ↦ (Real.norm_of_nonneg (ginibreHeatPrefixMaximum_nonneg x)).le.trans (hPt x))
  refine hPref.trans (hF.trans (ENNReal.ofReal_le_ofReal ?_))
  have hPad : (2:ℝ)^d≤2*(l+1:ℝ) := by
    exact_mod_cast pow_two_clog_le_double (Nat.succ_pos l)
  calc
    _ = (2*A*K)*Real.sqrt ((2:ℝ)^d*τ) := by rw [Real.sqrt_mul (by positivity)]; ring
    _ ≤ (2*A*K)*Real.sqrt (2*((l+1:ℝ)*τ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.sqrt_le_sqrt
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hPad hτ.le
    _ = _ := by
      unfold B
      rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
      ring

end NHBandPoisson
