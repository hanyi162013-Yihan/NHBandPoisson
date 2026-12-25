module

public import NHBandPoisson.PoissonPrefactorUnscaled
public import NHBandPoisson.PoissonRatioAll

/-! Use the unscaled derivative in (B.7) along the segment with
displacement p/(Wα). The share u is fixed, so the exceptional
coefficient belongs to the potential and the branch prefactor carries
no derivative of the share tilt. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem probe_branch_line_derivative {F : (Fin n → ℝ) → ℝ} {y w : Fin n → ℝ}
    {s t a : ℝ} (h : HasDerivAt (fun v : ℝ ↦ F (y+t • s • w + v • w)) a 0) :
    HasDerivAt (fun v : ℝ ↦ F (y+v • s • w)) (s*a) t := by
  have hg : HasDerivAt (fun v : ℝ ↦ (v-t)*s) s t := by
    simpa using ((hasDerivAt_id' t).sub_const t).mul_const s
  have h' : HasDerivAt (fun v : ℝ ↦ F (y+t • s • w + v • w)) a ((t-t)*s) := by
    simpa using h
  convert h'.comp t hg using 1
  · funext v
    simp only [Function.comp_apply,mul_smul,sub_smul]
    abel
  · exact mul_comm _ _

theorem probe_branch_slope {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ B > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0<n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall W r q u y →
      ∀ p : ℝ, |p|≤1 → ∀ b : Bool,
      let x := probeRatioShift r j W q p
      let τ := (openBlockDistance r j:ℝ)/probeRatioScale W q
      let H := fun t : ℝ ↦ Real.log (growingDensityPinnedBranchPrefactor W r b q (y+t • x))
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt H (deriv H t) t ∧
        |deriv H t - p*τ/2| ≤ |p| *τ/32 + B := by
  obtain ⟨C,hC,h⟩ := poisson_section_4_1_drift hδ hδ'
  have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [h,hcast.eventually_ge_atTop (C/(2*δ/3)),eventually_ge_atTop 1]
    with W hW hlarge hw n hn hn' q hq r j u hu y hy p hp b x τ H t ht
  obtain ⟨a,ha,ha'⟩ := hW n hn hn' q hq r j u hu y hy p hp t ht b
  let s := p/probeRatioScale W q
  have hd : HasDerivAt H (s*a) t :=
    probe_branch_line_derivative (F:=fun v ↦ Real.log (growingDensityPinnedBranchPrefactor W r b q v))
      (w:=probeRatioDirection r j) (y:=y) (s:=s) (t:=t) ha
  rw [hd.deriv]
  refine ⟨hd,?_⟩
  obtain ⟨hs,hs',_⟩ := probeRatioScale_bounds (by positivity : (0:ℝ) < W) hδ hq
  have hBC : C ≤ probeRatioScale W q := ((div_le_iff₀ (by positivity)).mp hlarge).trans hs'
  let d : ℝ := openBlockDistance r j
  rw [show s*a-p*τ/2 = s*(a-d/2) by unfold s τ d; ring,abs_mul]
  refine (mul_le_mul_of_nonneg_left ha' (abs_nonneg s)).trans ?_
  rw [mul_add,show |s| *(d/32) = |p| *τ/32 by unfold s τ d; rw [abs_div,abs_of_pos hs]; ring]
  apply add_le_add le_rfl
  rw [show |s| = |p|/probeRatioScale W q by unfold s; rw [abs_div,abs_of_pos hs],
    div_mul_eq_mul_div,div_le_one hs]
  exact (mul_le_of_le_one_left hC.le hp).trans hBC


end NHBandPoisson

