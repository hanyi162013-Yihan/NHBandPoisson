module

public import NHBandPoisson.CrossoverCenterMomentIdentities
public import NHBandPoisson.CrossoverPalmDensityMeasure

/-! The center pair density is a nonnegative continuous function of
the difference of its two spectral arguments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem crossoverCenterCanonicalFactorialDensity_nonneg (k : ℕ)
    {τ : ℝ} (hτ : 0<τ) (x : Fin (k+1)→ℂ) :
    0≤crossoverCenterCanonicalFactorialDensity k hτ x := by
  obtain ⟨L,hL,hA⟩ := crossoverCenterCanonicalLimit_aspectSchedule k hτ
  let l n := 1+L n
  let W n := k+1+n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hW : Tendsto W atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) tendsto_id
  have hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,W,Nat.cast_add,Nat.cast_one] using hA
  have h := tendstoLocallyUniformly_crossoverCenterFiniteFactorialDensity k l W hl hW hτ hRatio
  exact ge_of_tendsto
    (h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
    (.of_forall fun n ↦ crossoverCenterFiniteFactorialDensity_nonneg _ _ _ _)

def crossoverCenterReducedPalmDensity {τ : ℝ} (hτ : 0<τ) (z : ℂ) : ℝ :=
  Real.pi*crossoverCenterCanonicalFactorialDensity 1 hτ ![0,z]

theorem continuous_crossoverCenterReducedPalmDensity {τ : ℝ} (hτ : 0<τ) :
    Continuous (crossoverCenterReducedPalmDensity hτ) := by
  have h : Continuous (fun z : ℂ ↦ (![0,z] : Fin 2→ℂ)) :=
    continuous_pi fun j ↦ by fin_cases j <;> simp <;> fun_prop
  exact ((continuous_crossoverCenterCanonicalFactorialDensity 1 hτ).comp h).const_mul _

theorem crossoverCenterReducedPalmDensity_nonneg {τ : ℝ} (hτ : 0<τ) (z : ℂ) :
    0≤crossoverCenterReducedPalmDensity hτ z :=
  mul_nonneg Real.pi_pos.le (crossoverCenterCanonicalFactorialDensity_nonneg 1 hτ _)

theorem crossoverCenterCanonicalFactorialDensity_pair_difference {τ : ℝ} (hτ : 0<τ) (z w : ℂ) :
    crossoverCenterCanonicalFactorialDensity 1 hτ ![z,w] =
      Real.pi⁻¹*crossoverCenterReducedPalmDensity hτ (w-z) := by
  have he : (fun i : Fin 2 ↦ (![z,w] : Fin 2→ℂ) i + (-z))=![0,w-z] := by
    funext i
    fin_cases i <;> simp [sub_eq_add_neg]
  have h := crossoverCenterCanonicalFactorialDensity_translate 1 hτ ![z,w] (-z)
  rw [he] at h
  unfold crossoverCenterReducedPalmDensity
  rw [← mul_assoc,inv_mul_cancel₀ Real.pi_pos.ne',one_mul]
  exact h.symm

theorem crossoverCenterCanonicalFactorialDensity_pair_swap {τ : ℝ} (hτ : 0<τ) (z w : ℂ) :
    crossoverCenterCanonicalFactorialDensity 1 hτ ![w,z] =
      crossoverCenterCanonicalFactorialDensity 1 hτ ![z,w] := by
  let u : Circle := -1
  let v : Fin 2→ℂ := (u:ℂ) • ![z,w]
  have he : (fun i ↦ v i+(z+w))=![w,z] := by
    funext i
    fin_cases i <;> simp [v,u]
  have h := crossoverCenterCanonicalFactorialDensity_translate 1 hτ v (z+w)
  rw [he] at h
  exact h.trans (crossoverCenterCanonicalFactorialDensity_rotate 1 hτ _ u)

end NHBandPoisson
