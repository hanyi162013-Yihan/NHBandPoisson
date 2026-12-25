module

public import NHBandPoisson.RevisedCoreShiftBoth
public import NHBandPoisson.RevisedCoreReadBlock

/-! Section 6.2 on short intervals. We pay an exponential factor to
compare arbitrary observables of the block ratio across an endpoint
shift. The resulting bound is useful for powers proportional to W. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

/-- A domination of the law of the kernel line, used twice in the
comparison with the completed path. -/
def PoissonShortChange (W : ℕ) (K : ℝ) : Prop :=
  ∀ {d : ℕ} {p : Fin d} {M : DirectionArray p} {b : Fin d → ℝ},
    DirectionSpectrum W M b → (∀ j, b j ≤ 3) →
    ∀ {F : (Fin d → ℂ) → ℝ≥0∞}, Measurable F →
    (∫⁻ Z, F (directionNull Z) ∂directionArrayLaw p) ≤
      ENNReal.ofReal K * ∫⁻ Z, F (directionNull (Z+M)) ∂directionArrayLaw p

variable {w : ℂ} {K : ℝ}

/-- A conditional comparison for the two readings of the same
homogeneous solution. No direction cutoff is required. -/
theorem poisson_short_change_frame (hW : 0 < W) (hw : ‖w‖^2 ≤ 1)
    (hchange : PoissonShortChange W K)
    (i : Site W n) (a k : Fin n) (T : BandMatrix W n)
    (hs : DirectionSupported E a T) (hT : T.det ≠ 0) (hpin : T⁻¹ (a,i.2) i ≠ 0)
    (h₀ : ∀ᵐ Y ∂μ, (revisedCoreChange a T 0 Y).det ≠ 0)
    (h₁ : ∀ᵐ Y ∂μ, (revisedCoreChange a T w Y).det ≠ 0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Y, f (revisedCoreBlockQuot i k (revisedCoreChange a T 0 Y)) ∂μ) ≤
      ENNReal.ofReal K * ∫⁻ Y, f (revisedCoreBlockQuot i k (revisedCoreChange a T w Y)) ∂μ := by
  obtain ⟨m,hm,p,⟨R⟩⟩ := exists_directionRows i a
  obtain ⟨H,b,hV,_,hM,hE,hspan⟩ :=
    R.revisedCore_frame T hT w (R.generator_injective E T hs hT hpin)
  let V := revisedCoreRead H a
  let Z := R.noise E V
  let M := R.shift w V
  have hZ := DirectionRows.noise_law R.entry_open hW V hV
  let A := revisedCoreReadBlock H k
  let B := revisedCoreReadBlock H i.1
  let G (v : Fin (m+1) → ℂ) := Real.sqrt (directionTotal (A *ᵥ v)) /
    Real.sqrt (directionTotal (B *ᵥ v))
  have hg : Measurable G := by
    unfold G directionTotal
    fun_prop
  have he (z : ℂ) (hz : ∀ᵐ Y ∂μ, (revisedCoreChange a T z Y).det ≠ 0) :
      (∫⁻ Y, f (revisedCoreBlockQuot i k (revisedCoreChange a T z Y)) ∂μ) =
        ∫⁻ X, f (G (directionNull (X + R.shift z V))) ∂directionArrayLaw p := by
    have hm : Measurable (fun X ↦ f (G (directionNull (X + R.shift z V)))) :=
      (hf.comp hg).comp ((measurable_directionNull _).comp
        (continuous_id.add (continuous_const (y:=R.shift z V))).measurable)
    rw [← hZ.lintegral_comp hm]
    apply lintegral_congr_ae
    filter_upwards [R.revisedCore_column T z H hV hspan hW hz] with Y hy
    obtain ⟨t,ht,hcol⟩ := hy
    exact congrArg f (revisedCore_block_read_quot _ i k H _ t ht hcol)
  rw [he 0 h₀,he w h₁,show R.shift 0 V = 0 by simp [DirectionRows.shift]]
  simp only [add_zero]
  exact hchange hM (revisedCore_spectrum_bound hw b V hE) (hf.comp hg)

end NHBandPoisson
