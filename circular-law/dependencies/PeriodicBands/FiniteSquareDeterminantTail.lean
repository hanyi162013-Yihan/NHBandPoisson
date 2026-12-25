module

public import PeriodicBands.FiniteFamilyDeterminantTail
public import PeriodicBands.OriginalRectangularNoise

/-! # The original square-tail theorem for finite row and column law patterns -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def repeatFiniteRows {α : Type*} {m : ℕ} (hm : 0 < m) (f : Fin m → α) (n : ℕ) : α :=
  f ⟨n % m, Nat.mod_lt n hm⟩

theorem repeatFiniteRows_apply {α : Type*} {m : ℕ} (hm : 0 < m) (f : Fin m → α) (i : Fin m) :
    repeatFiniteRows hm f i.val = f i := by
  unfold repeatFiniteRows
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem finite_family_original_finite_square_tail {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ r : ℕ → ℝ,
      (∀ w, 0 ≤ r w) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ tags : Fin m → Fin m → F, ∀ θ : Fin m → Fin m → ℝ,
        (∀ i j, θ i j ∈ Set.Icc ell L) → ∀ D : Matrix (Fin m) (Fin m) ℂ, ∀ q : ℕ, 0 < q →
        (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
          {x | ‖(originalRectangularNoise θ x + D).det‖ < Real.exp (-C * q * ((m : ℝ) + graphLogVolume D))} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (m : ℝ)) / m) + r m) := by
  obtain ⟨C, c, hC, hc, r, hr, hrLimit, hTail⟩ := finite_family_original_determinant_lower_tail laws hell hL
  refine ⟨C, c, hC, hc, r, hr, hrLimit, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop (1 : ℕ)] with m hTail hm
  intro tags θ hθ D q hq
  have h := hTail (repeatFiniteRows hm tags) (repeatFiniteRows hm θ)
    (fun n j => hθ ⟨n % m, Nat.mod_lt n hm⟩ j) D q hq
  change (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
    {x | ‖Matrix.det (fun i j : Fin m => ((θ i j * x i j / Real.sqrt m : ℝ) : ℂ) + D i j)‖ <
      Real.exp (-C * q * ((m : ℝ) + graphLogVolume D))} ≤ _
  simpa only [repeatFiniteRows_apply] using h

end PeriodicBands
