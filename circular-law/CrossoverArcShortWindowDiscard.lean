module

public import CrossoverArcRotatedWindowLimit
public import NHBandPoisson.CrossoverArcConditionalShift

/-! The anti-clustering estimate bounds the expected number of points
lost when every independently shifted arc keeps only singleton windows. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

/-- The number of points discarded when only singleton windows are retained. -/
def crossoverArcDiscardedCount (n : ℕ) : ℕ := if 2≤n then n else 0

theorem crossoverArcDiscardedCount_le_factorial (n : ℕ) :
    crossoverArcDiscardedCount n≤n*(n-1) := by
  unfold crossoverArcDiscardedCount
  split_ifs with h
  · exact le_mul_of_one_le_right' (by omega)
  · exact Nat.zero_le _

private theorem eventually_crossoverArcRotatedIntervalWindowFactorial_uniform
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (s : ∀ n,Fin (l n+1))
    {B : ℝ} (hB : 0≤B) {D : Set ℂ} (hD : IsCompact D) (hVol : 0<(volume D).toReal)
    {δ : ℝ} (hδ : 0<δ) (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
      let N (X : BandMatrix (1+k n) (l n+1)) := crossoverArcWindowEquationCount
        (crossoverArcRotateSet (s n) (crossoverArcDiscreteInterval (l n) d))
        X a (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) D
      (∫⁻ X,((N X*(N X-1):ℕ):ℝ≥0∞) ∂matrixLaw (1+k n) (l n+1)) ≤
        ENNReal.ofReal ((2*(volume D).toReal*δ^2/(Real.pi*Real.log 2))*d*(d+(3*τ/2)*d^2/6)+η) := by
  classical
  let bound (n : ℕ) (a : Fin (l n+1)→ℂ) : Prop :=
    let N (X : BandMatrix (1+k n) (l n+1)) := crossoverArcWindowEquationCount
      (crossoverArcRotateSet (s n) (crossoverArcDiscreteInterval (l n) d))
      X a (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) D
    (∫⁻ X,((N X*(N X-1):ℕ):ℝ≥0∞) ∂matrixLaw (1+k n) (l n+1)) ≤
      ENNReal.ofReal ((2*(volume D).toReal*δ^2/(Real.pi*Real.log 2))*d*(d+(3*τ/2)*d^2/6)+η)
  let bad (n : ℕ) (a : Fin (l n+1)→ℂ) := (∀ i,‖a i‖≤B) ∧ ¬bound n a
  let a (n : ℕ) : Fin (l n+1)→ℂ := if h : ∃ v,bad n v then h.choose else 0
  have ha (n : ℕ) (i : Fin (l n+1)) : ‖a n i‖≤B := by
    unfold a
    split
    next h => exact h.choose_spec.1 i
    next => simpa using hB
  filter_upwards [eventually_crossoverArcRotatedIntervalWindowFactorial_le_shortArc
    hτ l k hl hk hLen hRatio d hd s a hB ha hD hVol hδ hDiam η hη] with n hn
  intro v hv
  change bound n v
  by_contra hfail
  have hex : ∃ v,bad n v := ⟨v,hv,hfail⟩
  have hBad : bad n (a n) := by simpa only [a,dite_eq_left hex] using hex.choose_spec
  exact hBad.2 hn

/-- A finite family of equally long arcs has the sum of the single-arc
factorial bounds as an upper bound on its expected discard cost. The
starting positions can vary with the dimensions of the band matrix. -/
theorem eventually_lintegral_sum_crossoverArcShiftedDiscardedCount_le
    {J : Type*} [Fintype J] {τ : ℝ} (hτ : 0<τ)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (s : ∀ n,J→Fin (l n+1))
    {r : ℝ} (hr : 0<r) {D : Set ℂ} (hD : IsCompact D) (hVol : 0<(volume D).toReal)
    {δ : ℝ} (hδ : 0<δ) (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ n in atTop,
      let A j := crossoverArcRotateSet (s n j) (crossoverArcDiscreteInterval (l n) d)
      let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
      let N (X : BandMatrix (1+k n) (l n+1)) j (t : ℂ) :=
        crossoverArcWindowEquationCount (A j) (crossoverArcAddGaussianShift (A j) (ε*t,X)) 0 ε D
      (∫⁻ X,∫⁻ t : J→ℂ,∑ j,(crossoverArcDiscardedCount (N X j (t j)):ℝ≥0∞)
        ∂Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift r) ∂matrixLaw (1+k n) (l n+1)) ≤
        (Fintype.card J:ℝ≥0∞)*
          ENNReal.ofReal ((2*(volume D).toReal*δ^2/(Real.pi*Real.log 2))*d*(d+(3*τ/2)*d^2/6)+η) := by
  classical
  let C := ENNReal.ofReal ((2*(volume D).toReal*δ^2/(Real.pi*Real.log 2))*d*(d+(3*τ/2)*d^2/6)+η)
  have hAll := Filter.eventually_all.mpr (fun j : J ↦
    eventually_crossoverArcRotatedIntervalWindowFactorial_uniform
      hτ l k hl hk hLen hRatio d hd (fun n ↦ s n j) hr.le hD hVol hδ hDiam hη)
  filter_upwards [hAll] with n hn
  intro A ε N
  let μ := crossoverArcUniformDiskShift r
  have : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverArcUniformDiskShift hr
  let G j (p : BandMatrix (1+k n) (l n+1) × ℂ) := (crossoverArcDiscardedCount (N p.1 j p.2):ℝ≥0∞)
  have hG (j : J) : Measurable (G j) :=
    (Measurable.of_discrete (f:=fun t : ℕ ↦ (crossoverArcDiscardedCount t:ℝ≥0∞))).comp
      ((measurable_crossoverArcWindowEquationCount (A j) 0 ε hD).comp
      ((continuous_crossoverArcAddGaussianShift (A j)).measurable.comp
        (((continuous_const (y:=ε)).mul continuous_snd).measurable.prodMk measurable_fst)))
  have hBound (j : J) : (∫⁻ X,∫⁻ t,G j (X,t) ∂μ ∂matrixLaw (1+k n) (l n+1))≤C := by
    rw [← lintegral_prod _ (hG j).aemeasurable,lintegral_prod_symm _ (hG j).aemeasurable]
    calc
      _ ≤ ∫⁻ _ : ℂ,C ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_norm_le_crossoverArcUniformDiskShift r] with t ht
        let a (i : Fin (l n+1)) : ℂ := -(if i∈A j then t else 0)
        have ha (i : Fin (l n+1)) : ‖a i‖≤r := by
          by_cases hi : i∈A j <;> simp [a,hi,ht,hr.le]
        have he (X : BandMatrix (1+k n) (l n+1)) :
            N X j t=crossoverArcWindowEquationCount (A j) X a ε D := by
          simpa only [Pi.zero_apply,zero_sub] using
            crossoverArcWindowEquationCount_shiftProfile (A j) X 0 ε t D
        refine (lintegral_mono fun X ↦ ?_).trans (hn j a ha)
        simpa only [G,he] using
          (Nat.cast_le.mpr (crossoverArcDiscardedCount_le_factorial (N X j t)) :
            (crossoverArcDiscardedCount (N X j t):ℝ≥0∞)≤((N X j t*(N X j t-1):ℕ):ℝ≥0∞))
      _ = C := by simp
  change (∫⁻ X,∫⁻ t : J→ℂ,∑ j,G j (X,t j) ∂Measure.pi (fun _ : J ↦ μ)
    ∂matrixLaw (1+k n) (l n+1))≤(Fintype.card J:ℝ≥0∞)*C
  have hInner (X : BandMatrix (1+k n) (l n+1)) :
      (∫⁻ t : J→ℂ,∑ j,G j (X,t j) ∂Measure.pi (fun _ : J ↦ μ))=
        ∑ j,∫⁻ t : ℂ,G j (X,t) ∂μ := by
    have hGX (j : J) : Measurable (fun t : ℂ ↦ G j (X,t)) :=
      (hG j).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_finsetSum (f:=fun j (t : J→ℂ) ↦ G j (X,t j)) _
      (fun j _ ↦ (hGX j).comp (measurable_pi_apply j))]
    exact Finset.sum_congr rfl fun j _ ↦ (measurePreserving_eval (fun _ : J ↦ μ) j).lintegral_comp (hGX j)
  simp_rw [hInner]
  rw [lintegral_finsetSum _ (fun j _ ↦ (hG j).lintegral_prod_right')]
  exact (Finset.sum_le_sum fun j _ ↦ hBound j).trans_eq (by simp [nsmul_eq_mul])

end NHBandPoisson
