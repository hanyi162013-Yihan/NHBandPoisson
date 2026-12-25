module

public import NHBandPoisson.GinibreBridgeConvolution

/-! The prefix of a pinned convolution bridge is a tilted product of independent steps. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {G : Type*} [MeasurableSpace G]

theorem measurePreserving_ginibreFinAppend (μ : Measure G) [SigmaFinite μ] (m n : ℕ) :
    MeasurePreserving (fun z : (Fin m → G) × (Fin n → G) ↦ Fin.append z.1 z.2)
      ((Measure.pi (fun _ : Fin m ↦ μ)).prod (Measure.pi (fun _ : Fin n ↦ μ)))
      (Measure.pi (fun _ : Fin (m+n) ↦ μ)) := by
  let f := fun z : (Fin m → G) × (Fin n → G) ↦ Fin.append z.1 z.2
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left j =>
      simpa only [f,Fin.append_left,Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
    | right j =>
      simpa only [f,Fin.append_right,Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  refine ⟨hf,(Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  have h : f ⁻¹' (univ.pi s) = (univ.pi fun i : Fin m ↦ s (Fin.castAdd n i)) ×ˢ
      (univ.pi fun i : Fin n ↦ s (Fin.natAdd m i)) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    rw [Fin.forall_fin_add]
    simp only [f,Fin.append_left,Fin.append_right]
  rw [h,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,Fin.prod_univ_add]

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G]

def ginibreBridgePrefix {m n : ℕ} (x : Fin (m+n) → G) : Fin m → G :=
  fun i ↦ x (Fin.castAdd n i)

omit [MeasurableSpace G] [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
private theorem ginibreBridgePrefix_append {m n : ℕ} (x : Fin m → G) (y : Fin n → G) :
    ginibreBridgePrefix (Fin.append x y)=x := by
  funext i
  exact Fin.append_left x y i

theorem lintegral_ginibreClosedBridgePrefix
    (μ : Measure G) [SigmaFinite μ] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {τ : ℝ} (hτ : 0<τ) (m n : ℕ) (g : (Fin m → G) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : Fin (m+n) → G, g (ginibreBridgePrefix z)*ginibreClosedBridgeWeight p τ z
      ∂Measure.pi (fun _ : Fin (m+n) ↦ μ)) =
        ∫⁻ x : Fin m → G, (g x*∏ i, p τ (x i))*
          p ((n+1:ℝ)*τ) (ginibreOrderedFinProduct x)⁻¹ ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  let ν := Measure.pi (fun _ : Fin m ↦ μ)
  let ω := Measure.pi (fun _ : Fin n ↦ μ)
  let f (x : Fin m → G) := g x*∏ i, p τ (x i)
  let F (z : (Fin m → G) × (Fin n → G)) :=
    f z.1*ginibreBridgeTailWeight p τ τ (ginibreOrderedFinProduct z.1) z.2
  have hf : Measurable f :=
    hg.mul (Finset.measurable_prod _ fun i _ ↦ (hMeas τ).comp (measurable_pi_apply i))
  have hF : Measurable F := (hf.comp measurable_fst).mul
    ((measurable_ginibreBridgeTailWeight (hMeas τ) (hMeas τ)).comp
      (((measurable_ginibreOrderedFinProduct m).comp measurable_fst).prodMk measurable_snd))
  have hPre : Measurable (@ginibreBridgePrefix G m n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castAdd n i)
  have hFull : Measurable (ginibreClosedBridgeWeight p τ : (Fin (m+n) → G) → ℝ≥0∞) :=
    (measurable_ginibreBridgeTailWeight (hMeas τ) (hMeas τ)).comp
      (measurable_const.prodMk measurable_id)
  let h (z : Fin (m+n) → G) := g (ginibreBridgePrefix z)*ginibreClosedBridgeWeight p τ z
  have hh : Measurable h := (hg.comp hPre).mul hFull
  change (∫⁻ z, h z ∂Measure.pi (fun _ : Fin (m+n) ↦ μ)) = _
  rw [← (measurePreserving_ginibreFinAppend μ m n).map_eq,
    lintegral_map hh (measurePreserving_ginibreFinAppend μ m n).measurable]
  calc
    _ = ∫⁻ z, F z ∂ν.prod ω := by
      apply lintegral_congr
      intro z
      simp [h,F,f,ginibreBridgePrefix_append,ginibreClosedBridgeWeight,ginibreBridgeTailWeight,
        ginibreOrderedFinProduct_append,Fin.prod_univ_add,mul_assoc]
    _ = _ := by
      rw [lintegral_prod _ hF.aemeasurable]
      apply lintegral_congr
      intro x
      have hm : Measurable (ginibreBridgeTailWeight p τ τ (ginibreOrderedFinProduct x) :
          (Fin n → G) → ℝ≥0∞) :=
        (measurable_ginibreBridgeTailWeight (hMeas τ) (hMeas τ)).comp
          (measurable_const.prodMk measurable_id)
      change (∫⁻ y, f x*ginibreBridgeTailWeight p τ τ (ginibreOrderedFinProduct x) y ∂ω) = _
      rw [lintegral_const_mul _ hm,lintegral_ginibreBridgeTailWeight μ p hMeas hSG hτ n _ hτ]
      have hTime : τ+(n:ℝ)*τ=((n:ℝ)+1)*τ := by ring
      rw [hTime]

theorem lintegral_ginibreClosedBridgePrefix_le
    (μ : Measure G) [SigmaFinite μ] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {τ : ℝ} (hτ : 0<τ) (m n : ℕ)
    (hMax : ∀ x, p ((n+1:ℝ)*τ) x≤p ((n+1:ℝ)*τ) 1)
    (g : (Fin m → G) → ℝ≥0∞) (hg : Measurable g) :
    (p (((m+n:ℕ)+1:ℝ)*τ) 1)⁻¹ *
      (∫⁻ z : Fin (m+n) → G, g (ginibreBridgePrefix z)*ginibreClosedBridgeWeight p τ z
        ∂Measure.pi (fun _ : Fin (m+n) ↦ μ)) ≤
      (p ((n+1:ℝ)*τ) 1 / p (((m+n:ℕ)+1:ℝ)*τ) 1) *
        ∫⁻ x : Fin m → G, g x*∏ i, p τ (x i) ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  rw [lintegral_ginibreClosedBridgePrefix μ p hMeas hSG hτ m n g hg]
  let f (x : Fin m → G) := g x*∏ i, p τ (x i)
  have hf : Measurable f :=
    hg.mul (Finset.measurable_prod _ fun i _ ↦ (hMeas τ).comp (measurable_pi_apply i))
  have h : (∫⁻ x, f x*p ((n+1:ℝ)*τ) (ginibreOrderedFinProduct x)⁻¹
      ∂Measure.pi (fun _ : Fin m ↦ μ)) ≤
      (∫⁻ x, f x ∂Measure.pi (fun _ : Fin m ↦ μ))*p ((n+1:ℝ)*τ) 1 := by
    rw [← lintegral_mul_const _ hf]
    apply lintegral_mono
    intro x
    exact mul_le_mul_right (hMax _) (f x)
  calc
    _ ≤ (p (((m+n:ℕ)+1:ℝ)*τ) 1)⁻¹ *
        ((∫⁻ x, f x ∂Measure.pi (fun _ : Fin m ↦ μ))*p ((n+1:ℝ)*τ) 1) := by
      gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ac_rfl

end NHBandPoisson
