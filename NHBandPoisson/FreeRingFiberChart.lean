module

public import NHBandPoisson.RingKacRiceDensity
public import NHBandPoisson.LogMassIntensity

/-! The separated block chart restricts to the ordinary free fiber at
every spectral parameter and preserves its product volume. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace NHBandPoisson

noncomputable def freeRingFiberChart (n k : ℕ) :
    PinnedFreeCoordinates ((0,0) : Site (n+1) (k+1)) → FreeBlockChart n k :=
  fun y ↦ (spectralFreeBlockChart n k ((pinnedSpectralCoordinate (0,0)).symm (0,y))).2

theorem measurable_freeRingFiberChart (n k : ℕ) : Measurable (freeRingFiberChart n k) :=
  ((spectralFreeBlockChart n k).measurable.comp
    ((pinnedSpectralCoordinate (0,0)).symm.measurable.comp (measurable_const.prodMk measurable_id))).snd

private theorem spectralFreeBlockChart_update (n k : ℕ)
    (x : BandVector (n+1) (k+1)) (z : ℂ) :
    (spectralFreeBlockChart n k (Function.update x (0,0) z)).2=(spectralFreeBlockChart n k x).2 := by
  apply Prod.ext
  · funext j
    change Function.update x (0,0) z (0,(0 : Fin (n+1)).succAbove j)=
      x (0,(0 : Fin (n+1)).succAbove j)
    apply Function.update_of_ne
    intro h
    exact Fin.succAbove_ne (0 : Fin (n+1)) j (congrArg Prod.snd h)
  · funext j r
    change Function.update x (0,0) z ((0 : Fin (k+1)).succAbove j,r)=
      x ((0 : Fin (k+1)).succAbove j,r)
    apply Function.update_of_ne
    intro h
    exact Fin.succAbove_ne (0 : Fin (k+1)) j (congrArg Prod.fst h)

theorem spectralFreeBlockChart_symm_pinnedSpectralCoordinate (n k : ℕ) (z : ℂ)
    (y : PinnedFreeCoordinates ((0,0) : Site (n+1) (k+1))) :
    spectralFreeBlockChart n k ((pinnedSpectralCoordinate (0,0)).symm (z,y))=
      (z,freeRingFiberChart n k y) := by
  apply Prod.ext
  · rw [spectralFreeBlockChart_fst,pinnedSpectralCoordinate_symm_pin]
  · rw [pinnedSpectralCoordinate_symm_eq_update,spectralFreeBlockChart_update]
    rfl

theorem measurePreserving_freeRingFiberChart (n k : ℕ) :
    MeasurePreserving (freeRingFiberChart n k) volume volume := by
  let i : Site (n+1) (k+1) := (0,0)
  let X := PinnedFreeCoordinates i
  let Y := FreeBlockChart n k
  let f := freeRingFiberChart n k
  let μ : Measure ℂ := volume
  let ν : Measure X := volume
  let ρ : Measure Y := volume
  have h := (measurePreserving_spectralFreeBlockChart n k).comp
    ((measurePreserving_pinnedSpectralCoordinate i).symm (pinnedSpectralCoordinate i))
  have hf : Measurable f := measurable_freeRingFiberChart n k
  have he : (fun p : ℂ × X ↦ spectralFreeBlockChart n k ((pinnedSpectralCoordinate i).symm p))=
      Prod.map id f := funext fun p ↦ spectralFreeBlockChart_symm_pinnedSpectralCoordinate n k p.1 p.2
  have hprod : μ.prod (ν.map f)=μ.prod ρ := by
    have H : (μ.prod ν).map (Prod.map id f)=μ.prod ρ := he ▸ h.map_eq
    rwa [← Measure.map_prod_map μ ν measurable_id hf,Measure.map_id] at H
  refine ⟨hf,?_⟩
  ext A hA
  let B := ball (0:ℂ) 1
  have hB₀ : μ B≠0 := measure_ball_pos μ _ zero_lt_one |>.ne'
  have hBTop : μ B≠⊤ := measure_ball_lt_top.ne
  have hp := congrArg (fun m : Measure (ℂ × Y) ↦ m (B ×ˢ A)) hprod
  simpa only [Measure.prod_prod,ENNReal.mul_right_inj hB₀ hBTop] using hp

theorem ae_mem_pinnedFreeDomain_volume {W ℓ : ℕ} (i : Site W ℓ) :
    ∀ᵐ y ∂(volume : Measure (PinnedFreeCoordinates i)),y∈pinnedFreeDomain i := by
  change ∀ᵐ y ∂(volume : Measure (PinnedFreeCoordinates i)),
    ∀ j, ringFiberVector i y j≠0
  rw [ae_all_iff]
  intro j
  by_cases h : j=i
  · subst j
    exact ae_of_all _ fun _ ↦ by simp [ringFiberVector]
  · have hv (y : PinnedFreeCoordinates i) : ringFiberVector i y j=y ⟨j,h⟩ := by
      unfold ringFiberVector
      rw [show pinnedVector i ((pinnedSpectralCoordinate i).symm (0,y)) j=
          (pinnedSpectralCoordinate i).symm (0,y) j by simp [pinnedVector,h]]
      exact pinnedSpectralCoordinate_symm_offPin i 0 y ⟨j,h⟩
    simp_rw [hv]
    rw [volume_pi]
    have hz : ∀ᵐ z : ℂ ∂volume,z≠0 := by rw [ae_iff]; simp
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : {j : Site W ℓ // j≠i} ↦ (volume : Measure ℂ)) ⟨j,h⟩).ae hz

end NHBandPoisson
