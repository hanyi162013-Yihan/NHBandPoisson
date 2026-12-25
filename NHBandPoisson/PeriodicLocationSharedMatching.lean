module

public import NHBandPoisson.PeriodicLocationSpectralLabels
public import NHBandPoisson.PhysicalLocationWholePointMatching
public import NHBandPoisson.PoissonRadialDistinctness

/-! Separation of the Poisson spectral labels forces all four
eigenline measurements to match the same point for each eigenvalue. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem exists_pos_separation_of_finite_injective {I : Type*} [Fintype I] (f : I→ℂ)
    (hf : Injective f) : ∃ d>0,∀ i j,i≠j → d≤dist (f i) (f j) := by
  classical
  let T := (Finset.univ : Finset (I×I)).filter (fun p ↦ p.1≠p.2)
  let c (p : I×I) := dist (f p.1) (f p.2)
  have hPos (p : I×I) (hp : p∈T) : 0<c p :=
    dist_pos.mpr (hf.ne (Finset.mem_filter.mp hp).2)
  obtain ⟨d,hd,hBound⟩ := exists_pos_le_all_finset_of_positive T c hPos
  exact ⟨d,hd,fun i j hij ↦ hBound (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)⟩

theorem MarkedPoissonSample.injective_annularLocationPointSpectrum_of_distinct_norms
    (k : ℕ) (x : State) (B : Set ℂ)
    (hNorm : Injective (fun i : ℕ×ℕ ↦ ‖((x i.1).2 i.2).1.val‖)) :
    Injective (fun i : SpectralWindowLabels (annularLocationPoints k x) B ↦ (spectralWindowPoint i).1) := by
  intro i j h
  apply Subtype.ext
  rcases i with ⟨⟨m,i⟩,hi⟩
  rcases j with ⟨⟨n,j⟩,hj⟩
  have he : (m.val,i.val)=(n.val,j.val) := hNorm (congrArg norm h)
  have hm : m=n := Fin.ext (congrArg Prod.fst he)
  subst n
  have hj' : i=j := Fin.ext (congrArg Prod.snd he)
  subst j
  rfl

def MarkedWindowMatchesTogetherWithin {W L : ℕ} (r : ℝ) (k : ℕ) (B : Set ℂ)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) (x : MarkedPoissonSample.State) : Prop :=
  ∃ e : RightSpectralWindowLabels s z A B≃
      SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B,
    ∃ f : ∀ (maximizer b : Bool),RightSpectralWindowLabels s z A B≃
        SpectralWindowLabels (periodicLocationPoints maximizer b s z A) B,
      ∀ i maximizer b,
        (spectralWindowPoint i).1=(spectralWindowPoint (f maximizer b i)).1 ∧
          dist (spectralWindowPoint (f maximizer b i)) (spectralWindowPoint (e i))≤r

theorem markedWindowMatchesTogetherWithin_of_spectral_separation {W L : ℕ} {r d : ℝ}
    (hrd : 2*r<d) (k : ℕ) (B : Set ℂ) (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (x : MarkedPoissonSample.State)
    (hSep : ∀ (i j : SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B), i≠j →
      d≤dist (spectralWindowPoint i).1 (spectralWindowPoint j).1)
    (hMatch : ∀ maximizer b,MarkedWindowMatchesWithin r k B maximizer b s z A x) :
    MarkedWindowMatchesTogetherWithin r k B s z A x := by
  have hF (maximizer b : Bool) := exists_equiv_periodicLocationSpectralWindowLabels maximizer b s z A B
  choose f hf using hF
  unfold MarkedWindowMatchesWithin at hMatch
  choose M hM using hMatch
  let E := M false false
  refine ⟨E,f,fun i maximizer b ↦ ⟨hf maximizer b i,?_⟩⟩
  let j := f maximizer b i
  let a := (spectralWindowPoint i).1
  let c := (spectralWindowPoint (E i)).1
  let t := (spectralWindowPoint (M maximizer b j)).1
  have hRef : dist a c≤r := (le_max_left _ _).trans (hM false false i)
  have hNearby : dist a t≤r := by
    have h := (le_max_left (dist (spectralWindowPoint j).1 t) _).trans (hM maximizer b j)
    change dist (spectralWindowPoint i).1 t≤r
    rw [hf maximizer b i]
    exact h
  have hEq : E i=M maximizer b j := by
    by_contra h
    have hMin := hSep _ _ h
    change d≤dist c t at hMin
    have hd := dist_triangle_left c t a
    linarith only [hMin,hd,hRef,hNearby,hrd]
  rw [hEq]
  exact hM maximizer b j

theorem MarkedWindowMatchesTogetherWithin.mono {W L : ℕ} {r R : ℝ} (h : r≤R)
    {k : ℕ} {B : Set ℂ} {s : ℝ} {z : ℂ} {A : BandMatrix W L} {x : MarkedPoissonSample.State}
    (hMatch : MarkedWindowMatchesTogetherWithin r k B s z A x) :
    MarkedWindowMatchesTogetherWithin R k B s z A x := by
  obtain ⟨e,f,hf⟩ := hMatch
  exact ⟨e,f,fun i a b ↦ ⟨(hf i a b).1,(hf i a b).2.trans h⟩⟩

def BulkPeriodicWholeLocationSharedMatching : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : ℕ→Set ℂ,(∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
        ∀ k : ℕ→ℕ,(∀ i,B i⊆ball (0:ℂ) (k i)) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          ∃ P : Measure (WholeLocationCouplingSpace W L),
            P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law ∧
              (∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n)) ∧
              ∀ᵐ p ∂P,Tendsto (fun n ↦ periodicLocationPair (s n) (z n) (p.2 n))
                atTop (𝓝 (markedPoissonLocationPair p.1.1)) ∧
                ∀ i : ℕ,∀ r>0,∀ᶠ n in atTop,
                  MarkedWindowMatchesTogetherWithin r (k i) (B i) (s n) (z n) (p.2 n) p.1.1

theorem bulkPeriodicWholeLocationSharedMatching_of_pointMatching
    (hCoupling : BulkPeriodicWholeLocationPointMatching) : BulkPeriodicWholeLocationSharedMatching := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb k hK s
  obtain ⟨P,hTarget,hMatrix,hAlmost⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz B hB hBb k hK
  refine ⟨P,hTarget,hMatrix,?_⟩
  have hProj : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hNorm := ae_of_ae_map hProj.aemeasurable
    (hTarget.symm ▸ MarkedPoissonSample.ae_distinct_label_norms)
  filter_upwards [hAlmost,hNorm] with p hp hn
  refine ⟨hp.1,fun i R hR ↦ ?_⟩
  have hInject := MarkedPoissonSample.injective_annularLocationPointSpectrum_of_distinct_norms
    (k i) p.1.1 (B i) hn
  obtain ⟨d,hd,hDis⟩ := exists_pos_separation_of_finite_injective _ hInject
  let r := min R (d/3)
  have hr : 0<r := lt_min hR (by positivity)
  have hrd : 2*r<d := by
    have h := min_le_right R (d/3)
    linarith only [h,hd]
  filter_upwards [hp.2 i r hr] with n hM
  exact (markedWindowMatchesTogetherWithin_of_spectral_separation hrd (k i) (B i) (s n) (z n)
    (p.2 n) p.1.1 hDis hM).mono (min_le_left _ _)

end NHBandPoisson
