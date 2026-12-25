module

public import NHBandPoisson.BandPairConstraintChart
public import NHBandPoisson.ResidualJacobian

/-! Holomorphicity of the solved two-line chart on its full-rank domain. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

abbrev BandPairChartCoordinates (q : BandPairPivots G W) :=
  (BandVector W ℓ × BandVector W ℓ) × BandPairFreeRows q

def bandPinnedPairVector (i : Site W ℓ) (p : BandVector W ℓ × BandVector W ℓ) :
    BandVector W ℓ × BandVector W ℓ :=
  (pinnedVector i p.1,pinnedVector i p.2)

noncomputable def bandPinnedPairChartRows (q : BandPairPivots G W) (i : Site W ℓ)
    (x : BandPairChartCoordinates q) : BandPairRows G W :=
  bandPairChartRows q (pinnedVector i x.1.1) (pinnedVector i x.1.2) (x.1.1 i) (x.1.2 i) x.2

theorem continuous_bandPinnedPairVector (i : Site W ℓ) :
    Continuous (bandPinnedPairVector i) :=
  ((continuous_pinnedVector i).comp continuous_fst).prodMk ((continuous_pinnedVector i).comp continuous_snd)

private theorem differentiable_pinnedVector_position (i j : Site W ℓ) :
    Differentiable ℂ (fun x : BandVector W ℓ ↦ pinnedVector i x j) := by
  by_cases h : j=i
  · simpa only [pinnedVector,ite_eq_left h] using
      (differentiable_const (c := (1:ℂ)) : Differentiable ℂ (fun _ : BandVector W ℓ ↦ (1:ℂ)))
  · simpa only [pinnedVector,ite_eq_right h] using
      (differentiable_apply j : Differentiable ℂ (fun x : BandVector W ℓ ↦ x j))

set_option maxHeartbeats 1100000 in
theorem differentiableAt_bandPinnedPairChartRows (q : BandPairPivots G W) (i : Site W ℓ)
    (x : BandPairChartCoordinates q) (hx : bandPinnedPairVector i x.1∈bandPairChartDomain q) :
    DifferentiableAt ℂ (bandPinnedPairChartRows q i) x := by
  let X := BandPairChartCoordinates q
  apply differentiableAt_pi.mpr
  intro r
  apply differentiableAt_pi.mpr
  intro c
  let J := BandPairActive G r
  let v (y : X) (j : J) := pinnedVector i y.1.1 j.val
  let w (y : X) (j : J) := pinnedVector i y.1.2 j.val
  let b (y : X) (j : J) := bandPairZeroFill q y.2 r j
  let p := bandPairDiagonalLabel G r
  let d (y : X) := twoRowPivotDet (v y) (w y) p (q r)
  have hv (j : J) : DifferentiableAt ℂ (fun y : X ↦ v y j) x :=
    ((differentiable_pinnedVector_position i j.val).comp
      (differentiable_fst.comp differentiable_fst)).differentiableAt
  have hw (j : J) : DifferentiableAt ℂ (fun y : X ↦ w y j) x :=
    ((differentiable_pinnedVector_position i j.val).comp
      (differentiable_snd.comp differentiable_fst)).differentiableAt
  have hb (j : J) : DifferentiableAt ℂ (fun y : X ↦ b y j) x := by
    by_cases h : j≠bandPairDiagonalLabel G r ∧ j≠q r
    · simp only [b,bandPairZeroFill,dite_eq_left h]
      have h₁ : Differentiable ℂ (fun y : BandPairChartCoordinates q ↦ y.2) := differentiable_snd
      have h₂ : Differentiable ℂ (fun a : BandPairFreeRows q ↦ a r) := differentiable_apply r
      let j' : BandPairFreeLabel q r := ⟨j,h⟩
      have h₃ : Differentiable ℂ (fun a : BandPairFreeLabel q r → ℂ ↦ a j') := differentiable_apply j' 
      exact (h₃.comp (h₂.comp h₁)).differentiableAt
    · simp only [b,bandPairZeroFill,dite_eq_right h]
      fun_prop
  have hd : DifferentiableAt ℂ d x :=
    ((hv p).mul (hw (q r))).sub ((hv (q r)).mul (hw p))
  have hd₀ : d x≠0 := hx r
  let s (y : X) := y.1.1 i*pinnedVector i y.1.1 r - gaussianRowAction (v y) (b y)
  let t (y : X) := y.1.2 i*pinnedVector i y.1.2 r - gaussianRowAction (w y) (b y)
  have hz₁ : DifferentiableAt ℂ (fun y : X ↦ y.1.1 i) x := by fun_prop
  have hz₂ : DifferentiableAt ℂ (fun y : X ↦ y.1.2 i) x := by fun_prop
  have hs : DifferentiableAt ℂ s x := by
    apply DifferentiableAt.sub
    · exact hz₁.mul (hv p)
    · unfold gaussianRowAction
      exact DifferentiableAt.fun_sum (fun j _ ↦ (hv j).mul (hb j))
  have ht : DifferentiableAt ℂ t x := by
    apply DifferentiableAt.sub
    · exact hz₂.mul (hw p)
    · unfold gaussianRowAction
      exact DifferentiableAt.fun_sum (fun j _ ↦ (hw j).mul (hb j))
  let F (y : X) := (s y*w y (q r)-t y*v y (q r))/d y
  let G (y : X) := (v y p*t y-w y p*s y)/d y
  have hN₁ : DifferentiableAt ℂ (fun y : X ↦ s y*w y (q r)-t y*v y (q r)) x :=
    (hs.mul (hw (q r))).sub (ht.mul (hv (q r)))
  have hN₂ : DifferentiableAt ℂ (fun y : X ↦ v y p*t y-w y p*s y) x :=
    ((hv p).mul ht).sub ((hw p).mul hs)
  have hF : DifferentiableAt ℂ F x := by
    simp only [F,div_eq_mul_inv]
    exact hN₁.mul (hd.inv hd₀)
  have hG : DifferentiableAt ℂ G x := by
    simp only [G,div_eq_mul_inv]
    exact hN₂.mul (hd.inv hd₀)
  change DifferentiableAt ℂ (fun y : X ↦ b y c+(Pi.single p (F y) : J → ℂ) c+
    (Pi.single (q r) (G y) : J → ℂ) c) x
  have hSingle (k : J) {H : X → ℂ} (hH : DifferentiableAt ℂ H x) :
      DifferentiableAt ℂ (fun y : X ↦ (Pi.single k (H y) : J → ℂ) c) x := by
    by_cases h : c=k
    · subst c
      simpa only [Pi.single_eq_same] using hH
    · simp only [Pi.single_eq_of_ne h]
      fun_prop
  exact ((hb c).add (hSingle p hF)).add (hSingle (q r) hG)

end NHBandPoisson
