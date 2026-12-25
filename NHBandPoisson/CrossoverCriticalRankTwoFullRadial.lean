module

public import NHBandPoisson.CrossoverCriticalSchurParameters
public import NHBandPoisson.CrossoverCriticalFullRadialSchur
public import NHBandPoisson.CrossoverSourceCompactJointChart

/-! For two fixed microscopic marks, the physical schedule and compact
decoder allow integration over the full radial law, with a uniform
Schur tail and a vanishing contribution outside the radial tube. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => (J[l]→G)
local notation "X[" l "]" => (GinibreHermitianComponent 2→RingIncrements (l+1))
local notation "S[" l "]" => (J[l]→M)
local notation "Ω[" l "]" => (X[l]×S[l]×Y[l])
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)

set_option maxHeartbeats 8300000 in
theorem exists_crossoverCriticalRankTwo_full_radial_schur_moment
    (p : ℕ) (l W : ℕ→ℕ) (a : ℕ→ℂ) (d : F→ℂ)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hτ : 0<τ) (hq₀ : 0≤q₀)
    (hBulk : ∀ n,δ≤1-‖a n‖^2) (hQ : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let q n := ‖a n‖^2
    let t n := ((W n:ℝ)*(2*(1-q n)/3))⁻¹
    let z n (i : F) := crossoverMicroscopicTestPoint (l n+1:ℝ) (W n:ℝ) (a n) (d i)
    ∃ (b ε r₀ : ℝ) (ζ : G→M) (X : ∀ n,Y[l n]→V[l n]) (H : ℝ≥0∞) (E : ℕ→ℝ≥0∞),
      Tendsto E atTop (𝓝 0) ∧ 0<b ∧ 0<ε ∧ 0<r₀ ∧ H≠⊤ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<b → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (x : Y[l n]),
        let s := (finRotate (l n+1)).symm
        let h := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer s h (1-h) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      let ξ n := crossoverRetainedAngularLog b (X n)
      let γ n (y : Y[l n]) i := ginibreHermitianExponential (ξ n y i)
        (isHermitian_crossoverRetainedAngularLog b (X n) y i)
      let v n (y : Y[l n]) := crossoverCompactChartLogAmplitude (t n) (W n:ℝ) (q n) (X n y) (ζ ∘ y) y
      let μ n (A : Set S[l n]) := crossoverCriticalSchurRadialSectorReference
        1 (l n) (W n) (q n) (t n) ε b (v n) A
      ∀ᶠ n in atTop, μ n univ univ≤H ∧ ∀ a₀ : Ω[l n]→G, ∀ r : ℝ,
        (∫⁻ x, (ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r x.1 x.2.1
          (ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)))^p ∂μ n univ)≤
          ENNReal.ofReal (Real.exp ((p:ℝ)*(-r/4)))*H ∧
        (∫⁻ x, (ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r x.1 x.2.1
          (ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)))^p ∂μ n (crossoverWishartRadiusBadSet r₀))≤
          ENNReal.ofReal (Real.exp ((p:ℝ)*(-r/4)))*(H*E n) := by
  intro q t z
  have hq (n : ℕ) : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by linarith only [hBulk n]⟩
  obtain ⟨hS,ht,ht₀,hWt,hTime,hScale⟩ :=
    crossoverCriticalSchur_heat_schedule l W q hδ (fun n ↦ (hq n).2) hQ hW hWide hRatio
  let S := (2*(1-q₀)/3)⁻¹
  let T := τ*S
  have hT : 0<T := mul_pos hτ hS
  let A := Matrix.diagonal d
  let R₀ := ginibreHilbertSchmidtSq A
  let R₁ := Real.sqrt (τ+1)*∑ i, ‖d i‖
  have hR₀ : 0≤R₀ := by
    rw [show R₀=ginibreHilbertSchmidtSq A from rfl,ginibreHilbertSchmidtSq_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR₁ : 0≤R₁ := mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  obtain ⟨R,hR,Htail⟩ := exists_eventually_ginibreCanonicalSchurEnergyTail_pow_le_full_radial
    1 p hδ hδ' hτ hT hq₀ hR₀ hR₁ l W q t hL hW hWide hRatio ht ht₀ hTime hWt hScale hq hQ
  have hqMax : 0≤1-δ := sub_nonneg.mpr hδ'
  have hqMax' : 1-δ<1 := sub_lt_self _ hδ
  obtain ⟨P,e,m,C,ζ,X,_,he,he₁,hm₀,hm,hC,hζ,hHerm,hζBound,_,hLog,_,hX,hSize,hTr,_,hMem,_⟩ :=
    exists_crossoverSourceCompact_jointChart 2 (by decide) hT hqMax hqMax' hR
      (sMax:=Real.pi/3) (by positivity) (δMax:=1) zero_lt_one l t q ht ht₀ hTime hq
  have hζ' (u : G) : ‖ζ u‖≤Real.pi/((2:ℝ)+1) := by
    convert hζBound u using 2 <;> norm_num
  obtain ⟨r₀,ε,b,hr₀,hε,hb,hbe,H,hH,E,hE,Hbound⟩ :=
    Htail hm₀.le hm hC he ζ hζ hHerm (fun u ↦ by simpa only [Nat.cast_ofNat,Nat.reduceAdd] using hζ' u)
      hLog X hX hSize hTr hMem
  refine ⟨b,ε,r₀,ζ,X,H,E,hE,hb,hε,hr₀,hH,hζ,hX,fun u hu ↦ hLog u (hu.trans_le hbe),hTr,?_⟩
  have hMarks := crossoverCriticalSchur_marked_diagonal d l W a hδ hr₀ hBulk hW hWide hRatio
  filter_upwards [Hbound ε b hε le_rfl hb le_rfl,hMarks] with n hn hz
  obtain ⟨hMass,hMoment⟩ := hn
  obtain ⟨hz₁,hρ,hρr,hOff,hρR,hσ,hDiag⟩ := hz
  exact ⟨hMass,fun a₀ r ↦ hMoment (a n) (hBulk n) (z n) hz₁ _ hρ hρr hOff hρR A _ hσ le_rfl hDiag a₀ r⟩

end NHBandPoisson
