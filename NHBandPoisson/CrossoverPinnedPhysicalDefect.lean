module

public import NHBandPoisson.CrossoverRankOnePhysicalRadialIdentity
public import NHBandPoisson.CrossoverRankOneAdmissibleWindings
public import NHBandPoisson.CrossoverPinnedRankOneDefectLimit

/-! The normalized defect estimate applies to the physical
rank-one determinant after the exact regular radial integration. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => (Fin 1 × Fin 1)
local notation "A" => ((X × Fin l) ⊕ X)
local notation "I" => (J × X)
local notation "S" => (I ⊕ I)
local notation "prev" => Equiv.symm (finRotate (l+1))

structure CrossoverRankOnePhysicalRadialChart (b y : J → ℝ) where
  siteComplement : Matrix A (X × Fin l) ℂ
  leftBorder : Matrix S (Fin 2) ℂ
  rightBorder : Matrix (Fin 2) S ℂ
  siteCompletion : Matrix.fromCols siteComplement (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
    ginibreCycleNormalColumns l) ∈ Matrix.unitaryGroup A ℂ
  leftGram : leftBorderᴴ*leftBorder=1
  rightGram : rightBorder*rightBorderᴴ=1
  mixedRadialIdentity : ∀ (D : Finset J) (n : ℕ) (a : ℂ),
    (∀ i ∈ crossoverRegularScalarEdges D, crossoverRankOneRadialMoment n 0 (n+1:ℝ)
      ((‖a‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor (y (prev i)) (y i)) ≠ 0) →
    crossoverRankOnePhysicalMixedRadialAbsolute D n a b y siteComplement =
      ENNReal.ofReal (((l+1:ℕ):ℝ)^2*crossoverRankOnePhysicalJacobian b) *
        crossoverRankOneMixedAngularDensity D n a b y leftBorder rightBorder

def crossoverRankOnePhysicalRadialChart (b y : J → ℝ) (m : ℤ)
    (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) : CrossoverRankOnePhysicalRadialChart b y :=
  Classical.choice <| by
    obtain ⟨Q₀,P,Q,hQ₀,hP,hQ,h⟩ := exists_crossoverRankOnePhysicalMixedRadialAbsolute_eq b y m hy
    exact ⟨⟨Q₀,P,Q,hQ₀,hP,hQ,h⟩⟩

def crossoverPinnedPhysicalRadialChart (m : ℤ) (z : Fin l → ℝ × ℝ) :
    CrossoverRankOnePhysicalRadialChart
      (Prod.fst ∘ crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) z)
      (Prod.snd ∘ crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) z) :=
  crossoverRankOnePhysicalRadialChart _ _ m (sum_crossoverPinnedScalarPair_snd _ _)

def crossoverPinnedPhysicalRankOneDefectDensity (m : ℤ) (ε : ℝ) (D : Finset J)
    (n : ℕ) (a : ℂ) : (Fin l → ℝ × ℝ) → ℝ≥0∞ :=
  let s := 2*Real.pi*(m:ℝ)
  (crossoverPinnedRankOneDefectSet s ε D).indicator fun z ↦
    let b := Prod.fst ∘ crossoverPinnedScalarPair s z
    let y := Prod.snd ∘ crossoverPinnedScalarPair s z
    let Q₀ := (crossoverPinnedPhysicalRadialChart m z).siteComplement
    ENNReal.ofReal (Real.exp (-(n+1:ℝ)*∑ i, crossoverScalarFrameStepEnergy (‖a‖^2) (b (prev i)) (b i))) *
      crossoverRankOnePhysicalMixedRadialAbsolute (insert (Fin.last l) D) n a b y Q₀

def crossoverPinnedPhysicalRankOneDefectMass (m : ℤ) (ε : ℝ) (D : Finset J)
    (n : ℕ) (a : ℂ) : ℝ :=
  let W := (n+1:ℝ)
  let q := ‖a‖^2
  let Δ := ‖(ginibreTangentFourierDeterminant l q:ℂ)‖
  let Z := ∫⁻ y : Fin l → ℝ, ginibreScalarTangentFreeWeight q W y
  let G := crossoverRadialGammaConstant n W q
  (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D n a z).toReal/
    (Δ*G^(l+1)*Z.toReal^2)

theorem exists_crossoverPinnedPhysicalRankOneDefectDensity_eq {q₀ : ℝ} (hq₀ : 0≤q₀) (hq₁ : q₀<1) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∃ N : ℕ, ∀ n≥N, ∀ {l : ℕ} (a : ℂ), ‖a‖^2≤q₀ →
      ∀ ε≤ε₀, ∀ (D : Finset (Fin (l+1))) (m : ℤ) (z : Fin l → ℝ × ℝ),
      let s := 2*Real.pi*(m:ℝ)
      crossoverPinnedPhysicalRankOneDefectDensity m ε D n a z =
        ENNReal.ofReal (((l+1:ℕ):ℝ)^2)*crossoverPinnedRankOneDefectDensity s ε D n a
          (fun z ↦ (crossoverPinnedPhysicalRadialChart m z).leftBorder)
          (fun z ↦ (crossoverPinnedPhysicalRadialChart m z).rightBorder)
          (fun z ↦ crossoverRankOnePhysicalJacobian (Prod.fst ∘ crossoverPinnedScalarPair s z)) z := by
  obtain ⟨η,r,C,hη,hr,hr',hC,N,H⟩ := exists_crossoverRankOneRadialMoments_regular hq₀ hq₁
  refine ⟨η/2,half_pos hη,N,?_⟩
  intro n hn l a ha ε hε D m z s
  let L : ℝ := ((l+1:ℕ):ℝ)
  let E := insert (Fin.last l) D
  let b (z : Fin l → ℝ × ℝ) := Prod.fst ∘ crossoverPinnedScalarPair s z
  let y (z : Fin l → ℝ × ℝ) := Prod.snd ∘ crossoverPinnedScalarPair s z
  let P (z : Fin l → ℝ × ℝ) := (crossoverPinnedPhysicalRadialChart m z).leftBorder
  let Q (z : Fin l → ℝ × ℝ) := (crossoverPinnedPhysicalRadialChart m z).rightBorder
  let Q₀ (z : Fin l → ℝ × ℝ) := (crossoverPinnedPhysicalRadialChart m z).siteComplement
  let f (z : Fin l → ℝ × ℝ) := crossoverRankOnePhysicalJacobian (b z)
  let U := crossoverPinnedRankOneDefectDensity s ε D n a P Q f
  change crossoverPinnedPhysicalRankOneDefectDensity m ε D n a z = ENNReal.ofReal (L^2)*U z
  by_cases hz : z ∈ crossoverPinnedRankOneDefectSet s ε D
  · let p := (finRotate (l+1)).symm
    have hReg (i : Fin (l+1)) (hi : i ∈ crossoverRegularScalarEdges E) :
        |y z (p i)|+|y z i|≤η := by
      have hi' := (Finset.mem_filter.mp hi).2
      have h₀ := (hz.1 _ (fun h ↦ hi'.1 (Finset.mem_insert_of_mem h))).2
      have h₁ := (hz.1 _ (fun h ↦ hi'.2 (Finset.mem_insert_of_mem h))).2
      change |y z (p i)|≤ε at h₀
      change |y z i|≤ε at h₁
      linarith only [h₀,h₁,hε]
    have h := (crossoverPinnedPhysicalRadialChart m z).mixedRadialIdentity E n a
      (fun i hi ↦ (H n hn (sq_nonneg ‖a‖) ha (hReg i hi)).2.1)
    unfold crossoverPinnedPhysicalRankOneDefectDensity U crossoverPinnedRankOneDefectDensity
    rw [indicator_of_mem hz,indicator_of_mem hz]
    change ENNReal.ofReal (Real.exp (-(n+1:ℝ)*∑ i, crossoverScalarFrameStepEnergy (‖a‖^2)
      (b z (p i)) (b z i))) * crossoverRankOnePhysicalMixedRadialAbsolute E n a (b z) (y z) (Q₀ z) =
      ENNReal.ofReal (L^2)*crossoverRankOneDefectDensity E n a (b z) (y z) (P z) (Q z) (f z)
    change crossoverRankOnePhysicalMixedRadialAbsolute E n a (b z) (y z) (Q₀ z) =
      ENNReal.ofReal (L^2*f z)*crossoverRankOneMixedAngularDensity E n a (b z) (y z) (P z) (Q z) at h
    rw [h,crossoverRankOneDefectDensity,ENNReal.ofReal_mul (sq_nonneg L),
      ENNReal.ofReal_mul (crossoverRankOnePhysicalJacobian_nonneg (b z))]
    change _ * (ENNReal.ofReal (L^2) * ENNReal.ofReal (f z) * _) =
      ENNReal.ofReal (L^2) * (ENNReal.ofReal (f z)*_ * _)
    simp only [mul_assoc]
    rw [mul_left_comm _ (ENNReal.ofReal (L^2)),mul_left_comm _ (ENNReal.ofReal (f z))]
  · unfold crossoverPinnedPhysicalRankOneDefectDensity U crossoverPinnedRankOneDefectDensity
    rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]

theorem exists_crossoverPinnedPhysicalRankOneDefectMass_eq {q₀ : ℝ} (hq₀ : 0≤q₀) (hq₁ : q₀<1) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∃ N : ℕ, ∀ n≥N, ∀ {l : ℕ} (a : ℂ), ‖a‖^2≤q₀ →
      ∀ ε≤ε₀, ∀ (D : Finset (Fin (l+1))) (m : ℤ),
      let s := 2*Real.pi*(m:ℝ)
      crossoverPinnedPhysicalRankOneDefectMass m ε D n a =
        crossoverPinnedRankOneNormalizedDefectMass s ε D n a
          (fun z ↦ (crossoverPinnedPhysicalRadialChart m z).leftBorder)
          (fun z ↦ (crossoverPinnedPhysicalRadialChart m z).rightBorder)
          (fun z ↦ crossoverRankOnePhysicalJacobian (Prod.fst ∘ crossoverPinnedScalarPair s z)) := by
  obtain ⟨ε₀,hε₀,N,H⟩ := exists_crossoverPinnedPhysicalRankOneDefectDensity_eq hq₀ hq₁
  refine ⟨ε₀,hε₀,N,?_⟩
  intro n hn l a ha ε hε D m s
  have hDensity := H n hn a ha ε hε D m
  unfold crossoverPinnedPhysicalRankOneDefectMass crossoverPinnedRankOneNormalizedDefectMass
  simp only [hDensity,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

theorem exists_crossoverPinnedPhysicalRankOneDefectDensity_ne_top
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∃ N : ℕ, ∀ n≥N, ∀ {l : ℕ}, 3≤l+1 →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ ε ∈ Ioc 0 ε₀, ∀ (D : Finset (Fin (l+1))) (m : ℤ),
        (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D n a z)≠⊤ := by
  obtain ⟨ε₁,C,_,_,c,α,_,hε₁,_,_,_,_,hc,_,hα,_,N₁,H₁⟩ :=
    exists_crossoverPinnedRankOneNormalizedDefectMass_bounded hδ hδ₁
  obtain ⟨ε₂,hε₂,N₂,H₂⟩ := exists_crossoverPinnedPhysicalRankOneDefectDensity_eq
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  have hW : Tendsto (fun n : ℕ ↦ (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n+1:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hW
  have hMin : 0<min (δ/9) c := lt_min (by positivity) hc
  have hTail : ∀ᶠ n : ℕ in atTop, C≤α*(n+1:ℝ) ∧ 4*C≤Real.sqrt (n+1:ℝ) ∧
      2≤min (δ/9) c*Real.sqrt (n+1:ℝ) := by
    filter_upwards [hW.eventually_ge_atTop (C/α),hs.eventually_ge_atTop (4*C),
      hs.eventually_ge_atTop (2/min (δ/9) c)] with n h₀ h₁ h₂
    exact ⟨(div_le_iff₀ hα).mp h₀ |>.trans_eq (mul_comm _ _),h₁,
      (div_le_iff₀ hMin).mp h₂ |>.trans_eq (mul_comm _ _)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hTail
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,max (max N₁ N₂) N,?_⟩
  intro n hn l hL a ha ε hε D m
  have hN₁ := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hN₂ := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  obtain ⟨h₀,h₁,h₂⟩ := hN n ((le_max_right _ _).trans hn)
  have hEq := H₂ n hN₂ a (show ‖a‖^2≤1-δ by linarith only [ha]) ε
    (hε.2.trans (min_le_right _ _)) D m
  simp only [hEq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  exact (H₁ n hN₁ hL a ha ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ D _
    (fun z ↦ (crossoverPinnedPhysicalRadialChart m z).leftBorder)
    (fun z ↦ (crossoverPinnedPhysicalRadialChart m z).rightBorder)
    (fun z ↦ crossoverRankOnePhysicalJacobian (Prod.fst ∘ crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) z))
    (fun z ↦ (crossoverPinnedPhysicalRadialChart m z).leftGram)
    (fun z ↦ (crossoverPinnedPhysicalRadialChart m z).rightGram)
    (fun z ↦ crossoverRankOnePhysicalReciprocalMean_le _ (sum_crossoverPinnedScalarPair_fst _ _))
    h₀ h₁ h₂).2

theorem exists_crossoverPinnedPhysicalRankOneDefectMass_tendsto_zero_along_width
    {δ A₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A₀)
    (l k : ℕ → ℕ) (a : ℕ → ℂ) (hk : Tendsto k atTop atTop)
    (hl : ∀ᶠ n in atTop, 3≤l n+1)
    (hAspect : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤A₀*(k n+1:ℝ))
    (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      Tendsto (fun n ↦ ∑ m ∈ crossoverRankOneAdmissibleWindings (l n+1),
        ∑ D ∈ (Finset.univ : Finset (Fin (l n+1))).powerset.erase ∅,
          crossoverPinnedPhysicalRankOneDefectMass m ε D (k n) (a n)) atTop (𝓝 0) := by
  let m (n : ℕ) := crossoverRankOneAdmissibleWindings (l n+1)
  have hWinding : ∀ᶠ n in atTop, ((m n).card:ℝ)≤(3*A₀)*(k n+1:ℝ) := by
    filter_upwards [hAspect] with n hn
    simp only [m,card_crossoverRankOneAdmissibleWindings,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      Nat.cast_ofNat]
    have hL : (1:ℝ) ≤ ((l n:ℝ)+1) := le_add_of_nonneg_left (Nat.cast_nonneg _)
    push_cast at hn
    nlinarith only [hL,hn]
  obtain ⟨ε₁,hε₁,H₁⟩ := exists_crossoverPinnedRankOneDefectMass_tendsto_zero_along_width hδ hδ₁ hA l k a m
    hk hl hAspect hBulk hWinding
  obtain ⟨ε₂,hε₂,N,H₂⟩ := exists_crossoverPinnedPhysicalRankOneDefectMass_eq
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro ε hε
  have hlim := H₁ ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
    (fun _ m z ↦ (crossoverPinnedPhysicalRadialChart m z).leftBorder)
    (fun _ m z ↦ (crossoverPinnedPhysicalRadialChart m z).rightBorder)
    (fun _ m z ↦ crossoverRankOnePhysicalJacobian (Prod.fst ∘ crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) z))
    (fun _ m z ↦ (crossoverPinnedPhysicalRadialChart m z).leftGram)
    (fun _ m z ↦ (crossoverPinnedPhysicalRadialChart m z).rightGram)
    (fun _ m z ↦ crossoverRankOnePhysicalReciprocalMean_le _ (sum_crossoverPinnedScalarPair_fst _ _))
  refine Tendsto.congr' ?_ hlim
  filter_upwards [(tendsto_atTop.1 hk) N,hBulk] with n hn ha
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun D _ ↦ ?_
  exact (H₂ (k n) hn (a n) (by linarith only [ha]) ε (hε.2.trans (min_le_right _ _)) D j).symm

theorem exists_crossoverPinnedPhysicalRankOneDefectMass_tendsto_zero
    {δ A₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A₀)
    (l : ℕ → ℕ) (a : ℕ → ℂ)
    (hl : ∀ᶠ n in atTop, 3≤l n+1)
    (hAspect : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤A₀*(n+1:ℝ))
    (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      Tendsto (fun n ↦ ∑ m ∈ crossoverRankOneAdmissibleWindings (l n+1),
        ∑ D ∈ (Finset.univ : Finset (Fin (l n+1))).powerset.erase ∅,
          crossoverPinnedPhysicalRankOneDefectMass m ε D n (a n)) atTop (𝓝 0) := by
  exact exists_crossoverPinnedPhysicalRankOneDefectMass_tendsto_zero_along_width hδ hδ₁ hA l id a
    tendsto_id hl hAspect hBulk

end NHBandPoisson
