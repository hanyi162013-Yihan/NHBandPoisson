module

public import NHBandPoisson.OpenBoxPoissonErrors
public import NHBandPoisson.PoissonBoxErrorScale
public import NHBandPoisson.IndependentBoxLimit
public import NHBandPoisson.UnfoldedDiskGeometry

/-! The two error sums for the independent path approximation vanish
under the open density bound and the ordinary path multiple-hit estimate. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

/-- The ordinary path density assertion of Proposition 5.1. -/
def OpenBulkDensityUpper (δ C : ℝ) (M : ℕ) : Prop :=
  ∀ W ℓ : ℕ, 0<W → M≤ℓ → ∀ z∈bulk (δ/2), finiteOpenDensity W ℓ z≤ENNReal.ofReal C

/-- The disk estimate of Lemma 5.2 with the small-radius factor. -/
def OpenDiskMultipleHitBound (δ D : ℝ) (M : ℕ) : Prop :=
  ∀ W ℓ : ℕ, 0<W → M≤ℓ → ∀ z : ℂ, ∀ r>0, ball z r⊆bulk (δ/2) →
    expectedOpenDiskMultipleHit W ℓ z r≤
      D*((W*ℓ:ℕ):ℝ)*(Real.pi*r^2)*
        Real.sqrt (r*Real.sqrt ((W*ℓ:ℕ):ℝ)*Real.log (2*((W*ℓ:ℕ):ℝ)))

/-- Mean count of one ordinary path in an unfolded disk centered at zero. -/
noncomputable def expectedOpenUnfoldedDiskCount (W ℓ : ℕ) (s : ℝ) (z : ℂ) (R : ℝ) : ℝ :=
  ∫ A : BandMatrix W ℓ,configurationDiskCount
    (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) 0 R ∂openMatrixLaw W ℓ

theorem expectedOpenUnfoldedDiskCount_nonneg (W ℓ : ℕ) (s : ℝ) (z : ℂ) (R : ℝ) :
    0≤expectedOpenUnfoldedDiskCount W ℓ s z R :=
  integral_nonneg (fun _ ↦ configurationDiskCount_nonneg _ _ _)

theorem expectedOpenDiskMultipleHit_nonneg (W ℓ : ℕ) (z : ℂ) (r : ℝ) :
    0≤expectedOpenDiskMultipleHit W ℓ z r := by
  unfold expectedOpenDiskMultipleHit
  apply integral_nonneg
  intro A
  change 0≤multipleHitCount (eigenvalueCountIn A (ball z r):ℝ)
  unfold multipleHitCount
  exact ite_nonneg (Nat.cast_nonneg _) le_rfl

set_option maxHeartbeats 1500000 in
/-- Explicit finite bounds for the two Gaussian path errors in an unfolded disk. -/
theorem poisson_pathDiskMoments_le
    {δ c C D : ℝ} (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    {M : ℕ} (hOpen : OpenBulkDensityUpper δ C M) (hHits : OpenDiskMultipleHitBound δ D M)
    {W L : ℕ} (hW : 0<W) (hL : 0<L) (P : OpenPathPartition L)
    {k : ℕ} (hM : M≤k) (hk : 0<k) (hP : P.minimumLength k)
    (hiK : ∀ i : P.Leaf,P.leafLength i≤2*k)
    {s : ℝ} (hs : 0<s) (hSN : c*((W*L:ℕ):ℝ)≤s^2)
    {z : ℂ} {R : ℝ} (hR : 0<R) (hBall : ball z (R/s)⊆bulk (δ/2)) :
    let N : ℝ := ((W*L:ℕ):ℝ)
    let q := (W:ℝ)*(k:ℝ)/N
    let area := Real.pi*R^2/c
    let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*N)))
    (∑ i : P.Leaf,expectedOpenUnfoldedDiskCount W (P.leafLength i) s z R ^ 2)≤
      2*(C*area)^2*q ∧
    (∑ i : P.Leaf,expectedOpenDiskMultipleHit W (P.leafLength i) z (R/s))≤D*area*χ := by
  intro N q area χ
  have hNr : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  let e (i : P.Leaf) := expectedOpenUnfoldedDiskCount W (P.leafLength i) s z R
  let d (i : P.Leaf) := expectedOpenDiskMultipleHit W (P.leafLength i) z (R/s)
  let p (i : P.Leaf) := ((W*P.leafLength i:ℕ):ℝ)/N
  let b := 2*C*area*q
  have hBudget (i : P.Leaf) : e i≤b ∧ e i≤C*area*p i ∧ d i≤D*area*p i*χ := by
    let ℓ := P.leafLength i
    let m : ℝ := ((W*ℓ:ℕ):ℝ)
    let r := R/s
    have hℓ : k≤ℓ := P.leafLength_ge_of_minimumLength hP i
    have hℓ₀ : 0<ℓ := hk.trans_le hℓ
    have hℓN : ℓ≤L := by
      have hh := P.leafStart_add_leafLength_le i
      omega
    have hm₀ : 0<m := by
      change (0:ℝ)<((W*ℓ:ℕ):ℝ)
      exact_mod_cast Nat.mul_pos hW hℓ₀
    have hm₁ : 1≤m := by
      change (1:ℝ)≤((W*ℓ:ℕ):ℝ)
      exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hℓ₀)
    have hmN : m≤N := by
      change ((W*ℓ:ℕ):ℝ)≤((W*L:ℕ):ℝ)
      exact_mod_cast Nat.mul_le_mul_left W hℓN
    have hmK : m≤2*(W:ℝ)*(k:ℝ) := by
      calc
        m ≤ ((W*(2*k):ℕ):ℝ) := by
          change ((W*ℓ:ℕ):ℝ)≤((W*(2*k):ℕ):ℝ)
          exact_mod_cast Nat.mul_le_mul_left W (hiK i)
        _ = _ := by push_cast; ring
    have hr : 0<r := div_pos hR hs
    have hDen (w : ℂ) (hw : w∈ball (z+(0:ℂ)/(s:ℂ)) r) :
        finiteOpenDensity W ℓ w≤ENNReal.ofReal C :=
      hOpen _ _ hW (hM.trans hℓ) w (hBall (by simpa only [zero_div,add_zero] using hw))
    have hAreaN : Real.pi*r^2≤area/N := by
      rw [show r^2=R^2/s^2 by unfold r; exact div_pow _ _ _,show area=Real.pi*R^2/c by rfl,div_div]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc hNr) hSN
    have hRadius : r≤ R/Real.sqrt (c*N) := by
      refine div_le_div_of_nonneg_left hR.le (Real.sqrt_pos_of_pos (mul_pos hc hNr)) ?_
      rw [Real.sqrt_le_left hs.le]
      exact hSN
    have hSqrt : r*Real.sqrt m≤ (R/Real.sqrt c)*Real.sqrt (2*q) := by
      calc
        _ ≤ (R/Real.sqrt (c*N))*Real.sqrt (2*(W:ℝ)*(k:ℝ)) := by gcongr
        _ = _ := by
          rw [Real.sqrt_mul hc.le,div_mul_eq_mul_div,show 2*q=2*(W:ℝ)*(k:ℝ)/N by
            dsimp [q]; ring, Real.sqrt_div (by positivity : 0≤2*(W:ℝ)*(k:ℝ))]
          field_simp
    have hLog : Real.log (2*m)≤Real.log (2*N) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hχi : Real.sqrt (r*Real.sqrt m*Real.log (2*m))≤χ := by
      unfold χ
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ((R/Real.sqrt c)*Real.sqrt (2*q))*Real.log (2*N) :=
          mul_le_mul hSqrt hLog (Real.log_nonneg (by linarith)) (by positivity)
        _ = _ := by ring
    have hE₁ := integral_openUnfoldedDiskCount_le_density hW hℓ₀ hs hC z 0 hR.le hDen
    have hE₂ := hHits W ℓ hW (hM.trans hℓ) z r hr hBall
    have hE₁' : e i≤m*C*(Real.pi*r^2) := hE₁
    refine ⟨hE₁'.trans ?_,hE₁'.trans ?_,hE₂.trans ?_⟩
    · calc
        _≤(2*(W:ℝ)*(k:ℝ))*C*(area/N) := by gcongr
        _=_ := by dsimp only [b,q]; ring
    · calc
        _≤m*C*(area/N) := by gcongr
        _=_ := by dsimp only [p,m,ℓ]; ring
    · change D*m*(Real.pi*r^2)*Real.sqrt (r*Real.sqrt m*Real.log (2*m))≤_
      calc
        _≤D*m*(area/N)*χ := by gcongr
        _=_ := by dsimp only [p,m,ℓ]; ring
  have hp : (∑ i : P.Leaf,p i)=1 := by
    have hMass : (∑ i : P.Leaf,((W*P.leafLength i:ℕ):ℝ))=N := by
      push_cast
      rw [← Finset.mul_sum,← Nat.cast_sum,P.sum_leafLength]
      simp only [N,Nat.cast_mul]
    unfold p
    rw [← Finset.sum_div,hMass,div_self hNr.ne']
  have hb₀ : 0≤b := by unfold b area q; positivity
  constructor
  · change (∑ i,e i ^ 2)≤_
    calc
      _≤∑ i : P.Leaf,b*(C*area*p i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [pow_two]
        exact mul_le_mul (hBudget i).1 (hBudget i).2.1
          (expectedOpenUnfoldedDiskCount_nonneg _ _ _ _ _) hb₀
      _=b*(C*area) := by rw [← Finset.mul_sum,← Finset.mul_sum,hp,mul_one]
      _=_ := by dsimp only [b]; ring
  · change (∑ i,d i)≤_
    calc
      _≤∑ i : P.Leaf,D*area*p i*χ := Finset.sum_le_sum fun i _ ↦ (hBudget i).2.2
      _=_ := by rw [← Finset.sum_mul,← Finset.mul_sum,hp,mul_one]

theorem poisson_pathDiskMoments_tendsto
    {δ c C D : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    {M : ℕ} (hOpen : OpenBulkDensityUpper δ C M) (hHits : OpenDiskMultipleHitBound δ D M)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (s : ℕ → ℝ) (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n, z n∈bulk δ) (hS : ∀ n, 0<s n) (hS_top : Tendsto s atTop atTop)
    (hSN : ∀ n, c*((W n*L n:ℕ):ℝ)≤s n^2)
    (hW : ∀ n, 0<W n) (hL : ∀ n, 0<L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (hSizes : ∀ᶠ n in atTop, M≤poissonPathBlocks (W n*L n) ∧ 0<poissonPathBlocks (W n*L n) ∧
      (P n).minimumLength (poissonPathBlocks (W n*L n)) ∧
      ∀ i : (P n).Leaf, (P n).leafLength i<2*poissonPathBlocks (W n*L n))
    {R : ℝ} (hR : 0<R) :
    Tendsto (fun n ↦ ∑ i : (P n).Leaf,
      expectedOpenUnfoldedDiskCount (W n) ((P n).leafLength i) (s n) (z n) R ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∑ i : (P n).Leaf,
      expectedOpenDiskMultipleHit (W n) ((P n).leafLength i) (z n) (R/s n)) atTop (𝓝 0) := by
  let N (n : ℕ) := W n*L n
  let k (n : ℕ) := poissonPathBlocks (N n)
  let q (n : ℕ) := (W n:ℝ)*(k n:ℝ)/(N n:ℝ)
  let area := Real.pi*R^2/c
  let χ (n : ℕ) := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q n)*Real.log (2*(N n:ℝ))))
  obtain ⟨hq₀,hχ₀⟩ := poissonBoxErrorScale N W hN h
  have hχ : Tendsto χ atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ (R/Real.sqrt c)*(Real.sqrt (2*q n)*Real.log (2*(N n:ℝ))))
        atTop (𝓝 0) := by simpa only [mul_zero] using hχ₀.const_mul (R/Real.sqrt c)
    have he := (Real.continuous_sqrt.tendsto 0).comp ht
    change Tendsto χ atTop (𝓝 (Real.sqrt 0)) at he
    simpa only [Real.sqrt_zero] using he
  have hBudget : ∀ᶠ n in atTop,
      (∑ i : (P n).Leaf,
        expectedOpenUnfoldedDiskCount (W n) ((P n).leafLength i) (s n) (z n) R ^ 2)≤
          2*(C*area)^2*q n ∧
      (∑ i : (P n).Leaf,
        expectedOpenDiskMultipleHit (W n) ((P n).leafLength i) (z n) (R/s n))≤D*area*χ n := by
    filter_upwards [hSizes,hS_top.eventually_ge_atTop (8*R/δ)] with n hn hsBig
    obtain ⟨hM,hk,hP,hiK⟩ := hn
    have hGeo : (‖(0:ℂ)‖+R)/s n≤δ/8 := by
      simp only [norm_zero,zero_add]
      apply (div_le_iff₀ (hS n)).mpr
      linarith [(div_le_iff₀ hδ).mp hsBig]
    have hBall : ball (z n) (R/s n)⊆bulk (δ/2) := by
      have hh := unfolded_closedBall_subset_bulk hδ hδ'.le (hS n) (hZ n) hGeo
      simpa only [zero_div,add_zero] using ball_subset_closedBall.trans hh
    exact poisson_pathDiskMoments_le hc hC hD hOpen hHits (hW n) (hL n) (P n)
      hM hk hP (fun i ↦ (hiK i).le) (hS n) (hSN n) hR hBall
  constructor
  · have hUpper := hq₀.const_mul (2*(C*area)^2)
    rw [mul_zero] at hUpper
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (hBudget.mono fun _ hₙ ↦ hₙ.1) hUpper
  · have hUpper := hχ.const_mul (D*area)
    rw [mul_zero] at hUpper
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      expectedOpenDiskMultipleHit_nonneg _ _ _ _) (hBudget.mono fun _ hₙ ↦ hₙ.2) hUpper

theorem poisson_pathErrors_tendsto
    {δ c C D : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    {M : ℕ} (hOpen : OpenBulkDensityUpper δ C M) (hHits : OpenDiskMultipleHitBound δ D M)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (s : ℕ → ℝ) (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n, z n∈bulk δ) (hS : ∀ n, 0<s n) (hS_top : Tendsto s atTop atTop)
    (hSN : ∀ n, c*((W n*L n:ℕ):ℝ)≤s n^2)
    (hW : ∀ n, 0<W n) (hL : ∀ n, 0<L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (hSizes : ∀ᶠ n in atTop, M≤poissonPathBlocks (W n*L n) ∧ 0<poissonPathBlocks (W n*L n) ∧
      (P n).minimumLength (poissonPathBlocks (W n*L n)) ∧
      ∀ i : (P n).Leaf, (P n).leafLength i<2*poissonPathBlocks (W n*L n))
    {f : ℂ → ℝ} (hf : Measurable f) (hf₀ : ∀ w, 0≤f w)
    {R : ℝ} (hR : 0<R) (hSupp : ∀ w, f w≠0 → ‖w‖<R) {Λ : ℝ} :
    let μ (n : ℕ) (i : (P n).Leaf) := openMatrixLaw (W n) ((P n).leafLength i)
    let a (n : ℕ) (i : (P n).Leaf) (A : BandMatrix (W n) ((P n).leafLength i)) :=
      fun j ↦ f ((s n:ℂ)*(orderedEigenvalues A j-z n))
    Tendsto (fun n ↦ ∑ i, expectedBoxLinearized (μ n) (a n) i) atTop (𝓝 Λ) →
      Tendsto (fun n ↦ ∑ i, expectedBoxLoss (μ n) (a n) i^2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ i, expectedBoxMultipleHit (μ n) (a n) i) atTop (𝓝 0) := by
  intro μ a _
  obtain ⟨hMean,hMulti⟩ := poisson_pathDiskMoments_tendsto hδ hδ' hc hC hD hOpen hHits
    W L z s P hZ hS hS_top hSN hW hL hN h hSizes hR
  have hE (n : ℕ) (i : (P n).Leaf) :=
    (P n).expectedBoxLoss_and_multipleHit_le_disk (W:=W n) i (hS n) (z n) R hf hf₀ hSupp
  constructor
  · apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ hMean
    intro n
    apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (expectedBoxLoss_nonneg (μ n) (a n) i (fun _ _ ↦ hf₀ _)) (hE n i).1 2
  · have h₀ (n : ℕ) (i : (P n).Leaf) : 0≤expectedBoxMultipleHit (μ n) (a n) i := by
      unfold expectedBoxMultipleHit
      apply integral_nonneg
      intro A
      change 0≤poissonCellMultipleHit (a n i A)
      unfold poissonCellMultipleHit
      exact ite_nonneg (poissonCellHitCount_nonneg _) le_rfl
    apply squeeze_zero (fun n ↦ Finset.sum_nonneg fun i _ ↦ h₀ n i) ?_ hMulti
    intro n
    exact Finset.sum_le_sum fun i _ ↦ (hE n i).2

end NHBandPoisson
