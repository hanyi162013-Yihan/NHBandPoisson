module

public import NHBandPoisson.CrossoverRankOnePinnedDefectPartition
public import NHBandPoisson.CrossoverRankOnePinnedRegularIntegral

/-! Defect mass controls the error of restricting the full
signed pinned winding integral to the regular chart. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ × ℝ
local notation "P" => C(unitInterval,ℝ)

def crossoverRankOnePinnedWindingIntegral (l k : ℕ) (a : ℂ) (g : P → ℂ) : ℂ :=
  (∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
    ∫ z : Fin l → ℝ × ℝ, (crossoverPinnedRankOnePrincipalChart m).indicator
      (crossoverPinnedRankOneSignedTest m k a g) z)/(crossoverRankOnePhysicalNormalization l k a:ℂ)

theorem crossoverPinnedPhysicalRankOneDefectMass_eq_div_normalization
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (k : ℕ) (a : ℂ) (ha : δ≤1-‖a‖^2)
    (m : ℤ) (ε : ℝ) (D : Finset J) :
    crossoverPinnedPhysicalRankOneDefectMass m ε D k a =
      (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z).toReal/
        crossoverRankOnePhysicalNormalization l k a := by
  have hΔ := ginibreTangentFourierDeterminant_pos (sq_nonneg ‖a‖) hδ hδ₁
    (show ‖a‖^2≤1-δ by linarith only [ha]) l
  unfold crossoverPinnedPhysicalRankOneDefectMass crossoverRankOnePhysicalNormalization
  simp only [Complex.norm_real,Real.norm_of_nonneg hΔ.le,ginibreScalarTangentPartition_eq_lintegral_free]

set_option maxHeartbeats 2000000 in
/-- Finite additivity over damaged sectors, applied to any integrable
density on each sector. -/
theorem integrable_and_norm_integral_pinned_sub_regular_le_of_sectors
    (m : ℤ) {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (F : V→ℂ) (Y : Finset J→ℝ)
    (hSector : ∀ (B : Set V), MeasurableSet B → B⊆crossoverPinnedRankOnePrincipalChart m →
      ∀ D : Finset J,
        let d := crossoverPinnedRankOneDefectIndices (l:=l) m ε
        Integrable ((B∩{z | d z=D}).indicator F) volume ∧
          ‖∫ z, (B∩{z | d z=D}).indicator F z‖≤Y D) :
    Integrable ((crossoverPinnedRankOnePrincipalChart m).indicator F) volume ∧
      ‖(∫ z : V, (crossoverPinnedRankOnePrincipalChart m).indicator F z)-
        (∫ z : V, (crossoverPinnedRankOneRegularChart m ρ).indicator F z)‖ ≤
        ∑ D ∈ (Finset.univ : Finset J).powerset.erase ∅,Y D := by
  let U := crossoverPinnedRankOnePrincipalChart (l:=l) m
  let R := crossoverPinnedRankOneRegularChart (l:=l) m ρ
  let A := (Finset.univ : Finset J).powerset
  let E := A.erase ∅
  let d := crossoverPinnedRankOneDefectIndices (l:=l) m ε
  have hU := measurableSet_crossoverPinnedRankOnePrincipalChart (l:=l) m
  have hR := measurableSet_crossoverPinnedRankOneRegularChart (l:=l) m ρ
  have hSub : R⊆U := crossoverPinnedRankOneRegularChart_subset_principal hπ m
  have hSupp (z : V) : d z∈A := Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hFS : U.indicator F = fun z ↦ ∑ D ∈ A, (U∩{z | d z=D}).indicator F z :=
    crossoverPinnedRankOneIndicator_eq_defectSum m ε A U (fun z _ ↦ hSupp z) F
  have hFI : Integrable (U.indicator F) volume := by
    rw [hFS]
    simpa only [Finset.sum_apply] using integrable_finsetSum A (fun D _ ↦ (hSector U hU (fun _ h ↦ h) D).1)
  have hRI : Integrable (R.indicator F) volume := by
    have h := hFI.indicator hR
    rwa [indicator_indicator,inter_eq_left.mpr hSub] at h
  have hDiff : (fun z ↦ U.indicator F z-R.indicator F z)=(U\R).indicator F := by
    funext z
    by_cases hz : z∈R
    · rw [indicator_of_mem hz,indicator_of_mem (hSub hz),sub_self,
        indicator_of_notMem (fun h ↦ h.2 hz)]
    by_cases hZ : z∈U
    · rw [indicator_of_notMem hz,indicator_of_mem hZ,sub_zero,indicator_of_mem (show z∈U\R from ⟨hZ,hz⟩)]
    · rw [indicator_of_notMem hz,indicator_of_notMem hZ,sub_zero,indicator_of_notMem (fun h ↦ hZ h.1)]
  have hES : (U\R).indicator F = fun z ↦ ∑ D ∈ E, ((U\R)∩{z | d z=D}).indicator F z := by
    apply crossoverPinnedRankOneIndicator_eq_defectSum
    intro z hz
    exact Finset.mem_erase.mpr ⟨crossoverPinnedRankOneDefectIndices_ne_empty hρ hz.2,hSupp z⟩
  refine ⟨hFI,?_⟩
  change ‖(∫ z, U.indicator F z)-(∫ z, R.indicator F z)‖ ≤ ∑ D ∈ E, Y D
  rw [← integral_sub hFI hRI,hDiff,hES,
    integral_finsetSum E (fun D _ ↦ (hSector (U\R) (hU.diff hR) (fun _ h ↦ h.1) D).1)]
  exact (norm_sum_le E _).trans (Finset.sum_le_sum fun D _ ↦
    (hSector (U\R) (hU.diff hR) (fun _ h ↦ h.1) D).2)

set_option maxHeartbeats 2000000 in
theorem norm_integral_crossoverPinnedRankOnePrincipal_sub_regular_le
    (hL : 3≤l+1) (m : ℤ) (k : ℕ) (a : ℂ) {g : P → ℂ} (hg : Measurable g)
    {M ε ρ : ℝ} (hM : 0≤M) (hBd : ∀ p, ‖g p‖≤M) (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (hTop : ∀ D : Finset J, (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z)≠⊤) :
    ‖(∫ z : V, (crossoverPinnedRankOnePrincipalChart m).indicator (crossoverPinnedRankOneSignedTest m k a g) z)-
      (∫ z : V, (crossoverPinnedRankOneRegularChart m ρ).indicator (crossoverPinnedRankOneSignedTest m k a g) z)‖ ≤
      ∑ D ∈ (Finset.univ : Finset J).powerset.erase ∅,
        M*(∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z).toReal := by
  let F := crossoverPinnedRankOneSignedTest (l:=l) m k a g
  let U := crossoverPinnedRankOnePrincipalChart (l:=l) m
  let d := crossoverPinnedRankOneDefectIndices (l:=l) m ε
  let Y (D : Finset J) := (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z).toReal
  have hB (B : Set V) (hB : MeasurableSet B) (hB' : B⊆U) (D : Finset J) :
      Integrable ((B∩{z | d z=D}).indicator F) volume ∧
        ‖∫ z, (B∩{z | d z=D}).indicator F z‖≤M*Y D := by
    apply integrable_norm_integral_crossoverPinnedRankOneDefectTest_le hL m k a hg hM hBd D
      (hB.inter (measurableSet_crossoverPinnedRankOneDefectIndices_eq m ε D)) _ (hTop D)
    intro z hz
    have h := mem_crossoverPinnedRankOneDefectSet_of_indices m ε (hB' hz.1)
    have hD : d z=D := hz.2
    change z∈crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε (d z) at h
    rwa [hD] at h
  exact (integrable_and_norm_integral_pinned_sub_regular_le_of_sectors m hρ hπ F (fun D ↦ M*Y D) hB).2

set_option maxHeartbeats 1800000 in
theorem norm_crossoverRankOnePinnedWindingIntegral_sub_regular_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hL : 3≤l+1) (k : ℕ) (a : ℂ) (ha : δ≤1-‖a‖^2)
    {g : P → ℂ} (hg : Measurable g) {M ε ρ : ℝ} (hM : 0≤M) (hBd : ∀ p, ‖g p‖≤M)
    (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (hTop : ∀ (D : Finset J) (m : ℤ), (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z)≠⊤)
    (hReg : ∀ (b y : J → ℝ), (∀ i, |b i|+|y i|≤ρ) →
      (∀ i, crossoverRankOneRadialMoment k 0 (k+1:ℝ) ((‖a‖^2:ℝ):ℂ)
        (crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i))≠0) ∧
      IsUnit (crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a).det) :
    ‖crossoverRankOnePinnedWindingIntegral l k a g-
      crossoverRankOnePhysicalRegularWindingIntegral l ρ k a g‖ ≤
        M*∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
          ∑ D ∈ (Finset.univ : Finset J).powerset.erase ∅,
            crossoverPinnedPhysicalRankOneDefectMass m ε D k a := by
  let C := crossoverRankOnePhysicalNormalization l k a
  have hC := crossoverRankOnePhysicalNormalization_pos hδ hδ₁ l k a ha
  have ha₀ : ‖a‖^2<1 := by linarith only [ha,hδ]
  have hEq (m : ℤ) := integral_crossoverPinnedRankOneRegularTest_eq_free m k a ha₀ ρ g hReg
  unfold crossoverRankOnePinnedWindingIntegral crossoverRankOnePhysicalRegularWindingIntegral
  simp_rw [← hEq]
  rw [← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_real,Real.norm_of_nonneg hC.le]
  apply (div_le_iff₀ hC).mpr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦
    norm_integral_crossoverPinnedRankOnePrincipal_sub_regular_le hL m k a hg hM hBd hρ hπ
      (fun D ↦ hTop D m)).trans_eq ?_)
  simp_rw [crossoverPinnedPhysicalRankOneDefectMass_eq_div_normalization hδ hδ₁ k a ha]
  simp_rw [← Finset.sum_div]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hC.ne']
  simp only [Finset.mul_sum]

theorem exists_tendsto_crossoverRankOnePinnedWindingDifference
    {δ A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A)
    (l k : ℕ → ℕ) (a : ℕ → ℂ) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (hAs : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤A*(k n+1:ℝ)) :
    ∃ r : ℝ, 0<r ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r → ∀ (g : ℕ → P → ℂ),
      (∀ n, Measurable (g n)) → ∀ {M : ℝ}, 0≤M → (∀ n p, ‖g n p‖≤M) →
      Tendsto (fun n ↦ crossoverRankOnePinnedWindingIntegral (l n) (k n) (a n) (g n)-
        crossoverRankOnePhysicalRegularWindingIntegral (l n) ρ (k n) (a n) (g n)) atTop (𝓝 0) := by
  obtain ⟨ε₀,hε₀,H₀⟩ := exists_crossoverPinnedPhysicalRankOneDefectMass_tendsto_zero_along_width
    hδ hδ₁ hA l k a hk (Eventually.of_forall hLen) hAs (Eventually.of_forall hBulk)
  obtain ⟨ε₁,hε₁,N₁,H₁⟩ := exists_crossoverPinnedPhysicalRankOneDefectDensity_ne_top hδ hδ₁
  obtain ⟨r₀,hr₀,N₂,H₂⟩ := exists_crossoverRankOnePhysicalRegularAdmissibility hδ hδ₁
  let r := min r₀ (min Real.pi (2*min ε₀ ε₁))
  refine ⟨r,lt_min hr₀ (lt_min Real.pi_pos (mul_pos (by norm_num) (lt_min hε₀ hε₁))),?_⟩
  intro ρ hρ hρr g hg M hM hBd
  let ε := ρ/2
  have hρr₀ : ρ≤r₀ := hρr.trans (min_le_left _ _)
  have hρπ : ρ≤Real.pi := hρr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε : 0<ε := half_pos hρ
  have hεb : ε≤min ε₀ ε₁ := by
    have h := (hρr.trans (min_le_right r₀ (min Real.pi (2*min ε₀ ε₁)))).trans (min_le_right _ _)
    unfold ε
    linarith only [h]
  have hMaj := (H₀ ε ⟨hε,hεb.trans (min_le_left _ _)⟩).const_mul M
  rw [mul_zero] at hMaj
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hMaj
  filter_upwards [(tendsto_atTop.1 hk) N₁,(tendsto_atTop.1 hk) N₂] with n hN₁ hN₂
  exact norm_crossoverRankOnePinnedWindingIntegral_sub_regular_le
    hδ hδ₁ (hLen n) (k n) (a n) (hBulk n) (hg n) hM (hBd n) (by unfold ε; linarith) hρπ
    (H₁ (k n) hN₁ (hLen n) (a n) (hBulk n) ε ⟨hε,hεb.trans (min_le_right _ _)⟩)
    (fun b y hby ↦ H₂ (k n) hN₂ (l n) (hLen n) (a n) (hBulk n) b y
      (fun i ↦ (hby i).trans hρr₀))

end NHBandPoisson
