module

public import NHBandPoisson.CrossoverBulkAngularPairReserve
public import NHBandPoisson.CrossoverBulkAngularDefectRelative

/-! An auxiliary closing cut controls the sector with every angular
step small, preserving the angular volume used on the other sectors. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "J[" n "]" => Fin (n+1)
local notation "V[" k "]" => (Fin (k+1) × Fin (k+1) → ℝ)

theorem exists_crossoverBulk_smallStep_log (k : ℕ) {r : ℝ} (hr : 0<r) :
    ∃ q : ℝ, 0<q ∧ ∃ readout : U[k]→V[k], Measurable readout ∧
      ∀ u : U[k], ginibreAngularStepEnergy u < q →
      let x := crossoverCompactFrobeniusCoordinates (k+1) (readout u)
      u.val = ginibreMatrixExponential (Complex.I • x) ∧
        ginibreHilbertSchmidtSq x ≤ Real.pi^2 ∧ ginibreMatrixOperatorNorm x ≤ r := by
  obtain ⟨s,hs,L,hL,hRead⟩ := exists_measurable_crossoverCompactFrobeniusChartReadout (k+1)
  let ε := min (Real.pi/(k+1:ℝ)) (r/(k+1:ℝ)^2)
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  have hε₁ : (k+1:ℝ)*ε≤Real.pi := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hε₂ : (k+1:ℝ)^2*ε≤r := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨q,hq,H⟩ := exists_crossoverCompactRetainedStep_readout (k+1) hs hε L hRead
  refine ⟨q,hq,L,hL,?_⟩
  intro u hu x
  obtain ⟨_,he,hcoord⟩ := H u hu
  obtain ⟨hh,hop⟩ := crossoverCompactFrobeniusCoordinates_size_of_abs_le (k+1)
    (L u) hε.le hcoord
  have hsq := pow_le_pow_left₀ (by positivity : 0≤(k+1:ℝ)*ε) hε₁ 2
  refine ⟨he, hh.trans ?_, hop.trans ?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using hsq
  · simpa only [Nat.cast_add,Nat.cast_one] using hε₂

set_option maxHeartbeats 5500000 in
theorem exists_crossoverBulkIntactAngularWeight_le_closingCut (k : ℕ)
    {δ c : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hc : c≤δ/36) :
    ∃ q : ℝ, 0<q ∧ ∀ {n : ℕ}, 3≤n+1 → ∀ (W : ℕ) (q₀ : ℝ),
      0≤q₀ → q₀≤1-δ → ∀ q' ≤ q, ∀ (G : ℝ) (x : Fin n→U[k]),
      crossoverBulkClosedAngularCutWeight ∅ W q₀ c q' G (fun _ ↦ 0) x ≤
        crossoverBulkClosedAngularCutWeight {Fin.last n} W q₀ c q' G (fun _ ↦ 0) x := by
  obtain ⟨r,hr,H⟩ := exists_crossoverBulkOrdinaryAngularSiteWeight_le_pair_reserve
    (Nat.succ_pos k) hδ hδ₁
  obtain ⟨q,hq,L,_,HLog⟩ := exists_crossoverBulk_smallStep_log k hr
  refine ⟨q,hq,?_⟩
  intro n hN W q₀ hq₀ hBulk q' hq' G x
  classical
  let u := ginibreClosedIncrements x
  let y := ginibreClosedHeightReadout (1 : U[k]) u
  let s : Finset J[n] := Finset.univ \ crossoverPositiveRegularEdges {Fin.last n}
  by_cases hx : x ∈ crossoverCompactClosedAngularCutSector (∅ : Finset J[n]) q' (fun _ ↦ 0)
  · have ha (i : J[n]) : ginibreAngularStepEnergy (u i)<q' :=
      hx.1 i (Finset.notMem_empty _)
    have hy : ginibreRingAngularIncrement y = u :=
      ginibreCyclicHeightIncrements_readout _ _ (ginibreOrderedFinProduct_closedIncrements x)
    have hcut : x ∈ crossoverCompactClosedAngularCutSector {Fin.last n} q' (fun _ ↦ 0) :=
      ⟨fun i _ ↦ ha i, fun i _ ↦ ginibreAngularStepEnergy_nonneg (u i)⟩
    let z (i : J[n]) := crossoverCompactFrobeniusCoordinates (k+1) (L (u i))
    have hz (i : J[n]) : (z i).IsHermitian := isHermitian_crossoverCompactFrobeniusCoordinates _
    have hlog (i : J[n]) := HLog (u i) ((ha i).trans_le hq')
    have hexp (i : J[n]) : ginibreRingAngularIncrement y i =
        ginibreHermitianExponential (z i) (hz i) := by
      rw [hy]
      exact Subtype.ext (hlog i).1
    have henergy (i : J[n]) : ginibreAngularStepEnergy (u i)≤ginibreHilbertSchmidtSq (z i) :=
      (ginibreAngularStepEnergy_hermitian_exponential_bounds (z i) (hz i) (u i)
        (hlog i).1 (hlog i).2.1).2
    let p := (finRotate (n+1)).symm
    let w (i : J[n]) := crossoverBulkOrdinaryAngularSiteWeight q₀ W (ginibreRingRadialAngularFactor y i)
    let gap (i : J[n]) := ginibreRingAngularGap y i
    have hw (i : J[n]) : w i≤Real.exp (-c*(W:ℝ)*gap i) := by
      have heq := ginibreRingRadialAngularFactor_eq_exponential_of_pair hN y i
        (z (p i)) (z i) (hz _) (hz _) (hexp _) (hexp _)
      unfold w
      rw [heq]
      refine (H (z (p i)) (z i) (hz _) (hz _) (hlog _).2.2 (hlog _).2.2 q₀ hq₀ hBulk W).trans
        (Real.exp_le_exp.mpr ?_)
      have hg : gap i≤ginibreHilbertSchmidtSq (z (p i))+ginibreHilbertSchmidtSq (z i) := by
        unfold gap
        rw [ginibreRingAngularGap_eq_energies,hy]
        exact add_le_add (henergy _) (henergy _)
      have hg₀ : 0≤gap i := by
        unfold gap
        rw [ginibreRingAngularGap_eq_energies]
        exact add_nonneg (ginibreAngularStepEnergy_nonneg _) (ginibreAngularStepEnergy_nonneg _)
      have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity : 0≤δ/36))
        (Nat.cast_nonneg (α := ℝ) W)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hg₀)
        (Nat.cast_nonneg (α := ℝ) W)
      linarith only [h₁,h₂]
    unfold crossoverBulkClosedAngularCutWeight
    rw [indicator_of_mem hx, indicator_of_mem hcut]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have he : (Finset.univ : Finset J[n]) \ crossoverPositiveRegularEdges ∅ = ∅ := by
      simp [crossoverPositiveRegularEdges]
    unfold crossoverBulkOrdinaryIntactAngularWeight
    rw [he, Finset.sdiff_empty, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
    change (∏ i,w i) ≤ (∏ i ∈ Finset.univ \ s,w i)*Real.exp (-c*(W:ℝ)*∑ i∈s,gap i)
    rw [← Finset.prod_sdiff (Finset.subset_univ s) (f := w)]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ ↦ by unfold w crossoverBulkOrdinaryAngularSiteWeight; positivity)
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by unfold w crossoverBulkOrdinaryAngularSiteWeight; positivity)
      (fun i _ ↦ hw i)).trans_eq ?_
    rw [← Real.exp_sum, Finset.mul_sum]
  · rw [crossoverBulkClosedAngularCutWeight, indicator_of_notMem hx]
    exact bot_le

set_option maxHeartbeats 7500000 in
theorem exists_crossoverBulkIntactAngularMass_relative_le (k : ℕ) {δ c G H : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0<c) (hcδ : c≤δ/36) (hG : 0≤G) (hH : 0<H) :
    ∃ q A W₀ : ℝ, 0<q ∧ 0<A ∧ 1≤W₀ ∧
      ∀ (n W : ℕ) (q₀ : ℝ), 0≤q₀ → q₀≤1-δ → 3≤n+1 →
      W₀≤(W:ℝ) → (n+1:ℝ)≤H*W → ∀ q'≤q,
      (∫⁻ x : Fin n→U[k], crossoverBulkClosedAngularCutWeight ∅ W q₀ c q' G (fun _ ↦ 0) x
        ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))) ≤
        ENNReal.ofReal (A*(W:ℝ)^Fintype.card K[k]) *
          ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) n q₀ (W:ℝ)) := by
  obtain ⟨q₁,hq₁,HCut⟩ := exists_crossoverBulkIntactAngularWeight_le_closingCut k hδ hδ₁ hcδ
  obtain ⟨q₂,C,C₀,w₀,a,hq₂,hC,_,hw₀,ha,HInt⟩ :=
    exists_crossoverBulkClosedAngularCutIntegral_le k hδ hδ₁ hc (half_pos hc) hG
  let d := Fintype.card K[k]
  let b := Real.sqrt ((min (δ/9) a)⁻¹ ^ (3:ℕ))^d
  let t := Real.sqrt (3*Real.pi*(H/δ))^d
  let A := Real.exp (C*H)*b*t
  let W₀ := max 1 (max w₀ (4*G/c))
  have hb : 0<b := by unfold b; positivity
  have ht : 0<t := by unfold t; positivity
  have hA : 0<A := by unfold A; positivity
  refine ⟨min q₁ q₂,A,W₀,lt_min hq₁ hq₂,hA,le_max_left _ _,?_⟩
  intro n W q₀ hq₀ hBulk hN hW hAspect q' hq'
  have hW₁ : (1:ℝ)≤W := (le_max_left _ _ : (1:ℝ)≤W₀).trans hW
  have hWpos : (0:ℝ)<W := zero_lt_one.trans_le hW₁
  have hW' : w₀≤(W:ℝ) := ((le_max_left _ _).trans (le_max_right 1 _)).trans hW
  have hRate : (c/2)*(W:ℝ)+2*G≤c*W := by
    have h : 4*G/c≤(W:ℝ) := ((le_max_right w₀ _).trans (le_max_right 1 _)).trans hW
    have h' := (div_le_iff₀ hc).mp h
    linarith only [h']
  let S : Finset J[n] := {Fin.last n}
  let μ := Measure.pi (fun _ : Fin n ↦ complexUnitaryHaar (Fin (k+1)))
  have hCut := lintegral_mono (μ := μ)
    (HCut hN W q₀ hq₀ hBulk q' (hq'.trans (min_le_left _ _)) G)
  have hInt := HInt n W q₀ hq₀ hBulk hN hW' hRate S
    (Finset.mem_singleton_self _) q' (hq'.trans (min_le_right _ _)) (fun _ ↦ 0)
  dsimp only at hInt
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_coe,S,Finset.erase_singleton,
    Finset.card_empty,Finset.card_singleton,pow_zero,mul_zero,Real.exp_zero,
    ENNReal.ofReal_one,one_mul,mul_one] at hInt
  rw [crossoverBulkAngularTangentVolume_eq_gaussianVolume k n W hδ hδ₁ hq₀ hBulk
    (Nat.cast_pos.mp hWpos)] at hInt
  refine (hCut.trans hInt).trans ?_
  have hV : (ENNReal.ofReal (Real.sqrt (Real.pi/(W:ℝ)))^d)⁻¹ ≤
      ENNReal.ofReal ((W:ℝ)^d) := by
    have hr : 0<Real.sqrt (Real.pi/(W:ℝ)) := by positivity
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_inv_of_pos (pow_pos hr d), ← inv_pow]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (inv_nonneg.mpr hr.le)
    rw [← Real.sqrt_inv,inv_div,Real.sqrt_le_left hWpos.le]
    refine (div_le_self hWpos.le (by linarith [Real.pi_gt_three])).trans ?_
    nlinarith only [mul_nonneg hWpos.le (sub_nonneg.mpr hW₁)]
  have hWH : (n+1:ℝ)/W≤H := (div_le_iff₀ hWpos).2 hAspect
  have hE := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hWH hC.le))
  have hT : ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/(W*(1-q₀))))^d ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    have hg : δ≤1-q₀ := by linarith only [hBulk]
    rw [show 3*Real.pi*(n+1:ℝ)/(W*(1-q₀))=3*Real.pi*(((n+1:ℝ)/W)/(1-q₀)) by
      rw [_root_.div_div,mul_div_assoc]]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hWH (hδ.le.trans hg)).trans
        (div_le_div_of_nonneg_left hH.le hδ hg)) (by positivity)
  have hB : ENNReal.ofReal (Real.sqrt ((min (δ/9) a)⁻¹ ^ (3:ℕ)))^d = ENNReal.ofReal b :=
    (ENNReal.ofReal_pow (Real.sqrt_nonneg _) _).symm
  rw [hB]
  calc
    _ ≤ ENNReal.ofReal ((W:ℝ)^d)*ENNReal.ofReal (Real.exp (C*H))*ENNReal.ofReal b*ENNReal.ofReal t*
        ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) n q₀ (W:ℝ)) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hV hE) le_rfl) hT) le_rfl
    _ = ENNReal.ofReal (A*(W:ℝ)^d)*ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) n q₀ (W:ℝ)) := by
      rw [show ENNReal.ofReal (A*(W:ℝ)^d) = ENNReal.ofReal (Real.exp (C*H))*
        ENNReal.ofReal b*ENNReal.ofReal t*ENNReal.ofReal ((W:ℝ)^d) by
          unfold A
          rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (Real.exp_nonneg _)]]
      ac_rfl

set_option maxHeartbeats 4200000 in
theorem exists_crossoverBulkAngularSector_relative_le (k : ℕ) {δ c G H : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0<c) (hcδ : c≤δ/36) (hG : 0≤G) (hH : 0<H) :
    ∃ q A B W₀ : ℝ, 0<q ∧ 0<A ∧ 0<B ∧ 1≤W₀ ∧
      ∀ (n W : ℕ) (q₀ : ℝ), 0≤q₀ → q₀≤1-δ → 3≤n+1 →
      W₀≤(W:ℝ) → (n+1:ℝ)≤H*W → ∀ (D : Finset J[n]), ∀ q' : ℝ, 0<q' → q'≤q →
      (∫⁻ x : Fin n→U[k], crossoverBulkClosedAngularCutWeight D W q₀ c q' G (fun _ ↦ q') x
        ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))) ≤
        ENNReal.ofReal (A*(W:ℝ)^Fintype.card K[k]*(B*Real.exp (-(c*q'/4)*(W:ℝ)))^D.card) *
          ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) n q₀ (W:ℝ)) := by
  obtain ⟨q₁,A₁,W₁,hq₁,hA₁,hW₁,H₁⟩ := exists_crossoverBulkIntactAngularMass_relative_le k
    hδ hδ₁ hc hcδ hG hH
  obtain ⟨q₂,A₂,B,W₂,hq₂,hA₂,hB,_,H₂⟩ :=
    exists_crossoverBulkAngularCutSector_relative_le k hδ hδ₁ hc hG hH
  refine ⟨min q₁ q₂,max A₁ A₂,B,max W₁ W₂,lt_min hq₁ hq₂,
    hA₁.trans_le (le_max_left _ _),hB,hW₁.trans (le_max_left _ _),?_⟩
  intro n W q₀ hq₀ hBulk hN hW hAspect D q' hq' hq
  by_cases hn : D.Nonempty
  · refine (H₂ n W q₀ hq₀ hBulk hN ((le_max_right _ _).trans hW) hAspect
      D hn q' hq' (hq.trans (min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _
  · have he : D=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst D
    have hSet : crossoverCompactClosedAngularCutSector (k:=k) (∅ : Finset J[n]) q' (fun _ ↦ q') =
        crossoverCompactClosedAngularCutSector ∅ q' (fun _ ↦ 0) := by
      ext x
      simp [crossoverCompactClosedAngularCutSector]
    simp only [Finset.card_empty,pow_zero,mul_one]
    have hPoint (x : Fin n→U[k]) :
        crossoverBulkClosedAngularCutWeight ∅ W q₀ c q' G (fun _ ↦ q') x =
        crossoverBulkClosedAngularCutWeight ∅ W q₀ c q' G (fun _ ↦ 0) x := by
      unfold crossoverBulkClosedAngularCutWeight
      rw [hSet]
    simp_rw [hPoint]
    refine (H₁ n W q₀ hq₀ hBulk hN ((le_max_left _ _).trans hW) hAspect
      q' (hq.trans (min_le_left _ _))).trans ?_
    gcongr
    exact le_max_left _ _

end NHBandPoisson
