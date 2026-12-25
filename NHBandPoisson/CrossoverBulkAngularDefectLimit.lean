module

public import NHBandPoisson.CrossoverBulkAngularDefectRelative
public import NHBandPoisson.CrossoverDefectSetSum

/-! The angular exterior majorant vanishes in the moving-bulk units,
even with a fixed polynomial price at each damaged step. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

def crossoverBulkAngularExteriorMass (k n W : ℕ) (q₀ c q G m : ℝ) : ℝ≥0∞ :=
  ∑ D ∈ (Finset.univ : Finset J[n]).powerset.erase ∅, ENNReal.ofReal (m^D.card) *
    ∫⁻ x : Fin n→U[k], crossoverBulkClosedAngularCutWeight D W q₀ c q G (fun _ ↦ q) x
      ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))

theorem exists_crossoverBulkAngularExteriorMass_le (k : ℕ) {δ c G H : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0<c) (hG : 0≤G) (hH : 0<H) :
    ∃ q A B W₀ : ℝ,0<q ∧ 0<A ∧ 0<B ∧ 1≤W₀ ∧
      ∀ (n W : ℕ) (q₀ : ℝ),0≤q₀ → q₀≤1-δ → 3≤n+1 → W₀≤(W:ℝ) → (n+1:ℝ)≤H*W →
      ∀ q' : ℝ,0<q' → q'≤q → ∀ m : ℝ,0≤m →
      crossoverBulkAngularExteriorMass k n W q₀ c q' G m ≤
        ENNReal.ofReal (A*(W:ℝ)^Fintype.card K[k]*
          crossoverDefectSetSum (n+1) (m*B*Real.exp (-(c*q'/4)*(W:ℝ)))) *
        ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) n q₀ (W:ℝ)) := by
  obtain ⟨q,A,B,W₀,hq,hA,hB,hW₀,Hsector⟩ :=
    exists_crossoverBulkAngularCutSector_relative_le k hδ hδ₁ hc hG hH
  refine ⟨q,A,B,W₀,hq,hA,hB,hW₀,?_⟩
  intro n W q₀ hq₀ hBulk hL hW hAspect q' hq' hq'q m hm
  let Z := ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) n q₀ (W:ℝ))
  let P := A*(W:ℝ)^Fintype.card K[k]
  let u := B*Real.exp (-(c*q'/4)*(W:ℝ))
  let S := (Finset.univ : Finset J[n]).powerset.erase ∅
  have hP : 0≤P := by unfold P; positivity
  have hu : 0≤u := by unfold u; positivity
  have h (D : Finset J[n]) (hD : D∈S) :
      ENNReal.ofReal (m^D.card) * (∫⁻ x : Fin n→U[k],
        crossoverBulkClosedAngularCutWeight D W q₀ c q' G (fun _ ↦ q') x
          ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))) ≤
      ENNReal.ofReal (P*(m*u)^D.card)*Z := by
    refine (mul_le_mul' le_rfl (Hsector n W q₀ hq₀ hBulk hL hW hAspect D
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hD).1) q' hq' hq'q)).trans_eq ?_
    change ENNReal.ofReal (m^D.card)*(ENNReal.ofReal (P*u^D.card)*Z)=_
    rw [← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hm _),mul_pow]
    congr 2
    ring
  unfold crossoverBulkAngularExteriorMass
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hP (pow_nonneg (mul_nonneg hm hu) _)),
    ← Finset.mul_sum]
  change ENNReal.ofReal (P*crossoverDefectSetSum (n+1) (m*u))*Z = _
  simp only [P,u,Z,mul_assoc]

set_option maxHeartbeats 4200000 in
theorem exists_tendsto_crossoverBulkAngularExteriorMass_div (k : ℕ) {δ c G H : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0<c) (hG : 0≤G) (hH : 0<H)
    (n W : ℕ→ℕ) (hW : Tendsto W atTop atTop) (q₀ : ℕ→ℝ)
    (hBulk : ∀ᶠ j in atTop,0≤q₀ j ∧ q₀ j≤1-δ)
    (hL : ∀ᶠ j in atTop,3≤n j+1) (hAspect : ∀ᶠ j in atTop,(n j+1:ℝ)≤H*W j) :
    ∃ q : ℝ,0<q ∧ ∀ q' : ℝ,0<q' → q'≤q → ∀ {B K : ℝ},0≤B → 0≤K → ∀ (p s : ℕ),
      Tendsto (fun j ↦ ENNReal.ofReal ((W j:ℝ)^p*Real.exp (B*Real.sqrt (W j))) *
        (crossoverBulkAngularExteriorMass k (n j) (W j) (q₀ j) c q' G ((K*(W j:ℝ))^s) /
          ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) (n j) (q₀ j) (W j:ℝ)))) atTop (𝓝 0) := by
  obtain ⟨q,C,D,W₀,hq,hC,hD,hW₀,Hmass⟩ :=
    exists_crossoverBulkAngularExteriorMass_le k hδ hδ₁ hc hG hH
  refine ⟨q,hq,?_⟩
  intro q' hq' hq'q B K hB hK p s
  let w (j : ℕ) : ℝ := W j
  let L (j : ℕ) := n j+1
  let d := Fintype.card K[k]
  let K₀ := max 1 K * max 1 D
  let β := c*q'/4
  have hβ : 0<β := by unfold β; positivity
  have hK₀ : 1≤K₀ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hw : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hAspect' : ∀ᶠ j in atTop,(L j:ℝ)≤H*w j := by
    simpa only [L,w,Nat.cast_add,Nat.cast_one] using hAspect
  have hLim := tendsto_crossoverDefectSetSum_weighted w L hw hH.le hB
    ((zero_le_one : (0:ℝ)≤1).trans hK₀) hβ hAspect' (p+d) (s+1)
  let f (j : ℕ) := w j^(p+d)*Real.exp (B*Real.sqrt (w j))*
    crossoverDefectSetSum (L j) ((K₀*w j)^(s+1)*Real.exp (-β*w j))
  have hLim' : Tendsto (fun j ↦ ENNReal.ofReal (C*f j)) atTop (𝓝 0) := by
    have ht : Tendsto (fun j ↦ C*f j) atTop (𝓝 (0:ℝ)) := by
      simpa only [f,mul_zero] using hLim.const_mul C
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim'
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hBulk,hL,hAspect,hw.eventually_ge_atTop W₀] with j hq₀ hLj hAj hWj
  have hw₁ : 1≤w j := hW₀.trans hWj
  have hw₀ : 0≤w j := zero_le_one.trans hw₁
  have hKD : K≤K₀ ∧ D≤K₀ := by
    unfold K₀
    exact ⟨(le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _)),
      (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))⟩
  have hStep : (K*w j)^s*D*Real.exp (-β*w j)≤(K₀*w j)^(s+1)*Real.exp (-β*w j) := by
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hK hw₀)
      (mul_le_mul_of_nonneg_right hKD.1 hw₀) s)
      (hKD.2.trans (le_mul_of_one_le_right (by positivity) hw₁)) hD.le (by positivity)
  have hSum : crossoverDefectSetSum (L j) ((K*w j)^s*D*Real.exp (-β*w j))≤
      crossoverDefectSetSum (L j) ((K₀*w j)^(s+1)*Real.exp (-β*w j)) :=
    Finset.sum_le_sum fun S _ ↦ pow_le_pow_left₀ (by positivity) hStep S.card
  have hBound := ENNReal.div_le_of_le_mul (Hmass (n j) (W j) (q₀ j) hq₀.1 hq₀.2
    hLj hWj hAj q' hq' hq'q ((K*w j)^s) (by positivity))
  refine (mul_le_mul' le_rfl hBound).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change w j^p*Real.exp (B*Real.sqrt (w j))*
      (C*w j^d*crossoverDefectSetSum (L j) ((K*w j)^s*D*Real.exp (-β*w j))) ≤ C*f j
  unfold f
  rw [pow_add]
  let C₀ := C*(w j^p*w j^d*Real.exp (B*Real.sqrt (w j)))
  calc
    _ = C₀*crossoverDefectSetSum (L j) ((K*w j)^s*D*Real.exp (-β*w j)) := by unfold C₀; ring
    _ ≤ C₀*crossoverDefectSetSum (L j) ((K₀*w j)^(s+1)*Real.exp (-β*w j)) :=
      mul_le_mul_of_nonneg_left hSum (by unfold C₀; positivity)
    _ = _ := by unfold C₀; ring


end NHBandPoisson
