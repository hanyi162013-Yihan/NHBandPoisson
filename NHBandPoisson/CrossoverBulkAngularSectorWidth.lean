module

public import NHBandPoisson.CrossoverBulkAngularHeightSectorMass
public import NHBandPoisson.CrossoverBulkAngularVolumeWidth

/-! Express the angular defect bound in the full width and absorb the
polynomial cost from the marked spatial rows. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

set_option maxHeartbeats 2300000 in
theorem exists_crossoverBulkAngularHeightSector_fullWidth_le (k p : ℕ) {δ c G H : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0<c) (hcδ : c≤δ/36) (hG : 0≤G) (hH : 0<H) :
    ∃ q A B W₀ : ℝ,0<q ∧ 0<A ∧ 0<B ∧ 1≤W₀ ∧
      ∀ (l n : ℕ) (q₀ : ℝ),0≤q₀ → q₀≤1-δ → 3≤l+1 → k+1≤n → W₀≤(n:ℝ) →
        (l+1:ℝ)≤H*((k+1+n:ℕ):ℝ) →
      ∀ (D : Finset J[l]) (q' P : ℝ),0<q' → q'≤q → 0<P →
      let W : ℝ := (k+1+n:ℕ)
      let S := {Y : J[l]→U[k] | crossoverCompactAngularDefectSet q' (ginibreRingAngularIncrement Y)=D}
      let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
      let f (Y : J[l]→U[k]) := ENNReal.ofReal (crossoverBulkOrdinaryIntactAngularWeight
        (crossoverCompactDamagedPairSet D) n q₀ c Y*Real.exp (G*∑ i,ginibreRingAngularGap Y i))
      ENNReal.ofReal ((P*W^p)^D.card)*(∫⁻ Y in S,f Y ∂μ) ≤
        ENNReal.ofReal (A*W^Fintype.card K[k]*(B*P*W^p*Real.exp (-(c*q'/8)*W))^D.card)*
          ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) l q₀ W) := by
  obtain ⟨q,A,B,W₀,hq,hA,hB,hW₀,HS⟩ :=
    exists_crossoverBulkAngularHeightSector_relative_le k hδ hδ₁ hc hcδ hG (show 0<2*H by positivity)
  let K₀ := Real.exp ((k+1:ℝ)^3*H)
  refine ⟨q,A*K₀,B,W₀,hq,by unfold K₀; positivity,hB,hW₀,?_⟩
  intro l n q₀ hq₀ hBulk hL hn hW₀' hAspect D q' P hq' hq'q hP W S μ f
  have hW : 0<W := by unfold W; positivity
  have hnW : (n:ℝ)≤W := by
    unfold W
    exact_mod_cast (Nat.le_add_left n (k+1))
  have hWn : W≤2*n := by
    unfold W
    push_cast
    have hh : (k+1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    linarith only [hh]
  have hAspect' : (l+1:ℝ)≤2*H*n := by
    exact hAspect.trans ((mul_le_mul_of_nonneg_left hWn hH.le).trans_eq (by ring))
  have hA' := HS l n q₀ hq₀ hBulk hL hW₀' hAspect' D q' hq' hq'q
  have hVol := ginibreAngularGaussianVolume_minorWidth_le k l n hδ hδ₁ hq₀ hBulk hH.le hn hAspect
  have hRate : Real.exp (-(c*q'/4)*(n:ℝ))≤Real.exp (-(c*q'/8)*W) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hWn (show 0≤c*q'/8 by positivity)
    linarith only [h]
  have hPoly : A*(n:ℝ)^Fintype.card K[k]*(B*Real.exp (-(c*q'/4)*(n:ℝ)))^D.card ≤
      A*W^Fintype.card K[k]*(B*Real.exp (-(c*q'/8)*W))^D.card := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnW _) hA.le)
      (pow_le_pow_left₀ (mul_nonneg hB.le (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_left hRate hB.le) _) (by positivity) (by positivity)
  refine (mul_le_mul' le_rfl (hA'.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal hPoly) (ENNReal.ofReal_le_ofReal hVol)))).trans_eq ?_
  let u := (P*W^p)^D.card
  let v := A*W^Fintype.card K[k]*(B*Real.exp (-(c*q'/8)*W))^D.card
  let V := ginibreAngularGaussianVolume (k+1) l q₀ W
  change ENNReal.ofReal u*(ENNReal.ofReal v*ENNReal.ofReal (K₀*V)) = _
  have hu : 0≤u := by unfold u; positivity
  have hv : 0≤v := by unfold v; positivity
  have hK₀ : 0≤K₀ := Real.exp_nonneg _
  rw [ENNReal.ofReal_mul hK₀,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hu,
    ← ENNReal.ofReal_mul (mul_nonneg hu hv)]
  congr 2
  unfold u v
  calc
    _ = A*K₀*W^Fintype.card K[k]*
        ((P*W^p)^D.card*(B*Real.exp (-(c*q'/8)*W))^D.card) := by ring
    _ = _ := by
      rw [← mul_pow]
      congr 2
      ring

end NHBandPoisson
