module

public import NHBandPoisson.CrossoverBulkAngularSectorPrefactor
public import NHBandPoisson.CrossoverBulkMixedRadialCoarea

/-! The ordinary factors of a mixed polar sector use one Wishart mass
and one scalar bulk exponential per site. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "Node" => (F×F→Fin ((k+1)*(k+1)+1))

theorem enorm_finset_prod_complex {ι : Type*} (S : Finset ι) (f : ι→ℂ) :
    ‖∏ i∈S,f i‖ₑ=∏ i∈S,‖f i‖ₑ := by
  rw [← ofReal_norm,norm_prod,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp only [ofReal_norm]

set_option maxHeartbeats 6200000 in
theorem crossoverBulkPolarSectorNormalization (n : ℕ) (z : F→ℂ) (s : ℂ) (Y : J→U)
    (g : Finset J) (e c : ℝ) :
    let w : ℝ := (k+1+n:ℕ)
    let a := Finset.univ \ g
    let q := ‖s‖^2
    let m := ginibreWishartTiltMass w (k+1) n
    ‖∏ i∈g,crossoverBulkRegularRadialSitePrefactor w n z Y i‖ₑ *
      (∏ i∈a,m * ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*e^2-c*(n:ℝ)*ginibreRingAngularGap Y i))) =
      m^(l+1) * ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*q*(l+1:ℝ))) *
        ENNReal.ofReal ((∏ i∈g,crossoverBulkCenteredRadialAngularSiteWeight n z s Y i) *
          Real.exp (w*(k+1:ℝ)*(e^2-q)*(a.card:ℝ)-c*(n:ℝ)*∑ i∈a,ginibreRingAngularGap Y i)) := by
  classical
  intro w a q m
  let b := w*(k+1:ℝ)*q
  let M₀ := m*ENNReal.ofReal (Real.exp b)
  let A (i : J) := crossoverBulkCenteredRadialAngularSiteWeight n z s Y i
  let B (i : J) := w*(k+1:ℝ)*(e^2-q)-c*(n:ℝ)*ginibreRingAngularGap Y i
  have hne : m≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _)
  have hGood (i : J) : ‖crossoverBulkRegularRadialSitePrefactor w n z Y i‖ₑ =
      M₀*ENNReal.ofReal (A i) := by
    unfold crossoverBulkRegularRadialSitePrefactor A M₀ crossoverBulkCenteredRadialAngularSiteWeight
    rw [← ofReal_norm,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,
      norm_pow,Complex.norm_exp,← ENNReal.ofReal_toReal hne,
      ← ENNReal.ofReal_mul (p:=m.toReal) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (p:=m.toReal*Real.exp b) (by positivity)]
    apply congrArg ENNReal.ofReal
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [Nat.cast_succ]
    let t := (ginibreRingRadialShift z Y i).trace.re
    have h : b+w*(t-(k+1:ℝ)*q)=w*t := by unfold b; ring
    change m.toReal*‖(ginibreRingRadialAngularFactor Y i).det‖^n*Real.exp (w*t) =
      (m.toReal*Real.exp b)*(‖(ginibreRingRadialAngularFactor Y i).det‖^n*Real.exp (w*(t-(k+1:ℝ)*q)))
    rw [← h,Real.exp_add]
    ring
  have hBad (i : J) : m * ENNReal.ofReal (Real.exp
      (w*(k+1:ℝ)*e^2-c*(n:ℝ)*ginibreRingAngularGap Y i)) = M₀*ENNReal.ofReal (Real.exp (B i)) := by
    have h : w*(k+1:ℝ)*e^2-c*(n:ℝ)*ginibreRingAngularGap Y i=b+B i := by unfold b B; ring
    rw [h,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _),← mul_assoc]
  rw [enorm_finset_prod_complex]
  simp_rw [hGood,hBad,Finset.prod_mul_distrib,Finset.prod_const]
  have hCard : g.card+a.card=l+1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ g)
    simpa only [a,Finset.card_univ,Fintype.card_fin,add_comm] using h
  have hA (i : J) : 0≤A i := by unfold A crossoverBulkCenteredRadialAngularSiteWeight; positivity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hA i),← ENNReal.ofReal_prod_of_nonneg
    (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum]
  have hB : (∑ i∈a,B i)=w*(k+1:ℝ)*(e^2-q)*(a.card:ℝ)-c*(n:ℝ)*∑ i∈a,ginibreRingAngularGap Y i := by
    unfold B
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    ring
  rw [hB,ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hA i)]
  calc
    _ = M₀^g.card*M₀^a.card*(ENNReal.ofReal (∏ i∈g,A i) *
        ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*(e^2-q)*(a.card:ℝ)-c*(n:ℝ)*∑ i∈a,ginibreRingAngularGap Y i))) :=
      by ac_rfl
    _ = _ := by
      rw [← pow_add,hCard]
      unfold M₀
      rw [mul_pow,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      unfold b
      push_cast
      rw [show (l+1:ℝ)*(w*(k+1:ℝ)*q)=w*(k+1:ℝ)*q*(l+1:ℝ) by ring]

theorem sum_enorm_crossoverBulkContourCoefficients_le (d : Finset J) (w : ℝ) (n : ℕ)
    (ξ : J→M) {ε : ℝ} (hε : 0≤ε)
    (hWeight : ∀ i∈d,(∑ t : Node,‖crossoverRadialContourGridWeight w n (ξ i) t‖)≤ε) :
    (∑ t : d→Node,‖∏ i : d,crossoverRadialContourGridWeight w n (ξ i.val) (t i)‖ₑ) ≤
      ENNReal.ofReal ε^d.card := by
  classical
  rw [show (∑ t : d→Node,‖∏ i : d,crossoverRadialContourGridWeight w n (ξ i.val) (t i)‖ₑ) =
      ENNReal.ofReal (∏ i : d,∑ t : Node,‖crossoverRadialContourGridWeight w n (ξ i.val) t‖) by
    simp_rw [← ofReal_norm,norm_prod]
    rw [Fintype.prod_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]]
  rw [← ENNReal.ofReal_pow hε]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_coe] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (fun i : d ↦ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun i _ ↦ hWeight i.val i.property)

end NHBandPoisson
