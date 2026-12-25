module

public import NHBandPoisson.CrossoverCompactHeatGaussianDensity
public import NHBandPoisson.GinibreCayleyHaarConstant
public import NHBandPoisson.GinibreStandardGaussianVolume

/-! The rescaling of the compact heat chart changes Lebesgue measure
by exactly the factor that gives the standard Gaussian density. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => (Fin k×Fin k)
local notation "V" => (I→ℝ)

private theorem card_filter_diagonal (k : ℕ) :
    ((Finset.univ : Finset (Fin k×Fin k)).filter (fun p ↦ p.1=p.2)).card=k := by
  let e : Fin k ↪ Fin k×Fin k := ⟨fun i ↦ (i,i),fun _ _ h ↦ congrArg Prod.fst h⟩
  have h : (Finset.univ : Finset (Fin k×Fin k)).filter (fun p ↦ p.1=p.2) =
      (Finset.univ : Finset (Fin k)).map e := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h
      exact ⟨i,by change (i,i)=(i,j); rw [h]⟩
    · rintro ⟨a,ha⟩
      exact (congrArg Prod.fst ha).symm.trans (congrArg Prod.snd ha)
  rw [h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem prod_crossoverCompactFrobeniusWeight (k : ℕ) :
    (∏ p : Fin k×Fin k,crossoverCompactFrobeniusWeight p) =
      ((2:ℝ)^(Fintype.card (FlagLowerEntry k)))⁻¹ := by
  let b := Fintype.card (FlagLowerEntry k)
  have hk := card_ginibreHermitianComponent k
  simp only [GinibreHermitianComponent,Fintype.card_sum,Fintype.card_fin] at hk
  have hCard :
      ((Finset.univ : Finset (Fin k×Fin k)).filter (fun p ↦ p.1≠p.2)).card=2*b := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k×Fin k))) (fun p ↦ p.1=p.2)
    rw [card_filter_diagonal,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
    change k+(b+b)=k*k at hk
    change k+((Finset.univ : Finset (Fin k×Fin k)).filter (fun p ↦ p.1≠p.2)).card=k*k at h
    omega
  unfold crossoverCompactFrobeniusWeight
  rw [Finset.prod_ite,Finset.prod_const_one,one_mul,Finset.prod_const,hCard,
    inv_pow,pow_mul,Real.sq_sqrt (by norm_num)]

theorem prod_crossoverCompactHeatCoordinates_weights (k : ℕ) (t : ℝ) :
    (∏ p : Fin k×Fin k,crossoverCompactFrobeniusWeight p*Real.sqrt t) =
      ((2:ℝ)^(Fintype.card (FlagLowerEntry k)))⁻¹*(Real.sqrt t)^(k*k) := by
  rw [Finset.prod_mul_distrib,prod_crossoverCompactFrobeniusWeight,Finset.prod_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin]

theorem crossoverCompactHeatCoordinateVolume_mul_prefactor (k : ℕ) {t : ℝ} (ht : 0<t) :
    (∏ p : Fin k×Fin k,crossoverCompactFrobeniusWeight p*Real.sqrt t) *
      (ginibreNormalizedExponentialDensity (k:=k) 0).toReal*ginibreHeatGaussianPrefactor k t =
      ((Real.sqrt (2*Real.pi))⁻¹)^(k*k) := by
  let b := Fintype.card (FlagLowerEntry k)
  let c := ginibreFlatCompactVolumeConstant k
  let D := (ginibreNormalizedExponentialDensity (k:=k) 0).toReal
  let s := Real.sqrt t
  let a := Real.sqrt (2*Real.pi)
  have hs : 0<s := Real.sqrt_pos.mpr ht
  have ha : 0<a := by unfold a; positivity
  have hc : 0<c := by unfold c ginibreFlatCompactVolumeConstant; positivity
  have hD : D/(2:ℝ)^b=c := ginibreNormalizedExponentialDensity_zero_eq_flatCompactConstant k
  have he : (2*Real.pi*t)^((k:ℝ)^2/2)=(a*s)^(k*k) := by
    unfold a s
    rw [← Real.sqrt_mul (by positivity : (0:ℝ)≤2*Real.pi),Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast (by positivity : 0≤2*Real.pi*t)]
    push_cast
    congr 1
    ring
  rw [prod_crossoverCompactHeatCoordinates_weights,ginibreHeatGaussianPrefactor_eq_haarVolume k t ht,he]
  change ((2:ℝ)^b)⁻¹*s^(k*k)*D*(c*(a*s)^(k*k))⁻¹=(a⁻¹)^(k*k)
  have h : ((2:ℝ)^b)⁻¹*s^(k*k)*D = c*s^(k*k) := by rw [←hD,div_eq_mul_inv]; ring
  rw [h,mul_pow,inv_pow]
  field_simp [ha.ne',hc.ne',hs.ne']

theorem map_crossoverCompactHeatCoordinates_volume {t : ℝ} (ht : 0<t) :
    (volume : Measure V).map (crossoverCompactHeatCoordinates t) =
      ENNReal.ofReal ((∏ p : I,crossoverCompactFrobeniusWeight p*Real.sqrt t)⁻¹) • volume := by
  let w (p : I) := crossoverCompactFrobeniusWeight p*Real.sqrt t
  let A := Matrix.diagonal w
  have hw (p : I) : 0<w p := by
    unfold w crossoverCompactFrobeniusWeight
    split_ifs <;> positivity
  have hA : 0<A.det := by dsimp only [A]; rw [Matrix.det_diagonal]; exact Finset.prod_pos fun p _ ↦ hw p
  have hMap : crossoverCompactHeatCoordinates (k:=k) t = Matrix.toLin' A := by
    funext x p
    change crossoverCompactFrobeniusWeight p*(Real.sqrt t*x p)=(A*ᵥ x) p
    dsimp only [A]
    rw [Matrix.mulVec_diagonal]
    dsimp only [w]
    ring
  rw [hMap,Real.map_matrix_volume_pi_eq_smul_volume_pi hA.ne',
    abs_of_nonneg (inv_nonneg.mpr hA.le),Matrix.det_diagonal]

end NHBandPoisson
