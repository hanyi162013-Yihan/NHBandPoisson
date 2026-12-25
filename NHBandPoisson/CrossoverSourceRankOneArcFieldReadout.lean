module

public import NHBandPoisson.CrossoverSourceCompactOrbitalWeight
public import NHBandPoisson.CrossoverClosedTangentStatePath
public import NHBandPoisson.CrossoverArcPhysicalLogReference
public import NHBandPoisson.GinibreRankOneUnitaryCircle

/-! At rank one the exponential log mass and the complex unitary entry
give the two arc fields continuously, with no choice of angular lift. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate BigOperators

namespace NHBandPoisson

local notation "State" => (C(unitInterval,Fin 1→ℝ)×C(unitInterval,Fin 1→Fin 1→ℂ))
local notation "E" => EuclideanSpace ℂ (Fin 1 × Fin 1)
local notation "Path" => C(unitInterval,E)
local notation "PC" => C(unitInterval,ℂ)
local notation "G" => ComplexUnitary (Fin 1)

def crossoverSourceRankOneDoubledLog : C((Fin 1→ℝ),ℂ) :=
  ⟨fun x ↦ (2:ℂ)*(x 0:ℂ),(Complex.continuous_ofReal.comp (continuous_apply 0)).const_mul _⟩

def crossoverSourceRankOneUnitaryEntry : C(E,ℂ) :=
  ⟨fun x ↦ (crossoverSourceCompactMatrixDecode 1 x) 0 0,
    (continuous_apply 0).comp ((continuous_apply 0).comp (crossoverSourceCompactMatrixDecode 1).continuous)⟩

def crossoverSourceRankOneConj : C(ℂ,ℂ) :=
  ⟨conj,Complex.continuous_conj⟩

def crossoverSourceRankOneArcFields (x : State×Path) : PC×PC :=
  let b := crossoverSourceRankOneDoubledLog.comp x.1.1
  let u := crossoverSourceRankOneUnitaryEntry.comp x.2
  (crossoverComplexExpPath b * crossoverSourceRankOneConj.comp u,
    u * crossoverComplexExpPath (-b))

theorem continuous_crossoverSourceRankOneArcFields : Continuous crossoverSourceRankOneArcFields := by
  let b := fun x : State×Path ↦ crossoverSourceRankOneDoubledLog.comp x.1.1
  let u := fun x : State×Path ↦ crossoverSourceRankOneUnitaryEntry.comp x.2
  have hb : Continuous b := crossoverSourceRankOneDoubledLog.continuous_postcomp.comp
    (continuous_fst.comp continuous_fst)
  have hu : Continuous u := crossoverSourceRankOneUnitaryEntry.continuous_postcomp.comp continuous_snd
  exact ((continuous_crossoverComplexExpPath.comp hb).mul
    (crossoverSourceRankOneConj.continuous_postcomp.comp hu)).prodMk
    (hu.mul (continuous_crossoverComplexExpPath.comp hb.neg))

theorem crossoverSourceRankOneArcFields_apply (x : State×Path) (s : unitInterval) :
    let z := (crossoverSourceCompactMatrixDecode 1 (x.2 s)) 0 0
    let m := Complex.exp (2*(x.1.1 s 0:ℂ))
    ((crossoverSourceRankOneArcFields x).1 s,(crossoverSourceRankOneArcFields x).2 s)=
      (m*conj z,z/m) := by
  dsimp only
  change (_, (crossoverSourceCompactMatrixDecode 1 (x.2 s)) 0 0*
    Complex.exp (-(2*(x.1.1 s 0:ℂ))))=_
  rw [Complex.exp_neg,div_eq_mul_inv]
  rfl

theorem crossoverSourceRankOne_prefix_eq_angularScalar {l : ℕ}
    (γ : Fin (l+1)→G) (y : Fin (l+1)→ℝ)
    (hγ : ∀ i,(γ i).val 0 0=Complex.exp ((y i:ℂ)*Complex.I)) (i : Fin (l+1)) :
    (ginibreGroupIntervalProduct γ 0 i.val).val 0 0=crossoverRankOneAngularScalar y i := by
  let e : G→*ℂ := Circle.coeHom.comp ginibreRankOneUnitaryCircle.toMonoidHom
  let hL : i.val≤l+1 := i.isLt.le
  have hSum : (∑ j : Fin i.val,y (Fin.castLE hL j))=cyclicPrefixValues y i := by
    unfold cyclicPrefixValues
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · exact fun j _ ↦ Finset.mem_range.mpr j.isLt
    · exact fun _ _ _ _ h ↦ Fin.ext h
    · intro k hk
      exact ⟨⟨k,Finset.mem_range.mp hk⟩,Finset.mem_univ _,rfl⟩
    · intro j _
      rw [dite_eq_left (j.isLt.trans i.isLt)]
      rfl
  change e (ginibreGroupIntervalProduct γ 0 i.val)=_
  rw [ginibreGroupIntervalProduct_prefix γ hL,ginibreOrderedFinProduct,
    map_list_prod,List.map_ofFn,List.prod_ofFn]
  simp_rw [Function.comp_apply,show ∀ j : Fin (l+1),e (γ j)=Complex.exp ((y j:ℂ)*Complex.I) from hγ]
  rw [← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum,hSum,crossoverRankOneAngularScalar_eq_exp]

def crossoverSourceRankOneDecodedAngles {l : ℕ} (γ : Fin (l+1)→G) : Fin (l+1)→ℝ :=
  fun i ↦ Complex.arg ((γ i).val 0 0)

theorem crossoverSourceRankOne_prefix_eq_decodedAngles {l : ℕ}
    (γ : Fin (l+1)→G) (i : Fin (l+1)) :
    (ginibreGroupIntervalProduct γ 0 i.val).val 0 0=
      crossoverRankOneAngularScalar (crossoverSourceRankOneDecodedAngles γ) i := by
  apply crossoverSourceRankOne_prefix_eq_angularScalar
  intro j
  have h := Complex.norm_mul_exp_arg_mul_I ((γ j).val 0 0)
  rw [norm_ginibreRankOneUnitary_entry,Complex.ofReal_one,one_mul] at h
  exact h.symm

set_option maxHeartbeats 7000000 in
theorem det_crossoverArcIdealForwardPhysicalBorder_eq_sourceGridFields {l : ℕ}
    (x : GinibreHermitianComponent 1→RingIncrements (l+1)) (γ : Fin (l+1)→G)
    (y : Fin (l+1)→ℝ) (d : ℝ) (t : ℂ)
    (hPrefix : ∀ i : Fin (l+1), (ginibreGroupIntervalProduct γ 0 i.val).val 0 0=
      crossoverRankOneAngularScalar y i) :
    let b := (x (.inl 0)).val
    let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
    let δ := 1/((l+1:ℕ):ℂ)
    let r := -t/δ
    let s := -((3/2:ℂ)*conj t)/δ
    let f := crossoverSourceRankOneArcFields
      (crossoverClosedTangentStatePath 1 l x,crossoverCompactBridgeInterpolatedPath l γ)
    (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y g t).det/(3/2:ℂ)=
      crossoverArcSampledPathBorder r s d f l := by
  intro b g δ r s f
  let Z := (∑ j,Real.exp (cyclicPrefixValues b j))/((l+1:ℕ):ℝ)
  let c := (Z:ℂ)⁻¹
  have hSum : 0<∑ j,Real.exp (cyclicPrefixValues b j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ : (Z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (div_pos hSum (by positivity)).ne'
  have hδ : δ≠0 := one_div_ne_zero (by exact_mod_cast (Nat.succ_ne_zero l))
  have hCouple : r*s≠0 ∨ (r=0 ∧ s=0) := by
    by_cases ht : t=0
    · exact Or.inr (by simp [r,s,ht])
    · have ht' : conj t≠0 := (map_ne_zero (starRingEnd ℂ)).mpr ht
      exact Or.inl (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr ht) hδ)
        (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) ht')) hδ))
  have hFields (i : Fin (l+1)) :
      ((c • f.1) (quadraticRingSiteTime i),(c⁻¹ • f.2) (quadraticRingSiteTime i))=
      ((crossoverRankOnePhysicalMass b i:ℂ)*conj (crossoverRankOneAngularScalar y i),
        crossoverRankOneAngularScalar y i/(crossoverRankOnePhysicalMass b i:ℂ)) := by
    let u := quadraticRingSiteTime i
    have hTime : u=crossoverGridEndpoint l i.castSucc := by
      apply Subtype.ext
      change (i.val:ℝ)/((l+1:ℕ):ℝ)=(i.val:ℝ)/(l+1:ℝ)
      rw [Nat.cast_succ]
    have hB : (2:ℂ)*((crossoverClosedTangentStatePath 1 l x).1 u 0:ℂ)=
        ((cyclicPrefixValues b i:ℝ):ℂ) := by
      have h : (2:ℝ)*ringIncrementPathReadout (l+1) (1/2) (x (.inl 0)) u=
          cyclicPrefixValues b i := by
        rw [show u=quadraticRingSiteTime i from rfl,ringIncrementPathReadout_at_site,
          cyclicPrefixValues_eq_sum_prefixBonds]
        ring
      exact_mod_cast h
    have hU : (crossoverSourceCompactMatrixDecode 1 (crossoverCompactBridgeInterpolatedPath l γ u)) 0 0=
        crossoverRankOneAngularScalar y i := by
      rw [hTime,crossoverCompactBridgeInterpolatedPath_at_grid]
      exact hPrefix i
    have hF : (crossoverRankOnePhysicalMass b i:ℂ)=Complex.exp ((cyclicPrefixValues b i:ℝ):ℂ)/(Z:ℂ) := by
      unfold crossoverRankOnePhysicalMass
      rw [Complex.ofReal_div,Complex.ofReal_exp]
    have h := crossoverSourceRankOneArcFields_apply
      (crossoverClosedTangentStatePath 1 l x,crossoverCompactBridgeInterpolatedPath l γ) u
    dsimp only at h
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    rw [show f.1 u=_ from congrArg Prod.fst h,show f.2 u=_ from congrArg Prod.snd h,hF,hB,hU]
    apply Prod.ext
    · dsimp only [c]
      rw [div_eq_mul_inv]
      ring
    · dsimp only [c]
      rw [inv_inv]
      simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
      ring
  have h := det_crossoverArcIdealForwardPhysicalBorder_eq_sampledFields b y d t
    (c • f.1,c⁻¹ • f.2) hFields
  change _=crossoverArcSampledPathBorder r s d f l
  exact h.trans (crossoverArcSampledPathBorder_inverseFieldGauge r s c hCouple
    (inv_ne_zero hZ) d f l)

end NHBandPoisson
