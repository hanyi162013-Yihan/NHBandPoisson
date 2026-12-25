module

public import NHBandPoisson.CrossoverCenterMixedFrameCoupling
public import NHBandPoisson.CrossoverSourcePositiveGaussianCoordinates
public import NHBandPoisson.CrossoverGaussianWeightedRows

/-! The trace of the unrestricted positive driver is exactly a
scalar cyclic Gaussian filter with the spectator variance. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Fin.CommRing Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => (F[k]×F[k])
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "Grid[" l "," k "]" => J[l]×P[k]→ℝ
local notation "γ[" l "]" => Measure.pi (fun _ : J[l] ↦ gaussianReal 0 1)
local notation "μ[" l "," k "]" => Measure.pi (fun _ : J[l]×P[k] ↦ gaussianReal 0 1)

def crossoverCenterGaussianDiagonalSum {k l : ℕ} (x : Grid[l,k]) (i : J[l]) : ℝ :=
  ∑ j : F[k],x (i,(j,j))

theorem measurable_crossoverCenterGaussianDiagonalSum (k l : ℕ) :
    Measurable (crossoverCenterGaussianDiagonalSum (k:=k) (l:=l)) :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_fun_sum _ fun _ _ ↦ measurable_pi_apply _

set_option maxHeartbeats 10500000 in
theorem map_crossoverCenterGaussianDiagonalSum (k l : ℕ) :
    μ[l,k].map crossoverCenterGaussianDiagonalSum =
      γ[l].map (fun z : J[l]→ℝ ↦ Real.sqrt (k+1:ℝ) • z) := by
  let a (p : P[k]) : ℝ := if p.1=p.2 then 1 else 0
  let f (x : Grid[l,k]) (p : P[k]) (i : J[l]) := x (i,p)
  let g (x : P[k]→J[l]→ℝ) := ∑ p,a p • x p
  have hF : MeasurePreserving f μ[l,k] (Measure.pi (fun _ : P[k] ↦ γ[l])) :=
    (measurePreserving_curry_const (I:=P[k]) (J:=J[l]) (gaussianReal 0 1)).comp
      (measurePreserving_piCongrLeft (fun _ : P[k]×J[l] ↦ gaussianReal 0 1)
        (Equiv.prodComm J[l] P[k]))
  have hG : Measurable g :=
    Finset.measurable_fun_sum _ fun p _ ↦ (measurable_pi_apply p).const_smul (a p)
  have hz : crossoverCenterGaussianDiagonalSum (k:=k) (l:=l)=g ∘ f := by
    funext x i
    simp only [crossoverCenterGaussianDiagonalSum,g,f,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Fintype.sum_prod_type,a,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have ha : (∑ p,a p^2)=(k+1:ℝ) := by
    simp only [Fintype.sum_prod_type,a,ite_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0),
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one]
  rw [hz,← Measure.map_map hG hF.measurable,hF.map_eq]
  simpa only [g,ha] using map_gaussianPi_weightedRows (I:=J[l]) a

theorem trace_re_crossoverSourceFilteredHermitian_eq_diagonalSum {k l : ℕ} (w : ℕ→ℝ)
    (x : Grid[l,k]) (i : J[l]) :
    (crossoverSourceFilteredHermitian (Finset.range (l+1)) w x i).trace.re =
      crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1)) w
        (crossoverCenterGaussianDiagonalSum x) i := by
  simp only [crossoverSourceFilteredHermitian,trace_re_crossoverCompactFrobeniusCoordinates,
    crossoverFilteredCoordinate,crossoverFilteredInnovation,crossoverCenterGaussianDiagonalSum,
    Finset.mul_sum]
  exact Finset.sum_comm

def crossoverCenterMixedUnrestrictedGaussian (l : ℕ) (W : ℝ) (x y : J[l]→ℝ) : ℂ :=
  crossoverCenterMixedFilteredLag crossoverCenterPhysicalMixedLag
    (fun i ↦ crossoverScalarARWeight 0 (l+1) i.val) (fun i ↦ (finRotate (l+1)).symm^i.val) W x y

theorem measurable_crossoverCenterMixedUnrestrictedGaussian (l : ℕ) (W : ℝ) :
    Measurable (fun z : (J[l]→ℝ)×(J[l]→ℝ) ↦ crossoverCenterMixedUnrestrictedGaussian l W z.1 z.2) := by
  unfold crossoverCenterMixedUnrestrictedGaussian crossoverCenterMixedFilteredLag
  fun_prop

theorem crossoverCenterMixedUnrestrictedGaussian_smul (l : ℕ) (W s : ℝ) (x y : J[l]→ℝ) :
    crossoverCenterMixedUnrestrictedGaussian l W (s • x) y =
      (s:ℂ)*crossoverCenterMixedUnrestrictedGaussian l W x y := by
  let w (i : J[l]) := (crossoverScalarARWeight 0 (l+1) i.val:ℂ)
  let e (i : J[l]) := (finRotate (l+1)).symm^i.val
  let a (i : J[l]) := crossoverCenterPhysicalMixedLag i
  let f (i : J[l]) := ∑ r : J[l], w r*(x (e r i):ℂ)
  have hF (i : J[l]) :
      (∑ r : J[l], w r*((s • x) (e r i):ℂ))=(s:ℂ)*f i := by
    change _=(s:ℂ)*(∑ r : J[l],w r*(x (e r i):ℂ))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    ring
  change ((∑ h : J[l], a h * ∑ i : J[l],
    (∑ r : J[l], w r*((s • x) (e r i):ℂ))*(y (i+h):ℂ))/(Real.sqrt W:ℂ)) = _
  rw [show crossoverCenterMixedUnrestrictedGaussian l W x y =
    (∑ h : J[l], a h*∑ i : J[l], f i*(y (i+h):ℂ))/(Real.sqrt W:ℂ) from rfl]
  simp only [hF]
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hInner : (∑ i : J[l], (s:ℂ)*f i*(y (i+h):ℂ)) =
      (s:ℂ)*∑ i : J[l], f i*(y (i+h):ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hInner]
  ring

set_option maxHeartbeats 8500000 in
theorem crossoverCenterMixedUnrestrictedGaussian_eq_massLag {k l : ℕ} (W : ℝ)
    (x : Grid[l,k]) (y : J[l]→ℝ) :
    crossoverCenterMixedUnrestrictedGaussian l W (crossoverCenterGaussianDiagonalSum x) y =
      ((Real.sqrt W)⁻¹:ℝ)*crossoverCenterMixedMassLag
        (crossoverSourceFilteredHermitian (Finset.range (l+1)) (crossoverScalarARWeight 0 (l+1)) x) y := by
  let w := crossoverScalarARWeight 0 (l+1)
  let b := crossoverCenterGaussianDiagonalSum x
  have hF (i : J[l]) : (∑ r : J[l], (w r.val:ℂ)*(b (((finRotate (l+1)).symm^r.val) i):ℂ))=
      (crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1)) w b i:ℂ) := by
    simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,crossoverFilteredInnovation]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun r ↦ w r*b (((finRotate (l+1)).symm^r) i)) (l+1)
  change (∑ h : J[l], crossoverCenterPhysicalMixedLag h*∑ i : J[l],
      (∑ r : J[l], (w r.val:ℂ)*(b (((finRotate (l+1)).symm^r.val) i):ℂ))*(y (i+h):ℂ)) /
      (Real.sqrt W:ℂ)=_
  simp only [hF,crossoverCenterMixedMassLag,trace_re_crossoverSourceFilteredHermitian_eq_diagonalSum]
  push_cast
  ring

private theorem crossoverCenterMixedUnrestrictedGaussian_filter_bound (l : ℕ) :
    (∑ j : J[l], |crossoverScalarARWeight 0 (l+1) j.val|)≤12 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ |crossoverScalarARWeight 0 (l+1) j|)]
  simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one,one_pow,div_one] using
    sum_abs_crossoverScalarARWeight_tail_le (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl
      (by norm_num) (Nat.succ_pos l) (Nat.zero_le (l+1))

set_option maxHeartbeats 4000000 in
theorem measureReal_crossoverCenterMixedUnrestrictedGrid_eq
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (k l : ℕ) (W ε : ℝ) (y : Ω→J[l]→ℝ) (hy : Measurable y) :
    let T := crossoverSourceFilteredHermitian (k:=k+1) (L:=l+1) (Finset.range (l+1))
      (crossoverScalarARWeight 0 (l+1))
    (ν.prod μ[l,k]).real
      {z : Ω×Grid[l,k] | ε<‖((Real.sqrt W)⁻¹:ℝ)*crossoverCenterMixedMassLag (T z.2) (y z.1)‖} =
    (ν.prod γ[l]).real {z : Ω×(J[l]→ℝ) | ε/Real.sqrt (k+1:ℝ)<
      ‖crossoverCenterMixedUnrestrictedGaussian l W z.2 (y z.1)‖} := by
  intro T
  let s := Real.sqrt (k+1:ℝ)
  have hs : 0<s := by unfold s; positivity
  let H : Ω×(J[l]→ℝ)→(J[l]→ℝ)×(J[l]→ℝ) := fun p ↦ (p.2,y p.1)
  have hH : Measurable H := measurable_snd.prodMk (hy.comp measurable_fst)
  let q : (J[l]→ℝ)×(J[l]→ℝ) → ℂ := fun u ↦ crossoverCenterMixedUnrestrictedGaussian l W u.1 u.2
  have hq : Measurable q := measurable_crossoverCenterMixedUnrestrictedGaussian l W
  let Q := q ∘ H
  let A : Set (Ω×(J[l]→ℝ)) := {p | ε<‖Q p‖}
  have hQ : Measurable Q := hq.comp hH
  have hA : MeasurableSet A := measurableSet_lt measurable_const hQ.norm
  let F : Ω×Grid[l,k]→Ω×(J[l]→ℝ) := Prod.map id (crossoverCenterGaussianDiagonalSum (k:=k) (l:=l))
  let G : Ω×(J[l]→ℝ)→Ω×(J[l]→ℝ) := Prod.map id (fun x ↦ s • x)
  have hFM : Measurable F := measurable_id.prodMap (measurable_crossoverCenterGaussianDiagonalSum k l)
  have hGM : Measurable G := measurable_id.prodMap (measurable_id.const_smul s)
  have hMap : (ν.prod μ[l,k]).map F=(ν.prod γ[l]).map G := by
    change (ν.prod μ[l,k]).map (Prod.map id crossoverCenterGaussianDiagonalSum)=
      (ν.prod γ[l]).map (Prod.map id (fun x ↦ s • x))
    have hScale : Measurable (fun x : J[l]→ℝ ↦ s • x) := measurable_id.const_smul s
    rw [← Measure.map_prod_map ν μ[l,k] measurable_id (measurable_crossoverCenterGaussianDiagonalSum k l),
      ← Measure.map_prod_map ν γ[l] measurable_id hScale, map_crossoverCenterGaussianDiagonalSum]
  have hPreF : F ⁻¹' A={z | ε<‖((Real.sqrt W)⁻¹:ℝ)*crossoverCenterMixedMassLag (T z.2) (y z.1)‖} := by
    ext z
    change ε<‖crossoverCenterMixedUnrestrictedGaussian l W
      (crossoverCenterGaussianDiagonalSum z.2) (y z.1)‖ ↔
      ε<‖((Real.sqrt W)⁻¹:ℝ)*crossoverCenterMixedMassLag (T z.2) (y z.1)‖
    rw [crossoverCenterMixedUnrestrictedGaussian_eq_massLag]
  have hPreG : G ⁻¹' A={z | ε/s<‖Q z‖} := by
    ext z
    change ε<‖crossoverCenterMixedUnrestrictedGaussian l W (s • z.2) (y z.1)‖ ↔ ε/s<‖Q z‖
    rw [crossoverCenterMixedUnrestrictedGaussian_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    change ε<s*‖Q z‖ ↔ ε/s<‖Q z‖
    rw [mul_comm s]
    exact (div_lt_iff₀ hs).symm
  change (ν.prod μ[l,k]).real _=(ν.prod γ[l]).real {z | ε/s<‖Q z‖}
  have hFM₀ : ((ν.prod μ[l,k]).map F) A=(ν.prod μ[l,k]) (F ⁻¹' A) :=
    Measure.map_apply hFM hA
  have hGM₀ : ((ν.prod γ[l]).map G) A=(ν.prod γ[l]) (G ⁻¹' A) :=
    Measure.map_apply hGM hA
  rw [← hPreG,← hPreF]
  exact congrArg ENNReal.toReal (hFM₀.symm.trans ((congrArg (fun μ : Measure (Ω×(J[l]→ℝ)) ↦ μ A) hMap).trans hGM₀))

set_option maxHeartbeats 4000000 in
theorem tendsto_measureReal_crossoverCenterMixedUnrestrictedGrid_norm_gt
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (y : ∀ n,Ω n→J[l n]→ℝ) (hy : ∀ n,Measurable (y n)) {B : ℝ}
    (hEnergy : ∀ᶠ n in atTop, Integrable (fun ω ↦ ∑ i,(y n ω i)^2) (ν n) ∧
      (∫ ω,∑ i,(y n ω i)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let T n := crossoverSourceFilteredHermitian (k:=k+1) (L:=l n+1) (Finset.range (l n+1))
      (crossoverScalarARWeight 0 (l n+1))
    Tendsto (fun n ↦ ((ν n).prod μ[l n,k]).real
      {z : Ω n×Grid[l n,k] | ε<‖((Real.sqrt (W n))⁻¹:ℝ)*crossoverCenterMixedMassLag (T n z.2) (y n z.1)‖})
      atTop (𝓝 0) := by
  intro T
  have hs : 0<Real.sqrt (k+1:ℝ) := by positivity
  obtain ⟨C,hC,H⟩ := exists_sum_norm_crossoverCenterPhysicalMixedLag_le
  have hCoeff : ∀ᶠ n in atTop, (∑ h : J[l n],‖crossoverCenterPhysicalMixedLag h‖)≤C :=
    (hl.eventually_ge_atTop 2).mono fun n hn ↦ H (l n) (by omega)
  have hFilter : ∀ᶠ n in atTop, (∑ j : J[l n], |crossoverScalarARWeight 0 (l n+1) j.val|)≤12 :=
    .of_forall fun n ↦ crossoverCenterMixedUnrestrictedGaussian_filter_bound (l n)
  have hQ : Tendsto (fun n ↦ ((ν n).prod γ[l n]).real {z : Ω n×(J[l n]→ℝ) |
      ε/Real.sqrt (k+1:ℝ)<‖crossoverCenterMixedUnrestrictedGaussian (l n) (W n) z.2 (y n z.1)‖}) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverCenterMixedFilteredLag_norm_gt ν l
      (fun n ↦ crossoverCenterPhysicalMixedLag (l:=l n))
      (fun n i ↦ crossoverScalarARWeight 0 (l n+1) i.val)
      (fun n i ↦ (finRotate (l n+1)).symm^i.val) W hW y hy hC.le hCoeff hFilter hEnergy (div_pos hε hs)
  exact hQ.congr fun n ↦ (measureReal_crossoverCenterMixedUnrestrictedGrid_eq (ν n) k (l n) (W n) ε
    (y n) (hy n)).symm

end NHBandPoisson
