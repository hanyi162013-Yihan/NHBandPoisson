module

public import NHBandPoisson.CrossoverArcPhysicalLogReference
public import NHBandPoisson.CrossoverArcBridgeMeshBorderZero
public import NHBandPoisson.CrossoverArcSampledPathTests

/-! At zero field the ideal border depends on a general spatial mark
through its squared modulus. The finite expression is a product of
two Riemann sums and admits moving path tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology ComplexConjugate BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "PC" => C(unitInterval,ℂ)

def crossoverArcZeroMarkedMeshReadout (n : ℕ) (g : ℝ→ℂ) (p : PC×PC) : ℂ :=
  let δ : ℂ := (1/(n+1:ℝ):ℝ)
  let t := crossoverArcMeshTime n
  (δ*∑ j∈Finset.range (n+1), (‖g (t j)‖^2:ℝ)*p.1 (projIcc 0 1 zero_le_one (t j)))*
    (δ*∑ j∈Finset.range (n+1), p.2 (projIcc 0 1 zero_le_one (t j)))

def crossoverArcZeroMarkedPathReadout (g : ℝ→ℂ) (p : PC×PC) : ℂ :=
  (∫ t in (0:ℝ)..1,(‖g t‖^2:ℝ)*p.1 (projIcc 0 1 zero_le_one t))*
    (∫ t in (0:ℝ)..1,p.2 (projIcc 0 1 zero_le_one t))

private theorem det_crossoverArcEulerReadout_zero (δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    (crossoverArcEulerReadout 0 0 δ p q n).det=
      (δ*∑ j∈Finset.range n,p j)*(δ*∑ j∈Finset.range n,q j) := by
  rw [← det_crossoverArcEulerCausalBorder,det_crossoverArcEulerCausalBorder_zero]

theorem crossoverArcZeroMarkedMeshReadout_eq_ideal {n : ℕ}
    (b y : Fin (n+1)→ℝ) (g : ℝ→ℂ) (x : P×P)
    (hLog : ∀ i,x.1 (quadraticRingSiteTime i)=cyclicPrefixValues b i)
    (hAngle : ∀ i,x.2 (quadraticRingSiteTime i)=cyclicPrefixValues y i) :
    let h (i : Fin (n+1)) := g (quadraticRingSiteTime i)
    (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y h 0).det/(3/2:ℂ)=
      crossoverArcZeroMarkedMeshReadout n g (crossoverArcLogAngleFields x) := by
  intro h
  let Z := (∑ i,Real.exp (cyclicPrefixValues b i))/((n+1:ℕ):ℝ)
  let c := (Z:ℂ)⁻¹
  let f := crossoverArcLogAngleFields x
  let t := crossoverArcMeshTime n
  let u j := projIcc 0 1 zero_le_one (t j)
  have hZ : (Z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr
    (div_pos (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty) (by positivity)).ne'
  have htval {j : ℕ} (hj : j∈Finset.range (n+1)) :
      (quadraticRingSiteTime (Fin.ofNat (n+1) j):ℝ)=t j := by
    change (((j%(n+1):ℕ):ℝ)/((n+1:ℕ):ℝ))=(j:ℝ)/(n+1)
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj),Nat.cast_succ]
  have ht {j : ℕ} (hj : j∈Finset.range (n+1)) :
      u j=quadraticRingSiteTime (Fin.ofNat (n+1) j) := by
    have h := crossoverArcMeshTime_mem n (Finset.mem_range.mp hj).le
    unfold u t
    rw [projIcc_of_mem zero_le_one h]
    exact Subtype.ext (htval hj).symm
  have hF (i : Fin (n+1)) :
      (crossoverRankOnePhysicalMass b i:ℂ)=Complex.exp (x.1 (quadraticRingSiteTime i):ℂ)*c := by
    rw [crossoverRankOnePhysicalMass,Complex.ofReal_div,Complex.ofReal_exp,hLog]
    rfl
  have hU (i : Fin (n+1)) :
      crossoverRankOneAngularScalar y i=Complex.exp ((x.2 (quadraticRingSiteTime i):ℂ)*Complex.I) := by
    rw [hAngle i,crossoverRankOneAngularScalar_eq_exp]
  have hFields (j : ℕ) (hj : j∈Finset.range (n+1)) :
      let i := Fin.ofNat (n+1) j
      (conj (h i)*h i*((crossoverRankOnePhysicalMass b i:ℂ)*conj (crossoverRankOneAngularScalar y i))) =
        c*((‖g (t j)‖^2:ℝ)*f.1 (u j)) ∧
      crossoverRankOneAngularScalar y i/(crossoverRankOnePhysicalMass b i:ℂ)=c⁻¹*f.2 (u j) := by
    intro i
    have hi : h i=g (t j) := congrArg g (htval hj)
    have h₁ := congrArg Prod.fst (crossoverArcLogAngleFields_apply x (u j))
    have h₂ := congrArg Prod.snd (crossoverArcLogAngleFields_apply x (u j))
    change f.1 (u j)=_ at h₁
    change f.2 (u j)=_ at h₂
    rw [hi,hF i,hU i,← ht hj,h₁,h₂]
    constructor
    · rw [mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      ring
    · rw [div_eq_mul_inv,_root_.mul_inv_rev,div_eq_mul_inv]
      ring
  have hE := det_crossoverArcIdealForwardPhysicalBorder_eq_euler b y h 0
  dsimp only at hE
  simp only [neg_zero,zero_div,map_zero,mul_zero] at hE
  rw [hE,det_crossoverArcEulerReadout_zero]
  have hS₁ := Finset.sum_congr rfl fun j hj ↦ (hFields j hj).1
  have hS₂ := Finset.sum_congr rfl fun j hj ↦ (hFields j hj).2
  rw [hS₁,hS₂,← Finset.mul_sum,← Finset.mul_sum]
  have hc : c≠0 := inv_ne_zero hZ
  have hδ : (1/((n+1:ℕ):ℂ))=(1/(n+1:ℝ):ℝ) := by push_cast; rfl
  unfold crossoverArcZeroMarkedMeshReadout
  rw [hδ]
  change _=((1/(n+1:ℝ):ℝ):ℂ)*(∑ j∈Finset.range (n+1),(‖g (t j)‖^2:ℝ)*f.1 (u j))*
    (((1/(n+1:ℝ):ℝ):ℂ)*(∑ j∈Finset.range (n+1),f.2 (u j)))
  rw [show ∀ a b c d : ℂ,a*(c*b)*(a*(c⁻¹*d))=(c*c⁻¹)*(a*b*(a*d)) by
    intro a b c d; ring, mul_inv_cancel₀ hc,one_mul]

theorem continuous_crossoverArcZeroMarkedMeshReadout (n : ℕ) (g : ℝ→ℂ) :
    Continuous (crossoverArcZeroMarkedMeshReadout n g) := by
  unfold crossoverArcZeroMarkedMeshReadout
  exact ((continuous_finsetSum _ fun j _ ↦ ((continuous_eval_const _).comp continuous_fst).const_mul _).const_mul _).mul
    ((continuous_finsetSum _ fun _ _ ↦ (continuous_eval_const _).comp continuous_snd).const_mul _)

private theorem tendsto_scaled_arcMeshSum_of_uniform_error
    (N : ℕ→ℕ) (f g : ℕ→ℕ→ℂ) (b : ℂ) (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hfg : ∀ n j, j∈Finset.range (N n+1) → ‖f n j-g n j‖≤e n)
    (h : Tendsto (fun n ↦ ((1/(N n+1:ℝ):ℝ):ℂ)*∑ j∈Finset.range (N n+1),g n j) atTop (𝓝 b)) :
    Tendsto (fun n ↦ ((1/(N n+1:ℝ):ℝ):ℂ)*∑ j∈Finset.range (N n+1),f n j) atTop (𝓝 b) := by
  let z (n : ℕ) := ((1/(N n+1:ℝ):ℝ):ℂ)*∑ j∈Finset.range (N n+1),(f n j-g n j)
  have hz : Tendsto z atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards with n
    have hSum := (norm_sum_le (Finset.range (N n+1)) (fun j ↦ f n j-g n j)).trans
      (Finset.sum_le_sum (fun j hj ↦ hfg n j hj))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at hSum
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by field_simp)
  simpa only [z,Finset.sum_sub_distrib,mul_sub,sub_add_cancel,zero_add] using hz.add h

theorem tendsto_crossoverArcZeroMarkedMeshReadout
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) {p : ℕ→PC×PC} {p₀ : PC×PC}
    (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun n ↦ crossoverArcZeroMarkedMeshReadout (N n) g (p n)) atTop
      (𝓝 (crossoverArcZeroMarkedPathReadout g p₀)) := by
  let R := projIcc (0:ℝ) 1 zero_le_one
  let B (t : ℝ) : ℂ := (‖g t‖^2:ℝ)
  let F (t : ℝ) := B t*p₀.1 (R t)
  let G (t : ℝ) := p₀.2 (R t)
  have hB : Measurable B := Complex.continuous_ofReal.measurable.comp (hg.norm.pow_const 2)
  have hBn (t : ℝ) : ‖B t‖≤1 := by
    change ‖((‖g t‖^2:ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hg₁ t) 2).trans_eq (one_pow _)
  have hF₀ : Continuous (fun t : ℝ ↦ p₀.1 (R t)) := p₀.1.continuous.comp continuous_projIcc
  have hF : Measurable F := hB.mul hF₀.measurable
  have hG : Continuous G := p₀.2.continuous.comp continuous_projIcc
  have hFae : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt F t := by
    filter_upwards [hgc] with t ht
    exact (Complex.continuous_ofReal.continuousAt.comp (ht.norm.pow 2)).mul hF₀.continuousAt
  have hFb (t : ℝ) : ‖F t‖≤‖p₀.1‖ := by
    rw [show F t=B t*p₀.1 (R t) from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hBn t)).trans (p₀.1.norm_coe_le_norm _)
  have hT₁ := (tendsto_crossoverArcMeshLeftRule F hF (fun t _ ↦ hFb t) hFae).comp hN
  have hT₂ := (tendsto_crossoverArcMeshLeftRule G hG.measurable (fun _ _ ↦ p₀.2.norm_coe_le_norm _)
    (Eventually.of_forall fun _ ↦ hG.continuousAt)).comp hN
  let t n j := crossoverArcMeshTime (N n) j
  have h₁ := ((continuous_fst.tendsto p₀).comp hp).sub_const p₀.1
  have h₂ := ((continuous_snd.tendsto p₀).comp hp).sub_const p₀.2
  simp only [sub_self] at h₁ h₂
  have hS₁ := tendsto_scaled_arcMeshSum_of_uniform_error N
    (fun n j ↦ B (t n j)*(p n).1 (R (t n j))) (fun n j ↦ F (t n j)) _
    (fun n ↦ ‖(p n).1-p₀.1‖) (by simpa using h₁.norm) (by
      intro n j _
      change ‖B (t n j)*(p n).1 _-B (t n j)*p₀.1 _‖≤_
      rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hBn _)).trans
        (((p n).1-p₀.1).norm_coe_le_norm _))
    (by simpa only [Function.comp_def,t,Complex.real_smul] using hT₁)
  have hS₂ := tendsto_scaled_arcMeshSum_of_uniform_error N
    (fun n j ↦ (p n).2 (R (t n j))) (fun n j ↦ G (t n j)) _
    (fun n ↦ ‖(p n).2-p₀.2‖) (by simpa using h₂.norm)
    (fun n j _ ↦ ((p n).2-p₀.2).norm_coe_le_norm _)
    (by simpa only [Function.comp_def,t,Complex.real_smul] using hT₂)
  exact hS₁.mul hS₂

theorem continuous_crossoverArcZeroMarkedPathReadout
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t) :
    Continuous (crossoverArcZeroMarkedPathReadout g) :=
  continuous_crossoverArc_limit_of_moving_paths
    (F:=fun n x ↦ crossoverArcZeroMarkedMeshReadout n g x)
    (fun a _ _ ha hx ↦ tendsto_crossoverArcZeroMarkedMeshReadout g hg hg₁ hgc a ha hx)

end NHBandPoisson
