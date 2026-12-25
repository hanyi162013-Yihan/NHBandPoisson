module

public import NHBandPoisson.CrossoverArcRegularPhysicalDetError

/-! Uniform centered physical-to-Euler comparison on the regular arc chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace NHBandPoisson

local notation "HS" => ginibreComplexFrobeniusSq

private theorem arc_scale_sq {L W : ℝ} (hW : 0<W) (ε w : ℂ)
    (hε : W*L*‖ε‖^2=1) : L*‖ε*w‖^2=‖w‖^2/W := by
  apply (eq_div_iff hW.ne').mpr
  rw [norm_mul,mul_pow]
  calc
    _=W*L*‖ε‖^2*‖w‖^2 := by ring
    _=_ := by rw [hε,one_mul]

private theorem arc_scale_norm {L W : ℝ} (hL : 0<L) (hW : 0<W) (ε : ℂ)
    (hε : W*L*‖ε‖^2=1) : ‖ε‖=(Real.sqrt (L*W))⁻¹ := by
  have h : ‖ε‖^2=((L*W)⁻¹) := by
    rw [← one_div]
    apply (eq_div_iff (mul_ne_zero hL.ne' hW.ne')).mpr
    convert hε using 1
    ring
  have h' : ((Real.sqrt (L*W))⁻¹)^2=(L*W)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (mul_nonneg hL.le hW.le)]
  exact le_antisymm (le_of_sq_le_sq (h.trans h'.symm).le (by positivity))
    (le_of_sq_le_sq (h'.trans h.symm).le (norm_nonneg _))

set_option maxHeartbeats 9500000 in
theorem exists_norm_crossoverArcCenteredCanonicalDet_sub_ideal_widthRate
    {B P M Theta : ℝ} (hB₀ : 0≤B) (hP : 1≤P) (_hM : 0≤M) (hTheta : 0≤Theta) :
    ∃ c η : ℝ, 0<c ∧ 0<η ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ {W ρ : ℝ}, 1≤W → (l+1:ℝ)≤Theta*W → 0≤ρ → ρ≤η →
      ∀ (b y : Fin (l+1)→ℝ), (∑ i,b i)=0 → ∀ m : ℤ, (∑ i,y i)=2*Real.pi*(m:ℝ) →
      ∀ (g a R : Fin (l+1)→ℂ) (ε w : ℂ), W*(l+1:ℝ)*‖ε‖^2=1 → ‖w‖≤M →
      (∀ i, ‖g i‖≤1) → (∀ i, ‖a i‖≤B) →
      (∀ i, Real.sqrt (crossoverRankOnePhysicalMass b i)≤P ∧
        (Real.sqrt (crossoverRankOnePhysicalMass b i))⁻¹≤P) →
      (∀ i, |b i|+|y i|≤ρ) → (∀ i,‖R i-1‖≤ρ) →
      let D := crossoverRankOneRegularSiteEdge b y R 0
      let Z := crossoverArcActualCanonicalSource b (fun i ↦ ε*a i) (fun i ↦ (ε*w)*g i)
      IsUnit D.det ∧ ‖(crossoverArcCanonicalWeightedBorder b y g D Z).det/D.det-
        (crossoverArcIdealForwardPhysicalBorder b y g (ε*w)).det‖≤
        c*(ρ+(Real.sqrt W)⁻¹) := by
  obtain ⟨A,K,η,hA,hK,hη,H⟩ := exists_crossoverRankOneRegularSiteEdge_inverse (δ:=1) zero_lt_one
  let C := Theta*M^2*P^4
  let E := 4*(B*P^2)^2
  let F := (9/4:ℝ)*M^2
  let G := (9/2:ℝ)*P^4*(9*Theta*M^2+4*M^2)
  let H₀ := 4*K^2*(C+E)+(13/2)*C+2*F+2*(K^2+5)
  let A₀ := (2+(2/3:ℝ))^2*(1+9/2)
  let U := 4*(K^2*(2*E)+(K*A*A₀)^2*(2*C)+G)
  let V := K*(A+3)*(3/2)
  have hC : 0≤C := by unfold C; positivity
  have hE : 0≤E := by unfold E; positivity
  have hF : 0≤F := by unfold F; positivity
  have hG : 0≤G := by unfold G; positivity
  have hKpos : 0<K := zero_lt_one.trans_le hK
  have hU : 0≤U := by unfold U; positivity
  have hV : 0≤V := by unfold V; positivity
  refine ⟨Real.exp (4*H₀-1)*(Real.sqrt (U+2*V^2)+Real.sqrt F)+1,min η 1,
    by positivity,lt_min hη zero_lt_one,?_⟩
  intro l hl W ρ hW hLW hρ hρη b y hb m hy g a R ε w hε hw hg ha hMass hSize hR D Z
  let L := (l+1:ℝ)
  let d := (Real.sqrt W)⁻¹
  let x := ρ+d
  let t := ε*w
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) 0
  let K₀ := ginibreFlatEdgeKernel (l+1)
  have hL : 0<L := by unfold L; positivity
  have hWpos : 0<W := zero_lt_one.trans_le hW
  have hd : 0≤d := by unfold d; positivity
  have hx : 0≤x := add_nonneg hρ hd
  have hd₁ : d≤1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hW)
  have hdSq : d^2=1/W := by unfold d; rw [inv_pow,Real.sq_sqrt hWpos.le,one_div]
  have hρ₁ : ρ≤1 := hρη.trans (min_le_right _ _)
  have hρθ : ρ≤η := hρη.trans (min_le_left _ _)
  have hρx : ρ≤x := le_add_of_nonneg_right hd
  have hdx : d≤x := le_add_of_nonneg_left hρ
  have hxt : L*‖t‖^2≤M^2*d^2 := by
    rw [arc_scale_sq hWpos ε w hε,hdSq,← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2) hWpos.le
  have hxL : L^2*‖t‖^2≤Theta*M^2 := by
    have hz : L≤Theta*W := hLW
    calc
      _=L*(L*‖t‖^2) := by ring
      _≤(Theta*W)*(M^2*d^2) := mul_le_mul hz hxt (by positivity) (by positivity)
      _=_ := by rw [hdSq]; field_simp [hWpos.ne']
  have hε' : ‖ε‖≤(Real.sqrt (L*W))⁻¹ := (arc_scale_norm hL hWpos ε hε).le
  obtain ⟨hNear,hDet,hInv⟩ : ‖D-D₀‖≤A*ρ ∧ IsUnit D.det ∧ ‖D⁻¹‖≤K := by
    apply H l hl 0 (by norm_num) b y R hρ hρθ
    intro i
    refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hSize i),
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hSize i),?_⟩
    simpa using hR i
  obtain ⟨hDet₀,hInv₀⟩ : IsUnit D₀.det ∧ ‖D₀⁻¹‖≤A₀ := by
    simpa [D₀,A₀] using isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (δ:=1) zero_lt_one (by norm_num)
  have hInvDiff : ‖D⁻¹-D₀⁻¹‖≤(K*A*A₀)*x := by
    refine (norm_crossoverArcMatrixInverse_sub_le D D₀ hDet hDet₀).trans ?_
    rw [norm_sub_rev D₀ D]
    calc
      _≤K*(A*ρ)*A₀ := by gcongr
      _=(K*A*A₀)*ρ := by ring
      _≤_ := by gcongr
  have hK₀ : ‖K₀⁻¹‖≤9/2 := by
    simpa [K₀,ginibreFlatEdgeSchur] using
      l2_norm_inv_ginibreFlatEdgeSchur_le l (q:=0) le_rfl zero_lt_one
  have hRatio (i j : Fin (l+1)) : Real.sqrt (crossoverRankOnePhysicalMass b i)/
      Real.sqrt (crossoverRankOnePhysicalMass b j)≤P^2 := by
    rw [div_eq_mul_inv,pow_two]
    exact mul_le_mul (hMass i).1 (hMass j).2 (by positivity) (by positivity)
  have hRecip (i : Fin (l+1)) : ‖crossoverArcPhysicalCausalReciprocal b y i‖≤P := by
    simpa [crossoverArcPhysicalCausalReciprocal,norm_div,norm_crossoverRankOneAngularScalar,
      Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),one_div] using (hMass i).2
  have hCol (i : Fin (l+1)) : ‖crossoverArcPhysicalCausalColumn b y (fun j ↦ t*g j) i‖≤‖t‖*P := by
    simp only [crossoverArcPhysicalCausalColumn,Complex.norm_conj,norm_mul,norm_neg,
      norm_crossoverRankOneAngularScalar,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h : ‖t‖*‖g i‖≤‖t‖ := mul_le_of_le_one_right (norm_nonneg _) (hg i)
    exact mul_le_mul h (hMass i).1 (by positivity) (norm_nonneg _)
  let I := crossoverArcPhysicalCausalTop b (fun i ↦ t*g i)
  let Y := crossoverArcGaugedSourceLower y I
  have hLower : HS (K₀⁻¹*Y-(3/2:ℝ) • Y)≤G*x^2 := by
    have h := ginibreComplexFrobeniusSq_crossoverArcPhysicalCausalLower_flatResponse_sub_le
      b y hb m hy (fun i ↦ t*g i) hρ hρ₁ hSize hRecip hCol
    change HS (K₀⁻¹*Y-(3/2:ℝ) • Y)≤(2*‖K₀⁻¹‖^2/9)*
      (L^2*(3*ρ*P)^2*(‖t‖*P)^2+4*L*P^2*(‖t‖*P)^2) at h
    refine h.trans ?_
    calc
      _≤(9/2:ℝ)*(L^2*(3*ρ*P)^2*(‖t‖*P)^2+4*L*P^2*(‖t‖*P)^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _≤2*(9/2:ℝ)^2/9 := by gcongr
          _=_ := by norm_num
      _=(9/2:ℝ)*P^4*(9*ρ^2*(L^2*‖t‖^2)+4*(L*‖t‖^2)) := by ring
      _≤(9/2:ℝ)*P^4*(9*x^2*(Theta*M^2)+4*(M^2*x^2)) := by
        have h := hxt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdx 2) (sq_nonneg _))
        gcongr
      _=_ := by unfold G; ring
  let C' := L^2*(‖t‖*P^2)^2
  let E' := 4*(B*P^2)^2/W
  let F' := (9/4:ℝ)*L*‖t‖^2
  have hC' : C'≤C := by
    unfold C' C
    calc
      _=P^4*(L^2*‖t‖^2) := by ring
      _≤P^4*(Theta*M^2) := by gcongr
      _=_ := by ring
  have hE' : E'≤E*x^2 := by
    change E/W≤E*x^2
    rw [div_eq_mul_one_div,← hdSq]
    gcongr
  have hE'' : E'≤E := div_le_self hE hW
  have hF' : F'≤F*d^2 := by
    unfold F' F
    calc
      _=(9/4:ℝ)*(L*‖t‖^2) := by ring
      _≤(9/4:ℝ)*(M^2*d^2) := by gcongr
      _=_ := by ring
  have hF'' : F'≤F := hF'.trans (mul_le_of_le_one_right hF (by nlinarith))
  let H' := 4*‖D⁻¹‖^2*(C'+E')+(13/2)*C'+2*F'+2*(‖D⁻¹‖^2+5)
  let U' := 4*(‖D⁻¹‖^2*(2*E')+‖D⁻¹-D₀⁻¹‖^2*(2*C')+
    HS (K₀⁻¹*Y-(3/2:ℝ) • Y))
  let V' := ‖D⁻¹‖*(‖D-D₀‖+3*ρ)*(3/2)
  have hH' : H'≤H₀ := by unfold H' H₀; gcongr
  have hU' : U'≤U*x^2 := by
    calc
      _≤4*(K^2*(2*(E*x^2))+((K*A*A₀)*x)^2*(2*C)+G*x^2) := by
        unfold U'
        gcongr
      _=_ := by unfold U; ring
  have hV' : V'≤V*x := by
    calc
      _≤K*(A*ρ+3*ρ)*(3/2) := by unfold V'; gcongr
      _=V*ρ := by unfold V; ring
      _≤_ := by gcongr
  have hSqrt : Real.sqrt (U'+2*V'^2)≤Real.sqrt (U+2*V^2)*x := by
    have hV'₀ : 0≤V' := by unfold V'; positivity
    calc
      _≤Real.sqrt (U*x^2+2*(V*x)^2) := by gcongr
      _=Real.sqrt ((U+2*V^2)*x^2) := by congr 1; ring
      _=_ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hx]
  have hFSqrt : Real.sqrt F'≤Real.sqrt F*x := by
    calc
      _≤Real.sqrt (F*d^2) := Real.sqrt_le_sqrt hF'
      _=Real.sqrt F*d := by rw [Real.sqrt_mul hF,Real.sqrt_sq hd]
      _≤_ := by gcongr
  refine ⟨hDet,?_⟩
  have hMain := norm_crossoverArcCenteredCanonicalDet_sub_ideal_le b y hb m hy g a R hg ε t
    hWpos hB₀ (sq_nonneg P) ha hRatio hε' hρ hρ₁ hSize hDet
  change ‖(crossoverArcCanonicalWeightedBorder b y g D Z).det/D.det-
      (crossoverArcIdealForwardPhysicalBorder b y g t).det‖≤
      Real.exp (4*H'-1)*(Real.sqrt (U'+2*V'^2)+Real.sqrt F') at hMain
  refine hMain.trans ?_
  calc
    _≤Real.exp (4*H₀-1)*(Real.sqrt (U+2*V^2)*x+Real.sqrt F*x) := by gcongr
    _=(Real.exp (4*H₀-1)*(Real.sqrt (U+2*V^2)+Real.sqrt F))*x := by ring
    _≤_ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx

end NHBandPoisson
