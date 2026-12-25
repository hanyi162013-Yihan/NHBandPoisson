module

public import NHBandPoisson.GrowingDensityTransferPerron

/-! Relative pointwise control of the frozen transfer weights gives a
uniform comparison of normalized local observables. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix

namespace NHBandPoisson

theorem abs_growingDensity_normalizedWeightedSum_sub_le_of_relative
    {ι : Type*} [Fintype ι] (w v f : ι → ℝ) {ε B : ℝ}
    (hv : ∀ i, 0 ≤ v i) (hV : 0 < ∑ i, v i) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hRel : ∀ i, |w i-v i| ≤ ε*v i) (hF : ∀ i, |f i| ≤ B) :
    0 < (∑ i, w i) ∧
      |(∑ i, w i*f i)/(∑ i, w i) - (∑ i, v i*f i)/(∑ i, v i)| ≤
        2*B*ε/(1-ε) := by
  let V := ∑ i, v i
  let W := ∑ i, w i
  let Y := ∑ i, v i*f i
  let X := ∑ i, w i*f i
  let m := Y/V
  have hW : (1-ε)*V ≤ W := by
    dsimp only [V,W]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (hRel i)).1]
  have hGap : 0 < 1-ε := sub_pos.mpr hε₁
  have hPos : 0 < W := (mul_pos hGap hV).trans_le hW
  have hmB : |m| ≤ B := by
    dsimp only [m]
    rw [abs_div,abs_of_pos hV,div_le_iff₀ hV]
    calc
      |Y| ≤ ∑ i, |v i*f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, B*v i := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul,abs_of_nonneg (hv i),mul_comm B (v i)]
        exact mul_le_mul_of_nonneg_left (hF i) (hv i)
      _ = B*V := (Finset.mul_sum _ _ _).symm
  have hVId : V*m=Y := by
    have hV0 : V ≠ 0 := hV.ne'
    dsimp only [m]
    field_simp [hV0]
  have hId : (X/W-m)*W=∑ i, (w i-v i)*(f i-m) := by
    rw [sub_mul,div_mul_cancel₀ _ hPos.ne']
    simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    change X-m*W=X-W*m-(Y-V*m)
    rw [hVId,sub_self,sub_zero,mul_comm m W]
  refine ⟨hPos,?_⟩
  change |X/W-m| ≤ 2*B*ε/(1-ε)
  have hLoc (i : ι) : |(w i-v i)*(f i-m)| ≤ 2*B*ε*v i := by
    have ht : |f i-m| ≤ 2*B := (abs_sub _ _).trans (by linarith [hF i,hmB])
    rw [abs_mul]
    calc
      _ ≤ (ε*v i)*(2*B) := mul_le_mul (hRel i) ht (abs_nonneg _) (mul_nonneg hε (hv i))
      _ = _ := by ring
  have hD : |X/W-m| * W ≤ 2*B*ε*V := by
    calc
      _ = |(X/W-m)*W| := by rw [abs_mul,abs_of_pos hPos]
      _ ≤ _ := by
        rw [hId]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ hLoc i).trans_eq (Finset.mul_sum _ _ _).symm
  apply (le_div_iff₀ hGap).mpr
  have hScaled : (|X/W-m| * (1-ε))*V ≤ (2*B*ε)*V := by
    calc
      _ = |X/W-m| * ((1-ε)*V) := by rw [mul_assoc]
      _ ≤ |X/W-m| * W := mul_le_mul_of_nonneg_left hW (abs_nonneg _)
      _ ≤ _ := hD
  exact (mul_le_mul_iff_left₀ hV).mp hScaled

/- The two estimates below are stated for the four indices surrounding
one observed transfer. The factors on the far left and right encode
arbitrary nonnegative boundary data. -/

private theorem abs_growingDensity_product_sub_le_of_relative {a a₀ b b₀ δ η : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hδ : 0 ≤ δ)
    (ha : |a-a₀| ≤ δ*a₀) (hb : |b-b₀| ≤ η*b₀) :
    |a*b-a₀*b₀| ≤ (δ+η+δ*η)*(a₀*b₀) := by
  have hbAbs : |b| ≤ (1+η)*b₀ := by
    calc
      _ = |(b-b₀)+b₀| := by rw [sub_add_cancel]
      _ ≤ |b-b₀| + |b₀| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hb₀,add_mul,one_mul]; linarith
  rw [show a*b-a₀*b₀=(a-a₀)*b+a₀*(b-b₀) by ring]
  calc
    _ ≤ |(a-a₀)*b|+|a₀*(b-b₀)| := abs_add_le _ _
    _ ≤ δ*a₀*((1+η)*b₀)+a₀*(η*b₀) := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha₀]
      exact add_le_add (mul_le_mul ha hbAbs (abs_nonneg _) (mul_nonneg hδ ha₀))
        (mul_le_mul_of_nonneg_left hb ha₀)
    _ = _ := by ring

local notation "Indices" => Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Unnormalized four-index weight for observing the middle transfer. -/
def growingDensityTransferLocalWeight (T A C : Matrix (Fin 2) (Fin 2) ℝ)
    (L R : Fin 2 → ℝ) (p : Indices) : ℝ :=
  L p.1 * A p.1 p.2.1 * T p.2.1 p.2.2.1 * C p.2.2.1 p.2.2.2 * R p.2.2.2

theorem exists_growingDensityTransfer_uniform_local_observable {Q : ℝ} (hQ₀ : 0 ≤ Q) (hQ₁ : Q < 1) :
    ∃ ρ ∈ Ico (0:ℝ) 1, ∀ q ∈ Icc 0 Q, ∀ m n : ℕ, ∀ L R : Fin 2 → ℝ,
      (∀ i, 0 ≤ L i) → (∀ j, 0 ≤ R j) →
      (∃ i, 0 < L i) → (∃ j, 0 < R j) →
      ∀ (f : Indices → ℝ) (B : ℝ), (∀ p, |f p| ≤ B) →
      let P := growingDensityTransferPerronProjection q
      let T := kernelReferenceTransfer q
      let U := (growingDensityTransferPerronEigenvalue q)⁻¹ • T
      let w := growingDensityTransferLocalWeight T (U^m) (U^n) L R
      let v := growingDensityTransferLocalWeight T P P L R
      let ε := ρ^m+ρ^n+ρ^m*ρ^n
      ε < 1 → (0 < ∑ p, w p) ∧
        |(∑ p, w p*f p)/(∑ p, w p)-(∑ p, v p*f p)/(∑ p, v p)| ≤ 2*B*ε/(1-ε) := by
  obtain ⟨ρ,hρ,hBound⟩ := exists_growingDensityTransfer_uniform_ratio hQ₀ hQ₁
  refine ⟨ρ,hρ,?_⟩
  intro q hq m n L R hL hR hLpos hRpos f B hF P T U w v ε hε
  have hq₁ : q < 1 := hq.2.trans_lt hQ₁
  have hP (i j : Fin 2) : 0 < P i j := growingDensityTransferPerronProjection_pos hq.1 hq₁ i j
  have hT (i j : Fin 2) : 0 < T i j := kernelReferenceTransfer_pos hq.1 hq₁ i j
  have hv (p : Indices) : 0 ≤ v p := by
    dsimp only [v,growingDensityTransferLocalWeight]
    positivity [hL p.1, hR p.2.2.2, hP p.1 p.2.1, hP p.2.2.1 p.2.2.2, hT p.2.1 p.2.2.1]
  have hV : 0 < ∑ p, v p := by
    obtain ⟨i,hi⟩ := hLpos
    obtain ⟨j,hj⟩ := hRpos
    have hOne : 0 < v (i,0,0,j) := by
      dsimp only [v,growingDensityTransferLocalWeight]
      positivity [hi,hj,hP i 0,hP 0 j,hT 0 0]
    exact hOne.trans_le (Finset.single_le_sum (fun p _ ↦ hv p) (Finset.mem_univ (i,0,0,j)))
  have hPower (k : ℕ) (i j : Fin 2) : |(U^k) i j-P i j| ≤ ρ^k*P i j := by
    dsimp only [U,T,P]
    rw [abs_growingDensityTransferPerron_power_sub hq.1 hq₁]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (growingDensityTransferEigenvalueRatio_mem_Ico hq.1 hq₁).1 (hBound q hq) k)
      (hP i j).le
  have hRel (p : Indices) : |w p-v p| ≤ ε*v p := by
    rcases p with ⟨i,j,k,l⟩
    let c := L i*T j k*R l
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg (hL i) (hT j k).le) (hR l)
    change |L i*(U^m) i j*T j k*(U^n) k l*R l-L i*P i j*T j k*P k l*R l| ≤
      ε*(L i*P i j*T j k*P k l*R l)
    rw [show L i*(U^m) i j*T j k*(U^n) k l*R l-L i*P i j*T j k*P k l*R l =
      c*((U^m) i j*(U^n) k l-P i j*P k l) by dsimp only [c]; ring,
      abs_mul,abs_of_nonneg hc]
    calc
      _ ≤ c*(ε*(P i j*P k l)) := mul_le_mul_of_nonneg_left
        (abs_growingDensity_product_sub_le_of_relative (hP i j).le (hP k l).le
          (pow_nonneg hρ.1 _) (hPower m i j) (hPower n k l)) hc
      _ = _ := by dsimp only [c]; ring
  exact abs_growingDensity_normalizedWeightedSum_sub_le_of_relative w v f hv hV
    (by dsimp only [ε]; positivity [hρ.1]) hε hRel hF

def growingDensityTransferPerronLeft (q : ℝ) : Fin 2 → ℝ := ![1,(growingDensityTransferOffDiagonalRoot q)⁻¹]

def growingDensityTransferPerronRight (q : ℝ) : Fin 2 → ℝ := ![1,growingDensityTransferOffDiagonalRoot q]

theorem growingDensityTransferPerronProjection_apply (q : ℝ)
    (hr : growingDensityTransferOffDiagonalRoot q ≠ 0) (i j : Fin 2) :
    growingDensityTransferPerronProjection q i j =
      growingDensityTransferPerronRight q i * growingDensityTransferPerronLeft q j/2 := by
  fin_cases i <;> fin_cases j
  · norm_num [growingDensityTransferPerronProjection,growingDensityTransferPerronRight,growingDensityTransferPerronLeft]
  · simp [growingDensityTransferPerronProjection,growingDensityTransferPerronRight,growingDensityTransferPerronLeft]
    ring
  · simp [growingDensityTransferPerronProjection,growingDensityTransferPerronRight,growingDensityTransferPerronLeft]
    ring
  · simp [growingDensityTransferPerronProjection,growingDensityTransferPerronRight,growingDensityTransferPerronLeft,hr]

theorem growingDensityTransferLocalWeight_perron_factor {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (L R : Fin 2 → ℝ) (hL : ∀ i, 0 ≤ L i) (hR : ∀ j, 0 ≤ R j)
    (hLpos : ∃ i, 0 < L i) (hRpos : ∃ j, 0 < R j) :
    let P := growingDensityTransferPerronProjection q
    let T := kernelReferenceTransfer q
    let v := growingDensityTransferLocalWeight T P P L R
    ∃ c > 0, ∀ f : Fin 2 → Fin 2 → ℝ,
      (∑ p : Indices, v p*f p.2.1 p.2.2.1)=c*(∑ i, ∑ j, T i j*P j i*f i j) := by
  intro P T v
  let W := growingDensityTransferPerronLeft q
  let V := growingDensityTransferPerronRight q
  let l (i : Fin 2) := L i*V i/2
  let r (i : Fin 2) := W i*R i
  have hs : 0 < growingDensityTransferOffDiagonalRoot q := by
    unfold growingDensityTransferOffDiagonalRoot
    exact Real.sqrt_pos.2 (by positivity [div_nonneg hq₀ (sub_pos.mpr hq₁).le])
  have hW (i : Fin 2) : 0 < W i := by
    fin_cases i <;> simp [W,growingDensityTransferPerronLeft,inv_pos.mpr hs]
  have hV (i : Fin 2) : 0 < V i := by
    fin_cases i <;> simp [V,growingDensityTransferPerronRight,hs]
  have hl : 0 < ∑ i, l i := by
    obtain ⟨i,hi⟩ := hLpos
    exact (show (0:ℝ) < l i by dsimp only [l]; positivity [hV i]).trans_le
      (Finset.single_le_sum (fun j _ ↦ by dsimp only [l]; positivity [hL j,(hV j).le]) (Finset.mem_univ i))
  have hr : 0 < ∑ i, r i := by
    obtain ⟨i,hi⟩ := hRpos
    exact (show (0:ℝ) < r i by dsimp only [r]; positivity [hW i]).trans_le
      (Finset.single_le_sum (fun j _ ↦ by dsimp only [r]; positivity [hR j,(hW j).le]) (Finset.mem_univ i))
  refine ⟨(∑ i, l i)*(∑ i, r i),mul_pos hl hr,?_⟩
  intro f
  let F (i j : Fin 2) := T i j*P j i*f i j
  have hPoint (a i j b : Fin 2) : v (a,i,j,b)*f i j = l a*(F i j*r b) := by
    dsimp only [v,growingDensityTransferLocalWeight,l,r,F,P]
    simp only [growingDensityTransferPerronProjection_apply q hs.ne']
    dsimp only [V,W]
    ring
  calc
    _ = ∑ a, ∑ i, ∑ j, ∑ b, l a*(F i j*r b) := by
      simp only [Fintype.sum_prod_type,hPoint]
    _ = _ := by
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]
      dsimp only [F]
      ac_rfl

theorem growingDensityTransferLocalWeight_perron_pair_expectation {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (L R : Fin 2 → ℝ) (hL : ∀ i, 0 ≤ L i) (hR : ∀ j, 0 ≤ R j)
    (hLpos : ∃ i, 0 < L i) (hRpos : ∃ j, 0 < R j) (f : Fin 2 → Fin 2 → ℝ) :
    let P := growingDensityTransferPerronProjection q
    let T := kernelReferenceTransfer q
    let v := growingDensityTransferLocalWeight T P P L R
    (∑ p : Indices, v p*f p.2.1 p.2.2.1)/(∑ p : Indices, v p)=
      (∑ i, ∑ j, T i j*P j i*f i j)/(∑ i, ∑ j, T i j*P j i) := by
  intro P T v
  obtain ⟨c,hc,hFact⟩ := growingDensityTransferLocalWeight_perron_factor hq₀ hq₁ L R hL hR hLpos hRpos
  have hNum : (∑ p : Indices, v p*f p.2.1 p.2.2.1)=c*(∑ i, ∑ j, T i j*P j i*f i j) := hFact f
  have hDen : (∑ p : Indices, v p)=c*(∑ i, ∑ j, T i j*P j i) := by
    simpa only [mul_one] using hFact (fun _ _ ↦ 1)
  rw [hNum,hDen,mul_div_mul_left _ _ hc.ne']

end NHBandPoisson
