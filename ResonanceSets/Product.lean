module

public import ResonanceSets.Defs
public import ResonanceSets.Weight

/-!
# Products with prescribed zeros
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

theorem StripO.comp_affine {n : ℕ} {f : ℂ → ℂ} (hf : StripO n f) {t : ℝ} (ht : 0 < t) (l : ℂ) :
    StripO n fun k => f (t * (k - l)) := fun Y => by
  obtain ⟨C, h0, hC⟩ := hf (t * (Y + |l.im|))
  refine ⟨C * ((1 + ‖l‖) * (1 + t⁻¹)) ^ n, by positivity, fun k hk => ?_⟩
  have h1 : |((t : ℂ) * (k - l)).im| ≤ t * (Y + |l.im|) := by
    rw [im_ofReal_mul, abs_mul, abs_of_pos ht, sub_im]
    gcongr
    exact (abs_sub _ _).trans (by gcongr)
  refine (hC _ h1).trans ?_
  have h3 : 1 + ‖k‖ ≤ (1 + ‖l‖) * (1 + ‖k - l‖) := by
    have : ‖k‖ ≤ ‖k - l‖ + ‖l‖ := by simpa using norm_add_le (k - l) l
    nlinarith [norm_nonneg l, norm_nonneg (k - l), mul_nonneg (norm_nonneg l) (norm_nonneg (k - l))]
  have h4 : 1 + ‖k - l‖ ≤ (1 + t⁻¹) * (1 + ‖(t : ℂ) * (k - l)‖) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    have : t⁻¹ * (t * ‖k - l‖) = ‖k - l‖ := by field_simp
    have h5 : 0 < t⁻¹ := by positivity
    nlinarith [norm_nonneg (k - l), mul_nonneg ht.le (norm_nonneg (k - l))]
  have h5 : 1 + ‖k‖ ≤ (1 + ‖l‖) * (1 + t⁻¹) * (1 + ‖(t : ℂ) * (k - l)‖) := by
    rw [mul_assoc]; exact h3.trans (by gcongr)
  rw [mul_assoc]
  gcongr
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity),
    ← mul_pow]
  gcongr

/-- The scales `τ` in the product. -/
structure Scale (m : ℂ → ℕ) (τ : ℂ → ℝ) : Prop where
  low : InLowerHalfPlane m
  adm : Admissible m
  pos : ∀ l, 0 < τ l
  sym : ∀ l, τ (-conj l) = τ l
  sum : Summable fun l => (m l : ℝ) * ((1 + ‖l‖) / τ l) ^ 15

/-- The elementary factor with a simple zero at `l`. -/
def fac (A : ℂ → ℂ) (τ : ℂ → ℝ) (l k : ℂ) : ℂ := A (-I * (τ l * (k - l)))

/-- The product with zeros `l` of multiplicities `m l`. -/
def phi (A : ℂ → ℂ) (τ : ℂ → ℝ) (m : ℂ → ℕ) (k : ℂ) : ℂ := ∏' l, fac A τ l k ^ m l

variable {t₀ T : ℝ} {A h a : ℂ → ℂ} {m : ℂ → ℕ} {τ : ℂ → ℝ}

theorem fac_conj (hA : Cut t₀ T A h a) (hτ : Scale m τ) (l k : ℂ) :
    fac A τ (-conj l) (-conj k) = conj (fac A τ l k) := by
  unfold fac
  rw [hτ.sym, ← hA.apply_conj]; congr 1; simp; ring

theorem fac_eq_zero (hA : Cut t₀ T A h a) (hτ : Scale m τ) (l k : ℂ) :
    fac A τ l k = 0 ↔ k = l := by
  unfold fac
  rw [hA.eq_zero_iff]
  have : (τ l : ℂ) ≠ 0 := by exact_mod_cast (hτ.pos l).ne'
  simp [this, sub_eq_zero]

theorem differentiable_fac (hA : Cut t₀ T A h a) (l : ℂ) : Differentiable ℂ (fac A τ l) := by
  have := hA.differentiable
  unfold fac; fun_prop

theorem stripO_fac (hA : Cut t₀ T A h a) (hτ : Scale m τ) (l : ℂ) :
    StripO 15 fun k => fac A τ l k - 1 :=
  ((hA.stripE 15).stripO hA.T_pos.le).comp_affine (hτ.pos l) l

theorem StripO.finset_prod {ι : Type*} {n : ℕ} {f : ι → ℂ → ℂ} (s : Finset ι)
    (hf : ∀ i ∈ s, StripO n fun k => f i k - 1) : StripO n fun k => ∏ i ∈ s, f i k - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro Y; exact ⟨0, le_rfl, fun k _ => by simp⟩
  | insert i s hi ih =>
    refine ((hf i (Finset.mem_insert_self _ _)).mul_one_add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr fun k => ?_
    rw [Finset.prod_insert hi]

/-- In a half-plane the product is a finite product times an exponential. -/
theorem phi_half (hA : Cut t₀ T A h a) (hτ : Scale m τ) (Y : ℝ) (F : Finset ℂ)
    (hF : ∀ l, l ∈ F ↔ m l ≠ 0 ∧ -(Y + 1) < l.im) :
    ∃ s : ℂ → ℂ, ∃ C : ℝ, 0 ≤ C ∧ DifferentiableOn ℂ s {k | -Y < k.im} ∧
      (∀ k : ℂ, -Y < k.im → ‖s k‖ ≤ C * ((1 + ‖k‖) ^ 15)⁻¹) ∧ (∀ k, s (-conj k) = conj (s k)) ∧
      ∀ k : ℂ, -Y < k.im →
        HasProd (fun l => fac A τ l k ^ m l) ((∏ l ∈ F, fac A τ l k ^ m l) * cexp (s k)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hA.right 15 (by norm_num)
  set g : ℂ → ℂ → ℂ := fun l k => if l ∈ F then 0 else -(m l * a (-I * (τ l * (k - l))))
  set u : ℂ → ℝ := fun l => C * 2 ^ 15 * ((m l : ℝ) * ((1 + ‖l‖) / τ l) ^ 15)
  have hu : Summable u := hτ.sum.mul_left _
  have hre : ∀ l k : ℂ, (-I * ((τ l : ℂ) * (k - l))).re = τ l * (k.im - l.im) := fun l k => by simp
  have hout : ∀ l, l ∉ F → m l ≠ 0 → l.im ≤ -(Y + 1) := fun l hl hm => by
    by_contra h; exact hl ((hF l).2 ⟨hm, not_le.1 h⟩)
  have hg : ∀ l k : ℂ, -Y < k.im → ‖g l k‖ ≤ u l * ((1 + ‖k‖) ^ 15)⁻¹ := by
    intro l k hk
    by_cases hl : l ∈ F
    · simp only [g, ite_eq_left hl, norm_zero, u]
      have := hτ.pos l
      positivity
    by_cases hm : m l = 0
    · simp [g, u, hm]
    have h1 := hout l hl hm
    have ht := hτ.pos l
    have h2 : 1 ≤ k.im - l.im := by linarith
    have h3 : 1 ≤ ‖k - l‖ := h2.trans (by simpa using im_le_norm (k - l))
    have h4 := hC (-I * (τ l * (k - l))) (by rw [hre]; positivity)
    have h5 : Real.exp (-t₀ * (-I * ((τ l : ℂ) * (k - l))).re) ≤ 1 := by
      rw [Real.exp_le_one_iff, hre]
      have : 0 ≤ τ l * (k.im - l.im) := by positivity
      nlinarith [hA.pos]
    have h6 : ‖-I * ((τ l : ℂ) * (k - l))‖ = τ l * ‖k - l‖ := by
      rw [norm_mul, norm_neg, norm_I, one_mul, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    have h7 : 1 + ‖k‖ ≤ 2 * (1 + ‖l‖) * ‖k - l‖ := by
      have : ‖k‖ ≤ ‖k - l‖ + ‖l‖ := by simpa using norm_add_le (k - l) l
      nlinarith [norm_nonneg l]
    have h8 : ((τ l * ‖k - l‖) ^ 15)⁻¹ ≤ 2 ^ 15 * ((1 + ‖l‖) / τ l) ^ 15 * ((1 + ‖k‖) ^ 15)⁻¹ := by
      rw [← mul_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
        div_le_iff₀ (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) (h7.trans (le_of_eq ?_)) 15
      field_simp
    simp only [g, ite_eq_right hl, norm_neg, norm_mul, norm_natCast]
    rw [h6] at h4
    calc _ ≤ (m l : ℝ) * (C * (2 ^ 15 * ((1 + ‖l‖) / τ l) ^ 15 * ((1 + ‖k‖) ^ 15)⁻¹) * 1) := by
          gcongr
          exact h4.trans (by gcongr)
      _ = _ := by simp only [u]; ring
  have hg' : ∀ l k : ℂ, -Y < k.im → ‖g l k‖ ≤ u l := fun l k hk => (hg l k hk).trans <|
    mul_le_of_le_one_right (by have := hτ.pos l; simp only [u]; positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg k])))
  have hopen : IsOpen {k : ℂ | -Y < k.im} := isOpen_lt continuous_const continuous_im
  refine ⟨fun k => ∑' l, g l k, ∑' l, u l, tsum_nonneg fun l => ?_, ?_, fun k hk => ?_,
    fun k => ?_, fun k hk => ?_⟩
  · have := hτ.pos l; simp only [u]; positivity
  · refine differentiableOn_tsum_of_summable_norm hu (fun l => ?_) hopen fun l k hk => hg' l k hk
    by_cases hl : l ∈ F
    · simp only [g, ite_eq_left hl]; fun_prop
    by_cases hm : m l = 0
    · simp only [g, hm, Nat.cast_zero, zero_mul, neg_zero, ite_self]; fun_prop
    simp only [g, ite_eq_right hl]
    refine DifferentiableOn.neg (DifferentiableOn.const_mul
      (hA.da.comp (by fun_prop) fun k hk => Or.inl ?_) _)
    have h1 := hout l hl hm
    have hk' : -Y < k.im := hk
    rw [hre]
    exact mul_pos (hτ.pos l) (by linarith)
  · rw [← tsum_mul_right]
    exact tsum_of_norm_bounded (hu.mul_right _).hasSum fun l => hg l k hk
  · rw [Complex.conj_tsum]
    set e : ℂ ≃ ℂ := ⟨fun l => -conj l, fun l => -conj l, fun l => by simp, fun l => by simp⟩
    refine (e.tsum_eq fun l => g l (-conj k)).symm.trans ?_
    refine tsum_congr fun l => ?_
    show g (-conj l) (-conj k) = _
    have h1 : -conj l ∈ F ↔ l ∈ F := by rw [hF, hF, hτ.adm.1]; simp
    have h2 : -I * ((τ l : ℂ) * (-conj k - -conj l)) = conj (-I * (τ l * (k - l))) := by
      simp; ring
    simp only [g, h1, hτ.sym, hτ.adm.1, h2, hA.syma]
    split_ifs <;> simp
  · have h1 : HasProd (fun l => if l ∈ F then fac A τ l k ^ m l else 1)
        (∏ l ∈ F, fac A τ l k ^ m l) := by
      have := hasProd_prod_of_ne_finset_one (L := .unconditional ℂ) (s := F)
        (f := fun l => if l ∈ F then fac A τ l k ^ m l else 1) (fun l hl => ite_eq_right hl)
      rwa [Finset.prod_congr rfl fun l hl => ite_eq_left hl] at this
    have h2 : HasProd (cexp ∘ fun l => g l k) (cexp (∑' l, g l k)) :=
      (Summable.of_norm_bounded hu fun l => hg' l k hk).hasSum.cexp
    refine (h1.mul h2).congr_fun fun l => ?_
    by_cases hl : l ∈ F
    · simp [g, hl]
    by_cases hm : m l = 0
    · simp [g, hm]
    have h3 := hout l hl hm
    simp only [Function.comp_apply, g, ite_eq_right hl, one_mul, fac]
    rw [hA.log _ (Or.inl (by rw [hre]; exact mul_pos (hτ.pos l) (by linarith))), ← Complex.exp_natCast_mul]
    congr 1; ring

theorem Scale.exists_finset (hτ : Scale m τ) (Y : ℝ) :
    ∃ F : Finset ℂ, ∀ l, l ∈ F ↔ m l ≠ 0 ∧ -(Y + 1) < l.im :=
  ⟨(hτ.adm.2 (Y + 1)).toFinset, fun l => by simp⟩

/-- The local form of the product. -/
theorem phi_local (hA : Cut t₀ T A h a) (hτ : Scale m τ) (Y : ℝ) :
    ∃ F : Finset ℂ, (∀ l, l ∈ F ↔ m l ≠ 0 ∧ -(Y + 1) < l.im) ∧
    ∃ s : ℂ → ℂ, ∃ C : ℝ, 0 ≤ C ∧ DifferentiableOn ℂ s {k | -Y < k.im} ∧
      (∀ k : ℂ, -Y < k.im → ‖s k‖ ≤ C * ((1 + ‖k‖) ^ 15)⁻¹) ∧ (∀ k, s (-conj k) = conj (s k)) ∧
      ∀ k : ℂ, -Y < k.im → phi A τ m k = (∏ l ∈ F, fac A τ l k ^ m l) * cexp (s k) := by
  obtain ⟨F, hF⟩ := hτ.exists_finset Y
  obtain ⟨s, C, h0, h1, h2, hs, h3⟩ := phi_half hA hτ Y F hF
  exact ⟨F, hF, s, C, h0, h1, h2, hs, fun k hk => (h3 k hk).tprod_eq⟩

theorem differentiable_phi (hA : Cut t₀ T A h a) (hτ : Scale m τ) :
    Differentiable ℂ (phi A τ m) := fun k => by
  obtain ⟨F, -, s, C, -, h1, -, -, h3⟩ := phi_local hA hτ (|k.im| + 1)
  have hopen : IsOpen {z : ℂ | -(|k.im| + 1) < z.im} := isOpen_lt continuous_const continuous_im
  have hk : k ∈ {z : ℂ | -(|k.im| + 1) < z.im} := by
    have := neg_abs_le k.im; simp only [mem_ofPred]; linarith
  have h4 : DifferentiableOn ℂ (phi A τ m) {z : ℂ | -(|k.im| + 1) < z.im} := by
    refine DifferentiableOn.congr (DifferentiableOn.mul (Differentiable.differentiableOn ?_)
      h1.cexp) h3
    exact Differentiable.fun_finsetProd fun l _ => (differentiable_fac hA l).pow _
  exact h4.differentiableAt (hopen.mem_nhds hk)

theorem phi_conj (hA : Cut t₀ T A h a) (hτ : Scale m τ) (k : ℂ) :
    phi A τ m (-conj k) = conj (phi A τ m k) := by
  obtain ⟨F, hF⟩ := hτ.exists_finset (|k.im| + 1)
  obtain ⟨s, C, h0, h1, h2, -, h3⟩ := phi_half hA hτ (|k.im| + 1) F hF
  have h4 := h3 k (by linarith [neg_abs_le k.im])
  have h5 := h4.map (starRingEnd ℂ) continuous_conj
  rw [← h4.tprod_eq] at h5
  set e : ℂ ≃ ℂ := ⟨fun l => -conj l, fun l => -conj l, fun l => by simp, fun l => by simp⟩
  have h6 : phi A τ m (-conj k) = ∏' l, conj (fac A τ l k ^ m l) := by
    rw [phi, ← e.tprod_eq]
    refine tprod_congr fun l => ?_
    show fac A τ (-conj l) (-conj k) ^ m (-conj l) = _
    rw [fac_conj hA hτ, hτ.adm.1, map_pow]
  rw [h6]
  exact h5.tprod_eq

/-- The zeros of the product. -/
theorem order_phi (hA : Cut t₀ T A h a) (hτ : Scale m τ) (k : ℂ) :
    analyticOrderAt (phi A τ m) k = m k := by
  classical
  obtain ⟨F, hF, s, C, -, h1, -, -, h3⟩ := phi_local hA hτ (|k.im| + 1)
  have hopen : IsOpen {z : ℂ | -(|k.im| + 1) < z.im} := isOpen_lt continuous_const continuous_im
  have hk : k ∈ {z : ℂ | -(|k.im| + 1) < z.im} := by
    have := neg_abs_le k.im; simp only [mem_ofPred]; linarith
  have hdh := hA.dh
  set g : ℂ → ℂ := fun z => (-I * τ k * cexp (h (-I * (τ k * (z - k))))) ^ m k *
    (∏ l ∈ F.erase k, fac A τ l z ^ m l) * cexp (s z)
  have hg : AnalyticAt ℂ g k := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | -(|k.im| + 1) < z.im}) ?_ (hopen.mem_nhds hk)
    refine DifferentiableOn.mul (Differentiable.differentiableOn ?_) h1.cexp
    refine Differentiable.mul (by fun_prop) (Differentiable.fun_finsetProd fun l _ =>
      (differentiable_fac hA l).pow _)
  rw [(differentiable_phi hA hτ).analyticAt k |>.analyticOrderAt_eq_natCast]
  refine ⟨g, hg, ?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by simp) ?_)
      (Complex.exp_ne_zero _))) (Finset.prod_ne_zero_iff.2 fun l hl => pow_ne_zero _ ?_))
      (Complex.exp_ne_zero _)
    · exact_mod_cast (hτ.pos k).ne'
    · rw [Ne, fac_eq_zero hA hτ]; exact (Finset.ne_of_mem_erase hl).symm
  · filter_upwards [hopen.mem_nhds hk] with z hz
    have e : ∏ l ∈ F, fac A τ l z ^ m l =
        fac A τ k z ^ m k * ∏ l ∈ F.erase k, fac A τ l z ^ m l := by
      by_cases hkF : k ∈ F
      · rw [Finset.mul_prod_erase F (fun l => fac A τ l z ^ m l) hkF]
      · have : m k = 0 := by
          by_contra h0
          exact hkF ((hF k).2 ⟨h0, by have := neg_abs_le k.im; linarith⟩)
        rw [this, pow_zero, one_mul, Finset.erase_eq_of_notMem hkF]
    have e2 : fac A τ k z = (z - k) * (-I * τ k * cexp (h (-I * (τ k * (z - k))))) := by
      rw [fac, hA.form]; ring
    rw [h3 z hz, e, e2, mul_pow, smul_eq_mul]
    simp only [g]; ring

theorem phi_ne_zero (hA : Cut t₀ T A h a) (hτ : Scale m τ) {k : ℂ} (hk : m k = 0) :
    phi A τ m k ≠ 0 := by
  have := order_phi hA hτ k
  rw [hk, Nat.cast_zero, ((differentiable_phi hA hτ).analyticAt k).analyticOrderAt_eq_zero] at this
  exact this

theorem stripO_phi (hA : Cut t₀ T A h a) (hτ : Scale m τ) :
    StripO 15 fun k => phi A τ m k - 1 := fun Y => by
  obtain ⟨F, -, s, C, h0, -, h2, -, h3⟩ := phi_local hA hτ (Y + 1)
  obtain ⟨C', h0', hC'⟩ := StripO.finset_prod (n := 15) (f := fun l k => fac A τ l k ^ m l) F
    (fun l _ => (stripO_fac hA hτ l).pow_one_add (m l)) Y
  refine ⟨C' * Real.exp C + C * Real.exp C, by positivity, fun k hk => ?_⟩
  have hk' : -(Y + 1) < k.im := by have := (abs_le.1 hk).1; linarith
  have h4 := h2 k hk'
  have h5 : ‖s k‖ ≤ C := h4.trans (mul_le_of_le_one_right h0
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg k]))))
  have h6 : ‖cexp (s k) - 1‖ ≤ ‖s k‖ * Real.exp ‖s k‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (s k) 1
  simp only [h3 k hk']
  set G := ∏ l ∈ F, fac A τ l k ^ m l
  have e : G * cexp (s k) - 1 = (G - 1) * cexp (s k) + (cexp (s k) - 1) := by ring
  rw [e]
  calc _ ≤ ‖G - 1‖ * ‖cexp (s k)‖ + ‖cexp (s k) - 1‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ C' * ((1 + ‖k‖) ^ 15)⁻¹ * Real.exp C + C * ((1 + ‖k‖) ^ 15)⁻¹ * Real.exp C := by
        gcongr
        · exact hC' k hk
        · exact (Complex.norm_exp_le_exp_norm _).trans (by gcongr)
        · exact h6.trans (by gcongr)
    _ = _ := by ring

/-- The function `P = Φ(k) Φ(-k)`. -/
theorem num_phi (hA : Cut t₀ T A h a) (hτ : Scale m τ) :
    Num fun k => phi A τ m k * phi A τ m (-k) := by
  have d := differentiable_phi hA hτ
  refine ⟨by fun_prop, fun k => by rw [neg_neg, mul_comm], fun k => ?_, fun u => ?_,
    (stripO_phi hA hτ).mul_one_add (stripO_phi hA hτ).comp_neg⟩
  · have := phi_conj hA hτ (-k)
    rw [map_neg] at this
    rw [phi_conj hA hτ, this, map_mul]
  · have h1 := phi_conj hA hτ u
    rw [conj_ofReal] at h1
    have h2 : phi A τ m u ≠ 0 := phi_ne_zero hA hτ (by
      by_contra h; have := hτ.low _ h; simp at this)
    rw [h1, mul_conj, ofReal_re]
    exact normSq_pos.2 h2

end ResonanceSets
