module

public import ResonanceSets.Main

/-!
# Finite resonance sets

Existence parts of Theorems 1.2 and 8.5: for a finite multiset the scale in the product can be
taken equal to one, and all functions are controlled by `exp(C (1+Y) e^{TY})` in the strip
`|Im k| ≤ Y`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {S m : ℂ → ℕ} {K : Finset ℝ} {t₀ T : ℝ} {A h a ω M P Q θ : ℂ → ℂ} {ε : ℤ}

theorem StripE.pow_one_add {n : ℕ} {f : ℂ → ℂ} (hT : 0 ≤ T) (hf : StripE T n fun k => f k - 1)
    (m : ℕ) : StripE T n fun k => f k ^ m - 1 := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun k => by simp; positivity⟩
  | succ m ih => exact (ih.mul_one_add hf hT).congr fun k => by rw [pow_succ]

theorem StripE.finset_prod {ι : Type*} {n : ℕ} {f : ι → ℂ → ℂ} (hT : 0 ≤ T) (s : Finset ι)
    (hf : ∀ i ∈ s, StripE T n fun k => f i k - 1) : StripE T n fun k => ∏ i ∈ s, f i k - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun k => by simp; positivity⟩
  | insert i s hi ih =>
    refine ((hf i (Finset.mem_insert_self _ _)).mul_one_add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) hT).congr fun k => ?_
    rw [Finset.prod_insert hi]

/-- The product over a finite multiset. -/
theorem stripE_prodP (hA : Cut t₀ T A h a) (hf : {l | m l ≠ 0}.Finite) :
    StripE T 12 fun k => prodP A (fun _ => 1) m k - 1 := by
  have hT := hA.T_pos.le
  have h1 : ∀ k, phi A (fun _ => 1) m k = ∏ l ∈ hf.toFinset, fac A (fun _ => 1) l k ^ m l :=
    fun k => tprod_eq_prod fun l hl => by
      have : m l = 0 := by simpa using hl
      rw [this, pow_zero]
  have h2 : StripE T 12 fun k => phi A (fun _ => 1) m k - 1 := by
    refine (StripE.finset_prod hT hf.toFinset (f := fun l k => fac A (fun _ => 1) l k ^ m l)
      fun l _ => StripE.pow_one_add hT ?_ _).congr fun k => by rw [h1]
    exact ((hA.stripE 12).comp_sub l hT).congr fun k => by simp [fac]
  exact h2.mul_one_add h2.comp_neg hT

theorem stripE_G_sub (hT : 0 < T) (hω : OmE T ω M) (hP : StripE T 12 fun k => P k - 1)
    (hQ : QF (T / 6) Q θ) (c : ℝ) : StripE T 12 fun k => P k * cexp (c * Q k ^ 6) - M k := by
  obtain ⟨C, h0, hC⟩ := hQ.decQ c
  obtain ⟨-, h2, -⟩ := StripE.of_exp h0 hC
  exact ((hP.mul_one_add h2 hT.le).sub (hω.decM 12) hT.le).congr fun k => by ring

/-- The bounds for the scattering data on the lines `Im k = Y`. -/
theorem Built.lineBounds {c : ℝ} {w b D B : ℂ → ℂ} (h : Built S K P ω M Q c w b D B) (hT : 0 < T)
    (hω : OmE T ω M) (hG : StripE T 12 fun k => P k * cexp (c * Q k ^ 6) - M k) :
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y, Y₀ ≤ Y → LineBound w b Y (Real.exp (C * wt T Y)) ∧
      LineBound w (fun k => b (-k)) Y (C * (1 + Y)⁻¹) := by
  obtain ⟨C₁, R, hC₁, hR⟩ := h.comp
  obtain ⟨C₂, hC₂, hD⟩ := h.db.asymD
  obtain ⟨C₃, hC₃, hB1, hB2⟩ := h.db.boundB
  obtain ⟨C₄, hC₄, hG'⟩ := hG
  obtain ⟨C₅, hC₅, hω'⟩ := hω.growth
  obtain ⟨C₆, hω''⟩ := hω.asym
  set C₀ := C₁ * C₁ * C₂ * C₃ * 2
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀ + (C₄ + C₅), max (max R |C₆|) 1, by positivity, le_max_right _ _, fun Y hY => ?_⟩
  have hYR : R ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hY6 : |C₆| ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  have hY0 : 0 ≤ Y := by linarith
  have main : ∀ u : ℝ, ∃ k : ℂ, k = ln Y u ∧ k.im = Y ∧ Y ≤ ‖k‖ ∧ ω k ≠ 0 ∧ D k ≠ 0 ∧
      ‖k‖ ≤ ‖ω k‖ := fun u => by
    have him : (ln Y u).im = Y := by simp [ln]
    have hn : Y ≤ ‖ln Y u‖ := by
      have := (le_abs_self _).trans (abs_im_le_norm (ln Y u)); rwa [him] at this
    refine ⟨_, rfl, him, hn, hω.ne _ (by rw [him]; linarith), (hD _ (by rw [him]; exact hY0)).1, ?_⟩
    have h1 := hω'' (ln Y u) (by rw [him]; exact hY0)
    have h2 : ‖2 * I * ln Y u‖ = 2 * ‖ln Y u‖ := by simp
    have h3 := norm_sub_norm_le (2 * I * ln Y u) (ω (ln Y u))
    rw [h2, norm_sub_rev] at h3
    linarith [le_abs_self C₆]
  constructor <;> intro u <;> obtain ⟨k, e, him, hn, hωk, hDk, hωn⟩ := main u <;> rw [← e]
  · have h1 := (hR k (hYR.trans hn)).1
    have h2 := (hR k (hYR.trans hn)).2
    have hk0 : 0 < ‖k‖ := by linarith
    have hp : 0 < ‖ω k * D k‖ := norm_pos_iff.2 (mul_ne_zero hωk hDk)
    have hw : 0 < ‖w k‖ := by
      by_contra h3; have := norm_nonneg (w k); nlinarith
    have hDi := (hD k (by rw [him]; exact hY0)).2.1
    rw [norm_inv] at hDi
    have hDp : 0 < ‖D k‖ := norm_pos_iff.2 hDk
    have h3 : ‖w k‖⁻¹ ≤ C₁ * (C₂ * ‖k‖⁻¹) := by
      rw [inv_le_iff_one_le_mul₀ hw]
      calc (1 : ℝ) = (‖D k‖⁻¹ * ‖ω k‖⁻¹) * ‖ω k * D k‖ := by
            rw [norm_mul]; have := norm_pos_iff.2 hωk; field_simp
        _ ≤ (C₂ * ‖k‖⁻¹) * (C₁ * ‖w k‖) := by gcongr
        _ = _ := by ring
    have h4 := hω' (-k)
    have h5 := hG' k
    have h6 := hB2 k (by rw [him]; exact hY0)
    rw [neg_im, abs_neg, norm_neg, him, abs_of_nonneg hY0] at h4
    rw [him, abs_of_nonneg hY0] at h5
    have h7 : (1 + ‖k‖) * ‖k‖⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hk0]; linarith
    have h8 : ((1 + ‖k‖) ^ 6)⁻¹ ≤ ((1 + ‖k‖) ^ 5)⁻¹ := by
      gcongr <;> linarith
    have h9 := const_le_exp_wt hT.le hY0 hC₀
    rw [norm_div, div_eq_mul_inv]
    calc _ ≤ C₁ * (‖ω (-k)‖ * ‖B k‖) * (C₁ * (C₂ * ‖k‖⁻¹)) := by
          rw [← norm_mul]; gcongr
      _ ≤ C₁ * (((1 + ‖k‖) * Real.exp (C₅ * wt T Y)) * (C₃ * (1 + ‖k‖) ^ 6 *
          (Real.exp (C₄ * wt T Y) * ((1 + ‖k‖) ^ 12)⁻¹))) * (C₁ * (C₂ * ‖k‖⁻¹)) := by
          gcongr
          exact h6.trans (by gcongr)
      _ = C₁ * C₁ * C₂ * C₃ * ((1 + ‖k‖) * ‖k‖⁻¹) * Real.exp ((C₄ + C₅) * wt T Y) *
          ((1 + ‖k‖) ^ 6)⁻¹ := by
          have : 1 + ‖k‖ ≠ 0 := by positivity
          rw [add_mul C₄, Real.exp_add]; field_simp
      _ ≤ C₀ * Real.exp ((C₄ + C₅) * wt T Y) * ((1 + ‖k‖) ^ 5)⁻¹ := by
          simp only [C₀]; gcongr
      _ ≤ Real.exp (C₀ * wt T Y) * Real.exp ((C₄ + C₅) * wt T Y) * ((1 + ‖k‖) ^ 5)⁻¹ := by
          gcongr
      _ = _ := by rw [← Real.exp_add, ← add_mul]
  · have h1 := (hR (-k) (by rw [norm_neg]; exact hYR.trans hn)).1
    have h2 := (hR k (hYR.trans hn)).2
    rw [neg_neg] at h1
    have hωp : 0 < ‖ω k‖ := norm_pos_iff.2 hωk
    have hDp : 0 < ‖D k‖ := norm_pos_iff.2 hDk
    have hp : 0 < ‖ω k * D k‖ := norm_pos_iff.2 (mul_ne_zero hωk hDk)
    have hw : 0 < ‖w k‖ := by
      by_contra h3; have := norm_nonneg (w k); nlinarith
    have hDi := (hD k (by rw [him]; exact hY0)).2.1
    rw [norm_inv] at hDi
    have h3 : ‖w k‖⁻¹ ≤ C₁ * (C₂ * ‖ω k‖⁻¹) := by
      rw [inv_le_iff_one_le_mul₀ hw]
      calc (1 : ℝ) = (‖D k‖⁻¹ * ‖ω k‖⁻¹) * ‖ω k * D k‖ := by rw [norm_mul]; field_simp
        _ ≤ (C₂ * ‖ω k‖⁻¹) * (C₁ * ‖w k‖) := by gcongr
        _ = _ := by ring
    have h6 := hB1 k (by rw [him]; exact hY0)
    rw [norm_div, div_eq_mul_inv]
    calc _ ≤ C₁ * (‖ω k‖ * ‖B (-k)‖) * (C₁ * (C₂ * ‖ω k‖⁻¹)) := by rw [← norm_mul]; gcongr
      _ = C₁ * C₁ * C₂ * ‖B (-k)‖ := by field_simp
      _ ≤ C₁ * C₁ * C₂ * (C₃ * ((1 + ‖k‖) ^ 6)⁻¹) := by gcongr
      _ = C₁ * C₁ * C₂ * C₃ * (1 + ‖k‖)⁻¹ * ((1 + ‖k‖) ^ 5)⁻¹ := by
          rw [pow_succ' (1 + ‖k‖) 5, mul_inv]; ring
      _ ≤ (C₀ + (C₄ + C₅)) * (1 + Y)⁻¹ * ((1 + ‖k‖) ^ 5)⁻¹ := by
          gcongr
          simp only [C₀]
          have : 0 ≤ C₁ * C₁ * C₂ * C₃ := by positivity
          linarith

/-- The choice `Y = a log(2+x)`. -/
theorem exponent_eventually (C : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop,
    C * wt (1 / (2 * a)) (a * Real.log (2 + x)) - 2 * (a * Real.log (2 + x)) * x ≤
      -a * x * Real.log (2 + x) - Real.log 4 := by
  have h1 : Tendsto (fun x : ℝ => Real.log (2 + x)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h2 : Tendsto (fun x : ℝ => Real.sqrt (2 + x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  filter_upwards [h1.eventually_ge_atTop (1 + a⁻¹), h2.eventually_ge_atTop
    ((2 * |C| + 2 + Real.log 4) / 1 + 2 * a⁻¹ * Real.log 4), eventually_ge_atTop 0] with x hL hs hx
  set L := Real.log (2 + x)
  set s := Real.sqrt (2 + x)
  have hs2 : s ^ 2 = 2 + x := Real.sq_sqrt (by linarith)
  have e : Real.exp (1 / (2 * a) * (a * L)) = s := by
    simp only [s, L]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
    congr 1; field_simp
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hai : 0 < a⁻¹ := by positivity
  have hL1 : 1 ≤ L := by linarith
  have haL : 1 ≤ a * L := by
    have : a * (1 + a⁻¹) ≤ a * L := by gcongr
    rw [mul_add, mul_inv_cancel₀ ha.ne'] at this; linarith
  have hsC : 2 * |C| + 2 + Real.log 4 ≤ s := by
    have : 0 ≤ 2 * a⁻¹ * Real.log 4 := by positivity
    rw [div_one] at hs; linarith
  have hs1 : 1 ≤ s := by linarith [abs_nonneg C]
  unfold wt
  rw [e]
  have h5 : C * ((1 + a * L) * s) ≤ |C| * (2 * (a * L) * s) := by
    calc _ ≤ |C| * ((1 + a * L) * s) := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr; linarith
  have h6 : 2 * |C| * s + Real.log 4 ≤ x := by
    have : (2 * |C| + 2 + Real.log 4) * s ≤ s * s := by gcongr
    nlinarith
  have h7 : a * L * (2 * |C| * s + Real.log 4) ≤ a * L * x := by gcongr
  nlinarith

/-- Existence of a potential with finitely many resonances and prescribed decay. -/
theorem finite_main (hS : InLowerHalfPlane S) (hsymm : ∀ z, S (-conj z) = S z)
    (hfin : {z | S z ≠ 0}.Finite) (hpos : ∀ κ ∈ K, 0 < κ) (hε : ε = 1 ∨ ε = -1)
    (hp : ParityCondition S K ε) {a : ℝ} (ha : 0 < a) :
    ∃ V : ℝ → ℝ, V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧ HasResonanceSet V (addEigen S K) ∧
      (jostFunction V 0 = 0 ↔ ε = 1) ∧ (∀ x ≤ 0, V x = 0) ∧
      ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|)) := by
  have hadm : Admissible S := ⟨hsymm, fun N => hfin.subset fun z hz => hz.1⟩
  have hfin' : {z | addLow S K z ≠ 0}.Finite := by
    refine (hfin.union (K.finite_toSet.image fun κ : ℝ => -((κ : ℂ) * I))).subset fun z hz => ?_
    by_cases h : z.re = 0 ∧ -z.im ∈ K
    · right; exact ⟨-z.im, h.2, by apply Complex.ext <;> simp [h.1]⟩
    · left; simpa [addLow, h] using hz
  set T := 1 / (2 * a)
  have hT : 0 < T := by positivity
  obtain ⟨t₀, A, h, a', hCut⟩ := exists_cut hT
  obtain ⟨ω, M, hω, hω0, hωs⟩ := exists_omE hCut hε
  have hτ := scale_one (addLow_low hS hpos) (addLow_adm (K := K) hadm) hfin'
  obtain ⟨Q, θ, hQ⟩ := exists_QF (β := T / 6) (by positivity)
  obtain ⟨c₀, -, hc⟩ := exists_built hCut hτ hS hpos hω hQ hωs hp
  obtain ⟨w, b, D, B, hB⟩ := hc c₀ le_rfl
  obtain ⟨U, h1, h2, h3, h4, h5, h6⟩ := hB.data.exists_potential hB.decay
  obtain ⟨g1, g2, g3⟩ := hB.potential hS hpos hω0 h2 h3 h4
  obtain ⟨C, Y₀, hC, hY₀, hL⟩ := hB.lineBounds hT hω (stripE_G_sub hT hω (stripE_prodP hCut hfin') hQ c₀)
  have hneg : ∀ x : ℝ, 0 ≤ x → U (-x) = 0 := fun x hx => by
    have t1 : Tendsto (fun Y : ℝ => C * (1 + Y)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul C
    have t2 : Tendsto (fun Y : ℝ => 16 * Real.pi * (C * (1 + Y)⁻¹)) atTop (𝓝 0) := by
      simpa using t1.const_mul (16 * Real.pi)
    have : |U (-x)| ≤ 0 := by
      refine ge_of_tendsto t2 ?_
      filter_upwards [eventually_ge_atTop Y₀, eventually_ge_atTop (topY K), eventually_ge_atTop 0,
        t1.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with Y y1 y2 y3 y4
      have y5 : C * (1 + Y)⁻¹ * Real.exp (-2 * Y * x) ≤ C * (1 + Y)⁻¹ := by
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        nlinarith
      exact (h6 Y _ y2 (hL Y y1).2 x (y5.trans y4)).trans (by gcongr)
    exact abs_nonpos_iff.1 this
  refine ⟨U, g1, h1, h2, g2, g3, fun x hx => by simpa using hneg (-x) (by linarith), ?_⟩
  -- the decay on the right
  have hY : Tendsto (fun x : ℝ => a * Real.log (2 + x)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)).const_mul_atTop ha
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((hY.eventually_ge_atTop Y₀).and
    ((hY.eventually_ge_atTop (topY K)).and ((exponent_eventually C ha).and (eventually_ge_atTop 0))))
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := |X|)).exists_bound_of_continuousOn
    h1.continuousOn
  set E : ℝ → ℝ := fun x => Real.exp (-a * |x| * Real.log (2 + |x|))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 ⟨le_rfl, abs_nonneg X⟩)
  refine ⟨16 * Real.pi + N * Real.exp (a * |X| * Real.log (2 + |X|)), fun x => ?_⟩
  have hNE : 0 ≤ N * Real.exp (a * |X| * Real.log (2 + |X|)) := by positivity
  rcases le_total x 0 with hx | hx
  · have := hneg (-x) (by linarith)
    rw [neg_neg] at this
    rw [this, abs_zero]; positivity
  rw [abs_of_nonneg hx]
  rcases le_total |X| x with hxX | hxX
  · obtain ⟨y1, y2, y3, -⟩ := hX x ((le_abs_self X).trans hxX)
    have y4 : Real.exp (C * wt T (a * Real.log (2 + x))) * Real.exp (-2 * (a * Real.log (2 + x)) * x) ≤
        Real.exp (-a * x * Real.log (2 + x)) / 4 := by
      rw [← Real.exp_add]
      calc _ ≤ Real.exp (-a * x * Real.log (2 + x) - Real.log 4) := by gcongr; linarith
        _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
    have y5 : Real.exp (-a * x * Real.log (2 + x)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
      have : 0 ≤ a * x * Real.log (2 + x) := by positivity
      linarith)
    refine (h5 _ _ y2 (hL _ y1).1 x (y4.trans (by linarith))).trans ?_
    have hE := Real.exp_pos (-a * x * Real.log (2 + x))
    calc _ ≤ 16 * Real.pi * (Real.exp (-a * x * Real.log (2 + x)) / 4) := by gcongr
      _ ≤ 16 * Real.pi * Real.exp (-a * x * Real.log (2 + x)) := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith
  · have hl : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
    calc _ ≤ N * 1 := by rw [mul_one]; exact hN x ⟨hx, hxX⟩
      _ ≤ N * (Real.exp (a * |X| * Real.log (2 + |X|)) * Real.exp (-a * x * Real.log (2 + x))) := by
          gcongr
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have : a * x * Real.log (2 + x) ≤ a * |X| * Real.log (2 + |X|) := by gcongr
          linarith
      _ = N * Real.exp (a * |X| * Real.log (2 + |X|)) * Real.exp (-a * x * Real.log (2 + x)) := by
          ring
      _ ≤ _ := by gcongr; have := Real.pi_pos; linarith

/-- **Theorem 1.2**, existence. -/
theorem finite_noEigen_main (hS : InLowerHalfPlane S) (hsymm : ∀ z, S (-conj z) = S z)
    (hfin : {z | S z ≠ 0}.Finite) {a : ℝ} (ha : 0 < a) (Exceptional : Prop) :
    ∃ V : ℝ → ℝ, V ≠ 0 ∧ Continuous V ∧ NoEigenvalues V ∧ HasResonanceSet V S ∧
      (jostFunction V 0 = 0 ↔ Exceptional) ∧ (∀ x ≤ 0, V x = 0) ∧
      ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|)) := by
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε = 1 ↔ Exceptional) := by
    by_cases hE : Exceptional
    · exact ⟨1, Or.inl rfl, by simp [hE]⟩
    · exact ⟨-1, Or.inr rfl, by simp [hE]⟩
  obtain ⟨V, h1, h2, h3, h4, h5, h6, h7⟩ :=
    finite_main (K := ∅) hS hsymm hfin (by simp) hε (parity_empty S ε) ha
  rw [addEigen_empty] at h4
  exact ⟨V, h1, h2, noEigenvalues_of_resonanceSet h3 hS h4, h4, h5.trans he, h6, h7⟩

end ResonanceSets
