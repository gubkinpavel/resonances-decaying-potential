module

public import ResonanceSets.CutExists
public import ResonanceSets.Growth
public import ResonanceSets.PreData

/-!
# The function `A(-ik)` in horizontal strips; the factor `ω`
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {t₀ T : ℝ} {A h a : ℂ → ℂ}

namespace Cut

theorem T_pos (hA : Cut t₀ T A h a) : 0 < T := hA.pos.trans_le hA.le

theorem differentiable (hA : Cut t₀ T A h a) : Differentiable ℂ A := by
  have := hA.dh
  rw [funext hA.form]; fun_prop

theorem eq_zero_iff (hA : Cut t₀ T A h a) (z : ℂ) : A z = 0 ↔ z = 0 := by
  rw [hA.form]; simp

theorem apply_conj (hA : Cut t₀ T A h a) (z : ℂ) : A (conj z) = conj (A z) := by
  rw [hA.form, hA.form, hA.sym, map_mul, ← exp_conj]

/-- The logarithm of `A(-ik)` when `|Re k| ≥ 1`. -/
theorem norm_log_le (hA : Cut t₀ T A h a) {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
    1 ≤ |k.re| → A (-I * k) = cexp (-a (-I * k)) ∧
      ‖a (-I * k)‖ ≤ Real.exp (C * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ := by
  have hT := hA.T_pos.le
  obtain ⟨C, hC0, hC⟩ := hA.left n hn
  refine ⟨C + (n * 2 + n) + 1, by positivity, fun k hk => ?_⟩
  have him : (-I * k).im = -k.re := by simp
  have hre : (-I * k).re = k.im := by simp
  have h0 : (-I * k).im ≠ 0 := by
    rw [him, neg_ne_zero]; intro h0; rw [h0, abs_zero] at hk; linarith
  refine ⟨hA.log _ (Or.inr h0), (hC _ h0).trans ?_⟩
  rw [him, hre, abs_neg]
  have hy := abs_nonneg k.im
  have h1 : 1 + ‖k‖ ≤ 2 * (1 + |k.im|) * |k.re| := by
    have := norm_le_abs_re_add_abs_im k
    nlinarith
  have h2 : (|k.re| ^ n)⁻¹ ≤ (2 * (1 + |k.im|)) ^ n * ((1 + ‖k‖) ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity), ← mul_pow]
    gcongr
  have h3 : Real.exp (T * max 0 (-k.im)) ≤ Real.exp (1 * wt T |k.im|) := by
    rw [one_mul]
    calc _ ≤ Real.exp (T * |k.im|) := by gcongr; exact max_le hy (neg_le_abs _)
      _ ≤ wt T |k.im| := exp_le_wt hy
      _ ≤ _ := by linarith [Real.add_one_le_exp (wt T |k.im|)]
  have h4 : (2 : ℝ) ^ n ≤ Real.exp (n * 2 * wt T |k.im|) := by
    rw [mul_assoc, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (const_le_exp_wt hT hy (by norm_num)) n
  have h5 := add_pow_le hT hy n
  have h6 := const_le_exp_wt hT hy hC0
  calc _ ≤ Real.exp (C * wt T |k.im|) * ((2 * (1 + |k.im|)) ^ n * ((1 + ‖k‖) ^ n)⁻¹) *
        Real.exp (1 * wt T |k.im|) := by gcongr
    _ = Real.exp (C * wt T |k.im|) * (2 ^ n * (1 + |k.im|) ^ n) * Real.exp (1 * wt T |k.im|) *
        ((1 + ‖k‖) ^ n)⁻¹ := by rw [mul_pow]; ring
    _ ≤ Real.exp (C * wt T |k.im|) * (Real.exp (n * 2 * wt T |k.im|) *
        Real.exp (n * wt T |k.im|)) * Real.exp (1 * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ := by gcongr
    _ = _ := by simp only [add_mul, Real.exp_add]

/-- The sharper bound needed for exponentials. -/
theorem norm_log_le' (hA : Cut t₀ T A h a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
    1 ≤ |k.re| → ‖a (-I * k)‖ ≤ C * wt T |k.im| := by
  obtain ⟨C, hC0, hC⟩ := hA.left 1 le_rfl
  refine ⟨C, hC0, fun k hk => ?_⟩
  have him : (-I * k).im = -k.re := by simp
  have hre : (-I * k).re = k.im := by simp
  have h0 : (-I * k).im ≠ 0 := by
    rw [him, neg_ne_zero]; intro h0; rw [h0, abs_zero] at hk; linarith
  refine (hC _ h0).trans ?_
  have hy := abs_nonneg k.im
  rw [him, hre, abs_neg, pow_one]
  calc _ ≤ C * 1 * Real.exp (T * |k.im|) := by
        have := hA.T_pos
        gcongr
        · exact inv_le_one_of_one_le₀ hk
        · exact max_le hy (neg_le_abs _)
    _ ≤ _ := by rw [mul_one]; gcongr; exact exp_le_wt hy

/-- The bound for `h` when `|Re k| ≤ 1`. -/
theorem norm_h_le (hA : Cut t₀ T A h a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
    |k.re| ≤ 1 → ‖h (-I * k)‖ ≤ C * wt T |k.im| := by
  obtain ⟨C, hC0, hC⟩ := hA.growth
  refine ⟨2 * C, by positivity, fun k hk => (hC _).trans ?_⟩
  have hre : (-I * k).re = k.im := by simp
  have hy := abs_nonneg k.im
  have h1 : ‖-I * k‖ ≤ 1 + |k.im| := by
    rw [norm_mul, norm_neg, norm_I, one_mul]
    linarith [norm_le_abs_re_add_abs_im k]
  have h2 : max 0 (-k.im) ≤ |k.im| := max_le hy (neg_le_abs _)
  have := hA.T_pos
  rw [hre]
  calc _ ≤ C * (1 + (1 + |k.im|)) * Real.exp (T * |k.im|) := by gcongr
    _ ≤ C * (2 * (1 + |k.im|)) * Real.exp (T * |k.im|) := by gcongr; linarith
    _ = _ := by unfold wt; ring

/-- `A(-ik) - 1` decreases faster than any power in the strips. -/
theorem stripE (hA : Cut t₀ T A h a) (n : ℕ) : StripE T n fun k => A (-I * k) - 1 := by
  have hT := hA.T_pos.le
  suffices H : ∀ n : ℕ, 1 ≤ n → StripE T n fun k => A (-I * k) - 1 from
    (H (n + 1) (by omega)).mono (Nat.le_succ n) le_rfl
  intro n hn
  obtain ⟨C₁, h1, hC₁⟩ := hA.norm_log_le hn
  obtain ⟨C₂, h2, hC₂⟩ := hA.norm_log_le'
  obtain ⟨C₃, h3, hC₃⟩ := hA.norm_h_le
  refine ⟨C₁ + C₂ + (2 + 2 + C₃) + (n * 2 + n), by positivity, fun k => ?_⟩
  have hy := abs_nonneg k.im
  have hw := wt_pos (T := T) hy
  rcases le_total 1 |k.re| with hk | hk
  · obtain ⟨e, h4⟩ := hC₁ k hk
    simp only [e]
    have h5 : ‖cexp (-a (-I * k)) - 1‖ ≤ ‖a (-I * k)‖ * Real.exp ‖a (-I * k)‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (-a (-I * k)) 1
    calc _ ≤ Real.exp (C₁ * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ * Real.exp (C₂ * wt T |k.im|) :=
          h5.trans (by gcongr; exact hC₂ k hk)
      _ = Real.exp ((C₁ + C₂) * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ _ := by
          have : 0 ≤ (2 + 2 + C₃) + ((n : ℝ) * 2 + n) := by positivity
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_right (by linarith) hw.le)) (by positivity)
  · have h4 := hC₃ k hk
    have h5 : 1 + ‖k‖ ≤ 2 * (1 + |k.im|) := by linarith [norm_le_abs_re_add_abs_im k]
    have h6 : 2 * (1 + |k.im|) ≤ Real.exp ((2 + 1) * wt T |k.im|) := by
      rw [add_mul, Real.exp_add, one_mul]
      exact mul_le_mul (const_le_exp_wt hT hy (by norm_num)) (add_le_exp_wt hT hy) (by linarith)
        (Real.exp_pos _).le
    have h7 : ‖A (-I * k) - 1‖ ≤ Real.exp ((2 + 1 + C₃) * wt T |k.im|) := by
      have h8 : ‖A (-I * k)‖ ≤ ‖k‖ * Real.exp (C₃ * wt T |k.im|) := by
        rw [hA.form, norm_mul, norm_mul, norm_neg, norm_I, one_mul]
        gcongr
        exact (Complex.norm_exp_le_exp_norm _).trans (by gcongr)
      have h9 : 1 ≤ Real.exp (C₃ * wt T |k.im|) := Real.one_le_exp (by positivity)
      calc _ ≤ ‖A (-I * k)‖ + 1 := (norm_sub_le _ _).trans (by simp)
        _ ≤ ‖k‖ * Real.exp (C₃ * wt T |k.im|) + Real.exp (C₃ * wt T |k.im|) := add_le_add h8 h9
        _ = (1 + ‖k‖) * Real.exp (C₃ * wt T |k.im|) := by ring
        _ ≤ Real.exp ((2 + 1) * wt T |k.im|) * Real.exp (C₃ * wt T |k.im|) := by
            gcongr; exact h5.trans h6
        _ = _ := by rw [← Real.exp_add, ← add_mul]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ ≤ Real.exp ((2 + 1 + C₃) * wt T |k.im|) * (2 * (1 + |k.im|)) ^ n := by gcongr
      _ = Real.exp ((2 + 1 + C₃) * wt T |k.im|) * (2 ^ n * (1 + |k.im|) ^ n) := by rw [mul_pow]
      _ ≤ Real.exp ((2 + 1 + C₃) * wt T |k.im|) * (Real.exp (n * 2 * wt T |k.im|) *
          Real.exp (n * wt T |k.im|)) := by
          gcongr
          · rw [mul_assoc, Real.exp_natCast_mul]
            exact pow_le_pow_left₀ (by norm_num) (const_le_exp_wt hT hy (by norm_num)) n
          · exact add_pow_le hT hy n
      _ = Real.exp ((2 + 1 + C₃ + (n * 2 + n)) * wt T |k.im|) := by
          simp only [add_mul, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hw.le)

/-- The bound for `e^{-h(-ik)}`. -/
theorem norm_exp_neg_h (hA : Cut t₀ T A h a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
    ‖cexp (-h (-I * k))‖ ≤ (1 + ‖k‖) * Real.exp (C * wt T |k.im|) := by
  obtain ⟨C₂, h2, hC₂⟩ := hA.norm_log_le'
  obtain ⟨C₃, h3, hC₃⟩ := hA.norm_h_le
  refine ⟨C₂ + C₃, by positivity, fun k => ?_⟩
  have hw := wt_pos (T := T) (abs_nonneg k.im)
  rcases le_total 1 |k.re| with hk | hk
  · have h0 : -I * k ≠ 0 := by
      intro h0
      have : k = 0 := by simpa using h0
      rw [this] at hk; simp at hk; linarith
    have e : cexp (-h (-I * k)) = -I * k * cexp (a (-I * k)) := by
      have e1 := hA.form (-I * k)
      rw [hA.log _ (Or.inr (by
        rw [show (-I * k).im = -k.re by simp, neg_ne_zero]; intro h0
        rw [h0, abs_zero] at hk; linarith))] at e1
      have e2 : cexp (a (-I * k)) * cexp (-a (-I * k)) = 1 := by rw [← Complex.exp_add]; simp
      have e3 : cexp (h (-I * k)) * cexp (-h (-I * k)) = 1 := by rw [← Complex.exp_add]; simp
      rw [e1] at e2
      linear_combination -cexp (-h (-I * k)) * e2 + (-I * k) * cexp (a (-I * k)) * e3
    rw [e, norm_mul, norm_mul, norm_neg, norm_I, one_mul]
    gcongr
    · linarith [norm_nonneg k]
    · refine (Complex.norm_exp_le_exp_norm _).trans ?_
      gcongr
      exact (hC₂ k hk).trans (by gcongr; linarith)
  · calc _ ≤ Real.exp ((C₂ + C₃) * wt T |k.im|) := by
          refine (Complex.norm_exp_le_exp_norm _).trans ?_
          rw [norm_neg]; gcongr
          exact (hC₃ k hk).trans (by gcongr; linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [norm_nonneg k])

end Cut

/-- `Om` with quantitative bounds in the strips. -/
structure OmE (T : ℝ) (ω M : ℂ → ℂ) : Prop extends Om ω M where
  dM : Differentiable ℂ M
  eM : ∀ k, M (-k) = M k
  sM : ∀ k, M (-conj k) = conj (M k)
  decM : ∀ n, StripE T n fun k => M k - 1
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖ω k‖ ≤ (1 + ‖k‖) * Real.exp (C * wt T |k.im|)

theorem strip_of_growth {ω : ℂ → ℂ} (hT : 0 ≤ T)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖ω k‖ ≤ (1 + ‖k‖) * Real.exp (C * wt T |k.im|)) (Y : ℝ) :
    ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → ‖ω k‖ ≤ C * (1 + ‖k‖) := by
  obtain ⟨C, h0, hC⟩ := h
  refine ⟨Real.exp (C * wt T Y), fun k hk => (hC k).trans ?_⟩
  have hY : 0 ≤ Y := (abs_nonneg _).trans hk
  rw [mul_comm]; unfold wt; gcongr

/-- The exceptional case, `ω = 2ik`. -/
theorem omE_zero (hT : 0 ≤ T) : OmE T (fun k => 2 * I * k) fun _ => 1 := by
  have hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖2 * I * k‖ ≤ (1 + ‖k‖) * Real.exp (C * wt T |k.im|) :=
    ⟨2, by norm_num, fun k => by
      have := const_le_exp_wt hT (abs_nonneg k.im) (c := 2) (by norm_num)
      rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, mul_comm]
      gcongr; linarith⟩
  exact
  { dω := by fun_prop
    sω := fun k => by simp [map_ofNat]
    prod := fun k => by linear_combination -4 * k ^ 2 * I_sq
    ne := fun k hk h => by
      have : k = 0 := by simpa using h
      rw [this] at hk; simp at hk
    neg := fun y hy => by
      rw [show 2 * I * ((y : ℂ) * I) = ((-(2 * y) : ℝ) : ℂ) by
        push_cast; linear_combination 2 * y * I_sq, ofReal_re]; linarith
    asym := ⟨0, by simp⟩
    strip := strip_of_growth hT hg
    zero := Or.inl (by simp)
    dM := by fun_prop
    eM := fun _ => rfl
    sM := fun _ => by simp
    decM := fun n => ⟨0, le_rfl, fun k => by simp; positivity⟩
    growth := hg }

/-- The generic case, `ω = 2ik / A(-ik)`. -/
theorem omE_one (hA : Cut t₀ T A h a) :
    OmE T (fun k => -2 * cexp (-h (-I * k))) fun k => A (-I * k) * A (-I * -k) := by
  have hT := hA.T_pos.le
  have hdh := hA.dh
  have hdA := hA.differentiable
  have hs : ∀ k, -I * -conj k = conj (-I * k) := fun k => by simp
  have hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖-2 * cexp (-h (-I * k))‖ ≤
      (1 + ‖k‖) * Real.exp (C * wt T |k.im|) := by
    obtain ⟨C, h0, hC⟩ := hA.norm_exp_neg_h
    refine ⟨2 + C, by positivity, fun k => ?_⟩
    rw [norm_mul, norm_neg, norm_ofNat, add_mul 2, Real.exp_add]
    calc _ ≤ Real.exp (2 * wt T |k.im|) * ((1 + ‖k‖) * Real.exp (C * wt T |k.im|)) :=
          mul_le_mul (const_le_exp_wt hT (abs_nonneg k.im) (by norm_num)) (hC k) (norm_nonneg _)
            (Real.exp_pos _).le
      _ = _ := by ring
  exact
  { dω := by fun_prop
    sω := fun k => by
      rw [hs, hA.sym, ← map_neg, exp_conj, map_mul, map_neg, map_ofNat]
    prod := fun k => by
      rw [hA.form, hA.form]
      have e1 : cexp (h (-I * k)) * cexp (-h (-I * k)) = 1 := by rw [← Complex.exp_add]; simp
      have e2 : cexp (h (-I * -k)) * cexp (-h (-I * -k)) = 1 := by rw [← Complex.exp_add]; simp
      calc _ = 4 * (-I * k * (-I * -k)) * (cexp (h (-I * k)) * cexp (-h (-I * k))) *
            (cexp (h (-I * -k)) * cexp (-h (-I * -k))) := by ring
        _ = _ := by rw [e1, e2]; linear_combination -4 * k ^ 2 * I_sq
    ne := fun k _ => mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    neg := fun y _ => by
      have e : -I * ((y : ℂ) * I) = (y : ℂ) := by linear_combination -y * I_sq
      have hr : conj (h y) = h y := by rw [← hA.sym, conj_ofReal]
      rw [e, ← conj_eq_iff_re.1 hr, ← ofReal_neg, ← ofReal_exp,
        show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ofReal_re]
      linarith [Real.exp_pos (-(h y).re)]
    asym := by
      obtain ⟨C, hC0, hC⟩ := hA.right 1 le_rfl
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (f := fun k => -2 * cexp (-h (-I * k)) - 2 * I * k)
        (Continuous.continuousOn (by have := hdh.continuous; fun_prop))
      -- strictly inside the half-plane
      have hin : ∀ k : ℂ, 0 < k.im → 1 ≤ ‖k‖ →
          ‖-2 * cexp (-h (-I * k)) - 2 * I * k‖ ≤ 2 * C * Real.exp C := by
        intro k hk hk1
        have hre : (-I * k).re = k.im := by simp
        have hk0 : k ≠ 0 := by rintro rfl; simp at hk
        have h1 := hC (-I * k) (by rw [hre]; exact hk)
        rw [hre, pow_one, norm_mul, norm_neg, norm_I, one_mul] at h1
        have hexp : Real.exp (-t₀ * k.im) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [hA.pos]
        have h2 : ‖a (-I * k)‖ ≤ C * ‖k‖⁻¹ := h1.trans (mul_le_of_le_one_right (by positivity) hexp)
        have h3 : ‖a (-I * k)‖ ≤ C := h2.trans (mul_le_of_le_one_right hC0 (inv_le_one_of_one_le₀ hk1))
        have e : -2 * cexp (-h (-I * k)) - 2 * I * k = 2 * I * k * (cexp (a (-I * k)) - 1) := by
          have e1 := hA.form (-I * k)
          rw [hA.log _ (Or.inl (by rw [hre]; exact hk))] at e1
          have e2 : cexp (a (-I * k)) * cexp (-a (-I * k)) = 1 := by rw [← Complex.exp_add]; simp
          have e3 : cexp (h (-I * k)) * cexp (-h (-I * k)) = 1 := by rw [← Complex.exp_add]; simp
          rw [e1] at e2
          linear_combination 2 * cexp (-h (-I * k)) * e2 + 2 * I * k * cexp (a (-I * k)) * e3
        have h4 : ‖cexp (a (-I * k)) - 1‖ ≤ ‖a (-I * k)‖ * Real.exp ‖a (-I * k)‖ := by
          simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (a (-I * k)) 1
        rw [e, norm_mul, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one]
        calc _ ≤ 2 * ‖k‖ * (C * ‖k‖⁻¹ * Real.exp C) := by gcongr; exact h4.trans (by gcongr)
          _ = _ := by have := norm_pos_iff.2 hk0; field_simp
      refine ⟨max M (2 * C * Real.exp C), fun k hk => ?_⟩
      rcases le_total ‖k‖ 1 with h1 | h1
      · exact (hM k (by simpa using h1)).trans (le_max_left _ _)
      · refine le_max_of_le_right ?_
        have hcont : Continuous fun s : ℝ => ‖-2 * cexp (-h (-I * (k + s * I))) - 2 * I * (k + s * I)‖ := by
          have := hdh.continuous; fun_prop
        have ht : Tendsto (fun s : ℝ => ‖-2 * cexp (-h (-I * (k + s * I))) - 2 * I * (k + s * I)‖)
            (𝓝[>] 0) (𝓝 ‖-2 * cexp (-h (-I * k)) - 2 * I * k‖) := by
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto ht ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : 0 < s := hs
        refine hin _ (by simp; linarith) (h1.trans ?_)
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
          normSq_apply, normSq_apply]
        simp; nlinarith
    strip := strip_of_growth hT hg
    zero := Or.inr (by simp [hA.form])
    dM := by fun_prop
    eM := fun k => by rw [neg_neg, mul_comm]
    sM := fun k => by
      have : -I * - -conj k = conj (-I * -k) := by simp
      rw [hs, this, hA.apply_conj, hA.apply_conj, map_mul]
    decM := fun n => (hA.stripE n).mul_one_add (hA.stripE n).comp_neg hT
    growth := hg }

end ResonanceSets
