module

public import ResonanceSets.RateLower

/-!
# The sharp rate: decay of the potential

Proposition 7.2, (7.3): if `b = e^{ia sin(βk)} b₀`, then `|V(x)| ≤ e^{-d x log x}` near `+∞` for every
`d < 2/|β|`. The line `Im k = Y` of the Marchenko equation is chosen as `Y = |β|⁻¹ log x`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set Real

namespace ResonanceSets

variable {V : ℝ → ℝ} {w b : ℂ → ℂ} {K : Finset ℝ}

/-- Size of `b / w` on high lines. -/
theorem lineBound_sin (h : ScatData w b K) {b₀ : ℂ → ℂ} {C A a β : ℝ} (hC : 0 ≤ C)
    (hb₀ : ∀ k : ℂ, ‖b₀ k‖ ≤ C * Real.exp (A * |k.im|) * ((1 + ‖k‖) ^ 4)⁻¹)
    (hbb : ∀ k, b k = cexp (I * (a * Complex.sin (β * k))) * b₀ k) :
    ∃ Y₀ : ℝ, ∀ Y, Y₀ ≤ Y →
      LineBound w b Y (2 * C * Real.exp (A * Y + |a| * Real.exp (|β| * Y))) := by
  obtain ⟨R, hR, hw⟩ := h.norm_w_ge
  refine ⟨max R 1, fun Y hY u => ?_⟩
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  set k := ln Y u
  have him : k.im = Y := ln_im Y u
  have hkY : Y ≤ ‖k‖ := by
    rw [← him]; exact (le_abs_self _).trans (abs_im_le_norm k)
  have h1 := hw k (by rw [him]; linarith) ((le_max_left _ _).trans (hY.trans hkY))
  have h2 : (1 + ‖k‖) / 2 ≤ ‖w k‖ := by linarith
  have h3 : ‖cexp (I * (a * Complex.sin (β * k)))‖ ≤ Real.exp (|a| * Real.exp (|β| * Y)) := by
    rw [norm_exp_sin, him]
    gcongr
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul]
    have h4 : |Real.sinh (β * Y)| ≤ Real.exp (|β| * Y) := by
      rw [Real.abs_sinh, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Y), Real.sinh_eq]
      linarith [Real.exp_pos (|β| * Y), Real.exp_pos (-(|β| * Y))]
    calc _ ≤ |a| * (1 * Real.exp (|β| * Y)) := by gcongr; exact Real.abs_cos_le_one _
      _ = _ := by rw [one_mul]
  have h5 := hb₀ k
  rw [him, abs_of_nonneg (by linarith : 0 ≤ Y)] at h5
  have hk0 : 0 < 1 + ‖k‖ := by positivity
  rw [norm_div, hbb, norm_mul, div_le_iff₀ (lt_of_lt_of_le (by positivity) h2)]
  calc _ ≤ Real.exp (|a| * Real.exp (|β| * Y)) * (C * Real.exp (A * Y) * ((1 + ‖k‖) ^ 4)⁻¹) := by
        gcongr
    _ = 2 * C * Real.exp (A * Y + |a| * Real.exp (|β| * Y)) * ((1 + ‖k‖) ^ 5)⁻¹ *
        ((1 + ‖k‖) / 2) := by rw [Real.exp_add]; field_simp
    _ ≤ _ := by gcongr

/-- Decay of the potential from the bounds on the lines. -/
theorem decay_of_lines {U : ℝ → ℝ} {C A a c Y₀ d : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hd : d < 2 / c)
    (h : ∀ Y S, Y₀ ≤ Y → S = C * Real.exp (A * Y + |a| * Real.exp (c * Y)) →
      ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 → |U x| ≤ 16 * π * (S * Real.exp (-2 * Y * x))) :
    ∀ᶠ x in atTop, |U x| ≤ Real.exp (-(d * (x * Real.log x))) := by
  set δ := 2 / c - d
  have hδ : 0 < δ := by simp only [δ]; linarith
  set M := 16 * π * (C + 1)
  have hM : 0 < M := by positivity
  have e1 : ∀ᶠ x in atTop, max (c * Y₀) ((|a| + |A / c| + 1) / δ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have e2 : ∀ᶠ x in atTop, max 1 (Real.log M) ≤ x := eventually_ge_atTop _
  have e3 : ∀ᶠ x in atTop, (|a| + |A / c| + 1) / (2 / c) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [e1, e2, e3] with x h1 h2 h3
  have hx1 : 1 ≤ x := (le_max_left _ _).trans h2
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  set Y := Real.log x / c
  have hY : Y₀ ≤ Y := by
    simp only [Y]; rw [le_div_iff₀ hc, mul_comm]; exact (le_max_left _ _).trans h1
  set S := C * Real.exp (A * Y + |a| * Real.exp (c * Y))
  have hcY : Real.exp (c * Y) = x := by
    rw [show c * Y = Real.log x by simp only [Y]; field_simp, Real.exp_log hx0]
  have hS : S * Real.exp (-2 * Y * x) =
      C * Real.exp (A / c * Real.log x + |a| * x - 2 / c * (x * Real.log x)) := by
    simp only [S]; rw [hcY, mul_assoc, ← Real.exp_add]; congr 2; simp only [Y]; ring
  have h5 : A / c * Real.log x ≤ |A / c| * x := by
    calc _ ≤ |A / c| * Real.log x := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have h6 : Real.log M ≤ x := (le_max_right _ _).trans h2
  have h7 : |a| + |A / c| + 1 ≤ Real.log x * δ := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans h1)
  have h8 : (|a| + |A / c| + 1) * x ≤ δ * (x * Real.log x) := by nlinarith
  have h9 : (|a| + |A / c| + 1) * x ≤ 2 / c * (x * Real.log x) := by
    have := (div_le_iff₀ (by positivity)).1 h3
    nlinarith
  have hMx : M ≤ Real.exp x := (Real.log_le_iff_le_exp hM).1 h6
  set E := A / c * Real.log x + |a| * x - 2 / c * (x * Real.log x)
  have h10 : M * Real.exp E ≤ Real.exp (x + E) := by rw [Real.exp_add]; gcongr
  have h11 : x + E ≤ 0 := by simp only [E]; linarith
  have h12 : x + E ≤ -(d * (x * Real.log x)) := by
    have : δ * (x * Real.log x) = 2 / c * (x * Real.log x) - d * (x * Real.log x) := by
      simp only [δ]; ring
    simp only [E]; linarith
  have hπ := Real.pi_gt_three
  have hCM : 16 * π * C ≤ M := by simp only [M]; nlinarith
  have h13 : 4 * C ≤ M := by simp only [M]; nlinarith
  have hE := Real.exp_pos E
  have h14 : M * Real.exp E ≤ 1 := h10.trans (Real.exp_le_one_iff.2 h11)
  refine (h Y S hY rfl x ?_).trans ?_
  · rw [hS]; nlinarith
  · rw [hS, ← mul_assoc]
    exact ((mul_le_mul_of_nonneg_right hCM hE.le).trans h10).trans (Real.exp_le_exp.2 h12)

/-- The rate as a lower limit. -/
theorem liminf_rate {U : ℝ → ℝ} {ρ : ℝ}
    (h1 : ∀ d < ρ, ∀ᶠ x in atTop, |U x| ≤ Real.exp (-(d * (x * Real.log x))))
    (h2 : ∀ d, ρ < d → ¬ ∀ᶠ x in atTop, |U x| ≤ Real.exp (-(d * (x * Real.log x)))) :
    liminf (fun x : ℝ => ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖U x‖ₑ) atTop
      = (ρ : EReal) := by
  have key : ∀ᶠ x : ℝ in atTop, ∀ d : ℝ,
      (d : EReal) ≤ ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖U x‖ₑ ↔
        |U x| ≤ Real.exp (-(d * (x * Real.log x))) := by
    filter_upwards [eventually_gt_atTop 1] with x hx d
    have hm : 0 < x * Real.log x := mul_pos (by linarith) (Real.log_pos hx)
    rw [abs_of_pos (by linarith : 0 < x)]
    rcases eq_or_ne (U x) 0 with h0 | h0
    · simp only [h0, eNorm_zero, ENNReal.log_zero, EReal.neg_bot, abs_zero]
      rw [EReal.coe_mul_top_of_pos (inv_pos.2 hm)]
      simp [(Real.exp_pos _).le]
    · have hU := abs_pos.2 h0
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.log_ofReal_of_pos hU, ← EReal.coe_neg,
        ← EReal.coe_mul, EReal.coe_le_coe_iff, ← Real.log_le_iff_le_exp hU, inv_mul_eq_div,
        le_div_iff₀ hm]
      constructor <;> intro h <;> linarith
  apply le_antisymm
  · by_contra hc
    obtain ⟨d, hd1, hd2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hc)
    refine h2 d (EReal.coe_lt_coe_iff.1 hd1) ?_
    filter_upwards [key, eventually_lt_of_lt_liminf hd2] with x hx h
    exact (hx d).1 h.le
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun d hd => le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [key, h1 d (EReal.coe_lt_coe_iff.1 hd)] with x hx h
    exact (hx d).2 h

/-- The same at `-∞`. -/
theorem liminf_rate_neg {U : ℝ → ℝ} {ρ : ℝ}
    (h : liminf (fun x : ℝ => ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖U (-x)‖ₑ) atTop
      = (ρ : EReal)) :
    liminf (fun x : ℝ => ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖U x‖ₑ) atBot
      = (ρ : EReal) := by
  rw [← h, ← Filter.map_neg_atTop, ← Filter.liminf_comp]
  simp [Function.comp_def]

end ResonanceSets
