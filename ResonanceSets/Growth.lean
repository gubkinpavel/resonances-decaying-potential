module

public import ResonanceSets.StripO

/-!
# Decay in strips with controlled constants
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace ResonanceSets

/-- The weight `(1+y) e^{Ty}`. -/
def wt (T y : ℝ) : ℝ := (1 + y) * Real.exp (T * y)

/-- `f = O((1+|k|)^{-n})` in horizontal strips, with the constant `exp(C (1+|Im k|) e^{T|Im k|})`. -/
def StripE (T : ℝ) (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖f k‖ ≤ Real.exp (C * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹

section
variable {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 ≤ y)
include hT hy

theorem one_le_wt : 1 ≤ wt T y := by
  have : 1 ≤ Real.exp (T * y) := Real.one_le_exp (by positivity)
  unfold wt; nlinarith

omit hT in
theorem exp_le_wt : Real.exp (T * y) ≤ wt T y :=
  le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)

theorem add_le_wt : 1 + y ≤ wt T y :=
  le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))

theorem add_le_exp_wt : 1 + y ≤ Real.exp (wt T y) :=
  (add_le_wt hT hy).trans ((by linarith : wt T y ≤ wt T y + 1).trans (Real.add_one_le_exp _))

theorem add_pow_le (n : ℕ) : (1 + y) ^ n ≤ Real.exp (n * wt T y) := by
  rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (by linarith) (add_le_exp_wt hT hy) n

theorem const_le_exp_wt {c : ℝ} (hc : 0 ≤ c) : c ≤ Real.exp (c * wt T y) := by
  have := one_le_wt hT hy
  calc c ≤ c * wt T y := le_mul_of_one_le_right hc this
    _ ≤ _ := by linarith [Real.add_one_le_exp (c * wt T y)]

end

theorem wt_mono {T T' y : ℝ} (h : T ≤ T') (hy : 0 ≤ y) : wt T y ≤ wt T' y := by
  unfold wt; gcongr

theorem wt_pos {T y : ℝ} (hy : 0 ≤ y) : 0 < wt T y := by unfold wt; positivity

namespace StripE

variable {T T' : ℝ} {n m : ℕ} {f g : ℂ → ℂ}

theorem mono (h : StripE T n f) (hm : m ≤ n) (hT : T ≤ T') : StripE T' m f := by
  obtain ⟨C, h0, hC⟩ := h
  refine ⟨C, h0, fun k => (hC k).trans ?_⟩
  have := wt_mono hT (abs_nonneg k.im)
  gcongr
  linarith [norm_nonneg k]

theorem stripO (h : StripE T n f) (hT : 0 ≤ T) : StripO n f := fun Y => by
  obtain ⟨C, h0, hC⟩ := h
  refine ⟨Real.exp (C * wt T Y), (Real.exp_pos _).le, fun k hk => (hC k).trans ?_⟩
  have hY : 0 ≤ Y := (abs_nonneg _).trans hk
  unfold wt
  gcongr

theorem add (hf : StripE T n f) (hg : StripE T n g) (hT : 0 ≤ T) :
    StripE T n fun k => f k + g k := by
  obtain ⟨C, h0, hC⟩ := hf
  obtain ⟨C', h0', hC'⟩ := hg
  refine ⟨2 + (C + C'), by positivity, fun k => ?_⟩
  have hw := wt_pos (T := T) (abs_nonneg k.im)
  have h2 := const_le_exp_wt hT (abs_nonneg k.im) (c := 2) (by norm_num)
  have e1 : Real.exp (C * wt T |k.im|) ≤ Real.exp ((C + C') * wt T |k.im|) := by gcongr; linarith
  have e2 : Real.exp (C' * wt T |k.im|) ≤ Real.exp ((C + C') * wt T |k.im|) := by gcongr; linarith
  rw [add_mul 2, Real.exp_add]
  calc _ ≤ Real.exp (C * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ +
        Real.exp (C' * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ :=
        (norm_add_le _ _).trans (add_le_add (hC k) (hC' k))
    _ ≤ Real.exp ((C + C') * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ +
        Real.exp ((C + C') * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ := by gcongr
    _ = 2 * Real.exp ((C + C') * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ := by ring
    _ ≤ _ := by gcongr

theorem neg (hf : StripE T n f) : StripE T n fun k => -f k := by
  obtain ⟨C, h0, hC⟩ := hf
  exact ⟨C, h0, by simpa using hC⟩

theorem sub (hf : StripE T n f) (hg : StripE T n g) (hT : 0 ≤ T) :
    StripE T n fun k => f k - g k := by
  simpa [sub_eq_add_neg] using hf.add hg.neg hT

theorem mul (hf : StripE T n f) (hg : StripE T m g) : StripE T (n + m) fun k => f k * g k := by
  obtain ⟨C, h0, hC⟩ := hf
  obtain ⟨C', h0', hC'⟩ := hg
  refine ⟨C + C', by positivity, fun k => ?_⟩
  rw [norm_mul, pow_add, mul_inv, add_mul, Real.exp_add]
  calc _ ≤ Real.exp (C * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ *
        (Real.exp (C' * wt T |k.im|) * ((1 + ‖k‖) ^ m)⁻¹) :=
        mul_le_mul (hC k) (hC' k) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem const (c : ℂ) (hT : 0 ≤ T) : StripE T 0 fun _ => c :=
  ⟨‖c‖, norm_nonneg _, fun k => by
    simpa using const_le_exp_wt hT (abs_nonneg k.im) (norm_nonneg c)⟩

theorem const_mul (c : ℂ) (hf : StripE T n f) (hT : 0 ≤ T) : StripE T n fun k => c * f k := by
  simpa using (const c hT).mul hf

theorem comp_neg (hf : StripE T n f) : StripE T n fun k => f (-k) := by
  obtain ⟨C, h0, hC⟩ := hf
  exact ⟨C, h0, fun k => by simpa using hC (-k)⟩

theorem congr (hf : StripE T n f) (h : ∀ k, g k = f k) : StripE T n g := by
  rwa [funext h]

/-- Products of functions `1 + f`. -/
theorem mul_one_add (hf : StripE T n fun k => f k - 1) (hg : StripE T n fun k => g k - 1)
    (hT : 0 ≤ T) : StripE T n fun k => f k * g k - 1 :=
  (((hf.mul hg).mono (Nat.le_add_right n n) le_rfl).add (hf.add hg hT) hT).congr
    fun k => by ring

theorem comp_sub (hf : StripE T n f) (l : ℂ) (hT : 0 ≤ T) : StripE T n fun k => f (k - l) := by
  obtain ⟨C, h0, hC⟩ := hf
  refine ⟨C * wt T |l.im| + n * (1 + ‖l‖), by have := wt_pos (T := T) (abs_nonneg l.im); positivity,
    fun k => (hC _).trans ?_⟩
  have hw := one_le_wt hT (abs_nonneg k.im)
  have h1 : wt T |(k - l).im| ≤ wt T |l.im| * wt T |k.im| := by
    have h2 : |(k - l).im| ≤ |l.im| + |k.im| := by
      rw [sub_im, add_comm]; exact abs_sub _ _
    calc _ ≤ wt T (|l.im| + |k.im|) := by unfold wt; gcongr
      _ = (1 + (|l.im| + |k.im|)) * (Real.exp (T * |l.im|) * Real.exp (T * |k.im|)) := by
          rw [← Real.exp_add, ← mul_add]; rfl
      _ ≤ (1 + |l.im|) * (1 + |k.im|) * (Real.exp (T * |l.im|) * Real.exp (T * |k.im|)) := by
          gcongr
          nlinarith [abs_nonneg l.im, abs_nonneg k.im, mul_nonneg (abs_nonneg l.im) (abs_nonneg k.im)]
      _ = _ := by unfold wt; ring
  have h3 : 1 + ‖k‖ ≤ (1 + ‖l‖) * (1 + ‖k - l‖) := by
    have : ‖k‖ ≤ ‖k - l‖ + ‖l‖ := by simpa using norm_add_le (k - l) l
    nlinarith [norm_nonneg l, norm_nonneg (k - l), mul_nonneg (norm_nonneg l) (norm_nonneg (k - l))]
  have h4 : ((1 + ‖k - l‖) ^ n)⁻¹ ≤ (1 + ‖l‖) ^ n * ((1 + ‖k‖) ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity),
      ← mul_pow]
    gcongr
  have h5 : (1 + ‖l‖) ^ n ≤ Real.exp (n * (1 + ‖l‖) * wt T |k.im|) := by
    rw [mul_assoc, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity)
      (const_le_exp_wt hT (abs_nonneg k.im) (by positivity)) n
  calc _ ≤ Real.exp (C * (wt T |l.im| * wt T |k.im|)) * ((1 + ‖l‖) ^ n * ((1 + ‖k‖) ^ n)⁻¹) := by
        gcongr
    _ ≤ Real.exp (C * (wt T |l.im| * wt T |k.im|)) *
        (Real.exp (n * (1 + ‖l‖) * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹) := by gcongr
    _ = _ := by rw [add_mul, Real.exp_add]; ring_nf

/-- The exponential of a function with a small bound. -/
theorem of_exp {C : ℝ} (hC0 : 0 ≤ C)
    (hf : ∀ k : ℂ, ‖f k‖ ≤ C * Real.exp (T * |k.im|) * ((1 + ‖k‖) ^ n)⁻¹) :
    StripE T n f ∧ (StripE T n fun k => cexp (f k) - 1) ∧
      StripE T (n + n) fun k => cexp (f k) - 1 - f k := by
  have h1 : ∀ k : ℂ, ‖f k‖ ≤ C * wt T |k.im| := fun k => (hf k).trans <| by
    have := exp_le_wt (T := T) (abs_nonneg k.im)
    calc _ ≤ C * Real.exp (T * |k.im|) * 1 := by
          gcongr
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg k]))
      _ ≤ _ := by rw [mul_one]; gcongr
  have h2 : ∀ k : ℂ, C * Real.exp (T * |k.im|) ≤ Real.exp (C * wt T |k.im|) := fun k => by
    have := exp_le_wt (T := T) (abs_nonneg k.im)
    calc _ ≤ C * wt T |k.im| := by gcongr
      _ ≤ _ := by linarith [Real.add_one_le_exp (C * wt T |k.im|)]
  refine ⟨⟨C, hC0, fun k => (hf k).trans (by gcongr; exact h2 k)⟩,
    ⟨C + C, by positivity, fun k => ?_⟩, ⟨2 * C + C, by positivity, fun k => ?_⟩⟩
  · have h3 : ‖cexp (f k) - 1‖ ≤ ‖f k‖ * Real.exp ‖f k‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (f k) 1
    calc _ ≤ Real.exp (C * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹ * Real.exp (C * wt T |k.im|) :=
          h3.trans (by
            gcongr
            · exact (hf k).trans (by gcongr; exact h2 k)
            · exact h1 k)
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  · have h3 : ‖cexp (f k) - 1 - f k‖ ≤ ‖f k‖ ^ 2 * Real.exp ‖f k‖ := by
      have := Complex.norm_exp_sub_sum_le_norm_mul_exp (f k) 2
      simpa [Finset.sum_range_succ, sub_sub] using this
    calc _ ≤ (Real.exp (C * wt T |k.im|) * ((1 + ‖k‖) ^ n)⁻¹) ^ 2 * Real.exp (C * wt T |k.im|) :=
          h3.trans (by
            gcongr
            · exact (hf k).trans (by gcongr; exact h2 k)
            · exact h1 k)
      _ = _ := by
        rw [add_mul, Real.exp_add, mul_assoc 2, two_mul, Real.exp_add, pow_add, mul_inv]; ring

end StripE

end ResonanceSets
