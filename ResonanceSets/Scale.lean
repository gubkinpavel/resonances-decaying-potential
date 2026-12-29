module

public import ResonanceSets.Product

/-!
# The scales in the product, and its sign on the imaginary axis
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {t₀ T : ℝ} {A h a : ℂ → ℂ} {m : ℂ → ℕ} {τ : ℂ → ℝ}

/-- For a finite multiset one can take `τ = 1`. -/
theorem scale_one (hl : InLowerHalfPlane m) (ha : Admissible m) (hf : {l | m l ≠ 0}.Finite) :
    Scale m fun _ => 1 := by
  refine ⟨hl, ha, fun _ => one_pos, fun _ => rfl, summable_of_ne_finset_zero (s := hf.toFinset)
    fun l hl => ?_⟩
  have : m l = 0 := by simpa using hl
  simp [this]

theorem exists_scale (hl : InLowerHalfPlane m) (ha : Admissible m) : ∃ τ, Scale m τ := by
  classical
  set j : ℂ → ℕ := fun l => ⌊-l.im⌋₊
  set L : ℕ → Finset ℂ := fun n => (ha.2 (n + 1)).toFinset
  have hL : ∀ l, m l ≠ 0 → l ∈ L (j l) := fun l h0 => by
    have := Nat.lt_floor_add_one (-l.im)
    simp only [L, Finite.mem_toFinset, mem_ofPred]
    exact ⟨h0, by simp only [j]; linarith⟩
  set M : ℕ → ℝ := fun n => ∑ l ∈ L n, (m l : ℝ)
  have hM : ∀ n, 0 ≤ M n := fun n => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set ρ : ℕ → ℝ := fun n => 2 ^ n * (1 + M n)
  have hρ : ∀ n, 1 ≤ ρ n := fun n => by
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have := hM n
    simp only [ρ]; nlinarith
  have hsum : Summable fun l => (m l : ℝ) * (ρ (j l))⁻¹ := by
    refine summable_of_sum_le (c := 2) (fun l => ?_) fun s => ?_
    · have := hρ (j l); positivity
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image j)
      (fun l hl => Finset.mem_image_of_mem j hl)]
    have h1 : ∀ n ∈ s.image j, ∑ l ∈ s with j l = n, (m l : ℝ) * (ρ (j l))⁻¹ ≤ (1 / 2) ^ n := by
      intro n _
      have h2 : ∑ l ∈ s with j l = n, (m l : ℝ) * (ρ (j l))⁻¹ ≤ M n * (ρ n)⁻¹ := by
        rw [Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2],
          ← Finset.sum_mul]
        have := hρ n
        gcongr
        rw [← Finset.sum_filter_ne_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => Nat.cast_nonneg _
        rw [Finset.mem_filter, Finset.mem_filter] at hl
        have h3 := hL l (by exact_mod_cast hl.2)
        rwa [hl.1.2] at h3
      refine h2.trans ?_
      have := hM n
      simp only [ρ]
      rw [mul_inv, one_div, inv_pow]
      calc _ = (2 ^ n)⁻¹ * (M n * (1 + M n)⁻¹) := by ring
        _ ≤ (2 ^ n)⁻¹ * 1 := by
          gcongr; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
        _ = _ := mul_one _
    calc _ ≤ ∑ n ∈ s.image j, (1 / 2 : ℝ) ^ n := Finset.sum_le_sum h1
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n := summable_geometric_two.sum_le_tsum _ fun _ _ => by positivity
      _ = 2 := tsum_geometric_two
  refine ⟨fun l => (1 + ‖l‖) * ρ (j l), hl, ha, fun l => ?_, fun l => ?_,
    Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_) hsum⟩
  · have := hρ (j l); positivity
  · simp [j]
  · have := hρ (j l); positivity
  · have h1 := hρ (j l)
    have h2 : (1 + ‖l‖) / ((1 + ‖l‖) * ρ (j l)) = (ρ (j l))⁻¹ := by field_simp
    rw [h2]
    gcongr
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) (by norm_num)

/-- `Φ` is real on the imaginary axis. -/
theorem phi_axis_real (hA : Cut t₀ T A h a) (hτ : Scale m τ) (t : ℝ) :
    ((phi A τ m (t * I)).re : ℂ) = phi A τ m (t * I) :=
  real_of_sym (phi_conj hA hτ) t

/-- The sign of `Φ` on the imaginary axis is determined by the number of zeros above the point. -/
theorem phi_axis (hA : Cut t₀ T A h a) (hτ : Scale m τ) {t : ℝ} (ht : m (t * I) = 0)
    (G : Finset ℂ) (hG : ∀ l, l ∈ G ↔ m l ≠ 0 ∧ l.re = 0 ∧ t < l.im) :
    0 < (-1) ^ (∑ l ∈ G, m l) * (phi A τ m (t * I)).re := by
  classical
  obtain ⟨F, hF, s, C, -, -, -, hs, h3⟩ := phi_local hA hτ (|t| + 1)
  have hk := h3 (t * I) (by simp; linarith [neg_abs_le t])
  -- the exponential factor
  have hreal : cexp (s (t * I)) = ((Real.exp (s (t * I)).re : ℝ) : ℂ) := by
    rw [ofReal_exp, real_of_sym hs]
  have hsymF : ∀ l, -conj l ∈ F ↔ l ∈ F := fun l => by rw [hF, hF, hτ.adm.1]; simp
  set f : ℂ → ℂ := fun l => fac A τ l (t * I) ^ m l
  have hf : ∀ l, f (-conj l) = conj (f l) := fun l => by
    have := fac_conj hA hτ l (t * I)
    rw [show -conj ((t : ℂ) * I) = t * I by simp] at this
    simp only [f]; rw [this, hτ.adm.1, map_pow]
  have hf0 : ∀ l ∈ F, f l ≠ 0 := fun l hl => pow_ne_zero _ (by
    rw [Ne, fac_eq_zero hA hτ]; rintro rfl; exact ((hF _).1 hl).1 ht)
  -- zeros off the axis come in pairs
  set Z := ∏ l ∈ F with 0 < l.re, f l
  have hZ : ∏ l ∈ F with l.re < 0, f l = conj Z := by
    simp only [Z]
    rw [map_prod]
    refine Finset.prod_nbij' (fun l => -conj l) (fun l => -conj l) ?_ ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_filter] at hl ⊢; rw [hsymF]; simpa using hl
    · intro l hl; rw [Finset.mem_filter] at hl ⊢; rw [hsymF]; simpa using hl
    · intro l _; simp
    · intro l _; simp
    · intro l _; rw [hf, conj_conj]
  have hZ0 : Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => hf0 l (Finset.mem_filter.1 hl).1
  -- zeros on the axis
  set r : ℂ → ℝ := fun l => τ l * (t - l.im) * Real.exp (h ((τ l * (t - l.im) : ℝ) : ℂ)).re
  have hr : ∀ l, l.re = 0 → f l = ((r l ^ m l : ℝ) : ℂ) := fun l hl => by
    have e1 : -I * ((τ l : ℂ) * (t * I - l)) = ((τ l * (t - l.im) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hl]
    simp only [f, r, fac]
    rw [e1, hA.form]
    have h1 : conj (h ((τ l * (t - l.im) : ℝ) : ℂ)) = h ((τ l * (t - l.im) : ℝ) : ℂ) := by
      rw [← hA.sym, conj_ofReal]
    rw [ofReal_pow, ofReal_mul (τ l * (t - l.im)), ofReal_exp, conj_eq_iff_re.1 h1]
  have hsplit : ∏ l ∈ F, f l = (∏ l ∈ F with l.re = 0, f l) * (Z * conj Z) := by
    rw [← hZ, ← Finset.prod_filter_mul_prod_filter_not F (fun l => l.re = 0)]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (F.filter fun l => ¬ l.re = 0) (fun l => 0 < l.re),
      Finset.filter_filter, Finset.filter_filter]
    congr 1
    · refine Finset.prod_congr (Finset.filter_congr fun l _ => ?_) fun _ _ => rfl
      exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
    · refine Finset.prod_congr (Finset.filter_congr fun l _ => ?_) fun _ _ => rfl
      exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h.2) h.1, fun h => ⟨h.ne, not_lt.2 h.le⟩⟩
  have haxis : ∏ l ∈ F with l.re = 0, f l = ((∏ l ∈ F with l.re = 0, r l ^ m l : ℝ) : ℂ) := by
    rw [ofReal_prod]
    exact Finset.prod_congr rfl fun l hl => hr l (Finset.mem_filter.1 hl).2
  have hGF : G = (F.filter fun l => l.re = 0).filter fun l => t < l.im := by
    ext l
    rw [hG, Finset.mem_filter, Finset.mem_filter, hF]
    refine ⟨fun h => ⟨⟨⟨h.1, by linarith [neg_abs_le t, h.2.2]⟩, h.2.1⟩, h.2.2⟩,
      fun h => ⟨h.1.1.1, h.1.2, h.2⟩⟩
  have hsign : 0 < (-1) ^ (∑ l ∈ G, m l) * ∏ l ∈ F with l.re = 0, r l ^ m l := by
    rw [hGF, Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun l hl => ?_
    rw [Finset.mem_filter] at hl
    have h0 := hf0 l hl.1
    rw [hr l hl.2, ofReal_ne_zero] at h0
    have hrl : r l ≠ 0 := by
      intro h1; rw [h1] at h0; exact h0 (zero_pow ((hF l).1 hl.1).1)
    have ht' := hτ.pos l
    split_ifs with h1
    · rw [← mul_pow]
      refine pow_pos ?_ _
      have h2 := mul_pos (mul_pos ht' (sub_pos.2 h1))
        (Real.exp_pos (h ((τ l * (t - l.im) : ℝ) : ℂ)).re)
      simp only [r]; linarith
    · rw [pow_zero, one_mul]
      refine pow_pos (lt_of_le_of_ne ?_ hrl.symm) _
      have : 0 ≤ t - l.im := by linarith
      simp only [r]; positivity
  rw [hk]
  change 0 < _ * ((∏ l ∈ F, f l) * cexp (s (t * I))).re
  rw [hsplit, haxis, mul_conj, hreal, ← ofReal_mul, ← ofReal_mul, ofReal_re, ← mul_assoc,
    ← mul_assoc]
  exact mul_pos (mul_pos hsign (normSq_pos.2 hZ0)) (Real.exp_pos _)

end ResonanceSets
