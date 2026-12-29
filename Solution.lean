module

public import ResonanceSets.PhaseMain
public import ResonanceSets.FiniteOrder
public import ResonanceSets.Support
public import ResonanceSets.Finite
public import ResonanceSets.ParityMain
public import ResonanceSets.Backus
public import ResonanceSets.FiniteConverse
public import ResonanceSets.Main
public import ResonanceSets.Necessity
public import ResonanceSets.Coefficients
public import ResonanceSets.JostUnique
public import ResonanceSets.Defs

/-!
# Solution

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
Every theorem has the statement of `Challenge.lean` and is proved from the library
`ResonanceSets`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace ResonanceSets


/-! ### The direct problem -/

/-- For `Im k ≥ 0` each of the two Jost solutions exists and is determined by its asymptotics. -/
theorem existsUnique_jost (V : ℝ → ℝ) (hV : SuperexpDecreasing V) (k : ℂ) (hk : 0 ≤ k.im) :
    (∃! f : ℝ → ℂ, IsJostMinus V k f) ∧ ∃! f : ℝ → ℂ, IsJostPlus V k f := by
  exact existsUnique_jost' hV.em k hk

/-- The Jost function is well defined: the function `W(f₋(·,k), f₊(·,k))`, `Im k ≥ 0`, has exactly
one entire extension. It is not identically zero, so all multiplicities are finite. -/
theorem jostFunction_spec (V : ℝ → ℝ) (hV : SuperexpDecreasing V) :
    IsJostFunction V (jostFunction V) ∧ (∀ w, IsJostFunction V w → w = jostFunction V) ∧
      ∀ k : ℂ, analyticOrderAt (jostFunction V) k ≠ ⊤ := by
  exact jostFunction_spec' hV.em

/-- The coefficient `B_V` is well defined. -/
theorem jostB_spec (V : ℝ → ℝ) (hV : SuperexpDecreasing V) :
    IsReflectionNumerator V (jostB V) ∧ ∀ B, IsReflectionNumerator V B → B = jostB V := by
  exact jostB_spec' hV.em

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1**, first part. A multiset in the open lower half-plane is the resonance set of a
real superexponentially decreasing potential without eigenvalues if and only if it is symmetric
about the imaginary axis and finite in every horizontal strip. -/
theorem resonanceSet_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ NoEigenvalues V ∧ HasResonanceSet V S) ↔
      Admissible S := by
  exact resonanceSet_iff_main hS

/-- **Theorem 1.1**, second part. Every such multiset is the resonance set of uncountably many
nonzero continuous potentials with `w(0) = 0` (exceptional) and of uncountably many with
`w(0) ≠ 0` (generic). -/
theorem uncountable_potentials (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hA : Admissible S) :
    ¬ {V : ℝ → ℝ | V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧ NoEigenvalues V ∧
        HasResonanceSet V S ∧ jostFunction V 0 = 0}.Countable ∧
    ¬ {V : ℝ → ℝ | V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧ NoEigenvalues V ∧
        HasResonanceSet V S ∧ jostFunction V 0 ≠ 0}.Countable := by
  have h1 := uncountable_main hS hA (Or.inl rfl)
  have h2 := uncountable_main hS hA (Or.inr rfl)
  simp only [iff_true] at h1
  simp only [show ¬ (-1 : ℤ) = 1 by decide, iff_false] at h2
  exact ⟨h1, h2⟩

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2**, existence. Every finite multiset in the lower half-plane that is symmetric
about the imaginary axis is the resonance set of a nonzero continuous potential without
eigenvalues that vanishes on `(-∞,0]` and is `O(e^{-a|x| log(2+|x|)})`, for any prescribed
`a > 0`. One may prescribe either `w(0) = 0` or `w(0) ≠ 0`, by taking `Exceptional` to be `True` or
`False`. -/
theorem finite_resonanceSet (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : ∀ z, S (-conj z) = S z)
    (hfin : {z | S z ≠ 0}.Finite) (a : ℝ) (ha : 0 < a) (Exceptional : Prop) :
    ∃ V : ℝ → ℝ, V ≠ 0 ∧ Continuous V ∧ NoEigenvalues V ∧ HasResonanceSet V S ∧
      (jostFunction V 0 = 0 ↔ Exceptional) ∧ (∀ x ≤ 0, V x = 0) ∧
      ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|)) := by
  exact finite_noEigen_main hS hsymm hfin ha Exceptional

/-- **Theorem 1.2**, converse, and its extension in **Theorem 8.5**. If `V` has finitely many
resonances and is `O(e^{-a|x| log(2+|x|)})` at infinity for every `a > 0`, then `V = 0` almost
everywhere. Eigenvalues are allowed. -/
theorem eq_zero_of_finite_resonances (V : ℝ → ℝ) (hV : SuperexpDecreasing V)
    (hfin : {k | resonanceMult V k ≠ 0}.Finite)
    (hdecay : ∀ a : ℝ, 0 < a → ∃ C X : ℝ, ∀ᵐ x : ℝ, X ≤ |x| →
      |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|))) :
    ∀ᵐ x : ℝ, V x = 0 := by
  exact eq_zero_main hV hfin hdecay

/-- **Corollary 6.3** and its extension in **Theorem 8.5**. If `V ≠ 0` and the Jost function has
finite order, then `∑ 1/|λ| = ∞` over the resonances. -/
theorem not_summable_inv_of_finite_order (V : ℝ → ℝ) (hV : SuperexpDecreasing V)
    (h0 : ¬ ∀ᵐ x : ℝ, V x = 0)
    (hord : ∃ C ρ : ℝ, ∀ k : ℂ, ‖jostFunction V k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ ρ)) :
    ¬ Summable fun k : ℂ => ((resonanceMult V k).toNat : ℝ) / ‖k‖ := by
  exact not_summable_main hV.em h0 hord

/-! ### Backus' conjecture -/

/-- A variant of **Corollary 1.3** with an empty resonance set. There is a continuous
superexponentially decreasing potential without eigenvalues and of unbounded support whose Jost
function has no zeros in `ℂ`. -/
theorem exists_no_zeros :
    ∃ V : ℝ → ℝ, Continuous V ∧ SuperexpDecreasing V ∧ NoEigenvalues V ∧
      (∀ k : ℂ, jostFunction V k ≠ 0) ∧ ¬ EssCompactSupport V := by
  exact exists_no_zeros_main

/-- Backus' conjecture is false. -/
theorem not_backusConjecture : ¬ BackusConjecture := by
  exact not_backus_main

/-! ### Compact support and the Jost function -/

/-- **Proposition 7.2** and its extension in **Theorem 8.6**. Let `V₀ ∈ C_c^∞(ℝ)` be nonzero,
possibly with eigenvalues, and let `φ` be an odd entire function, real on `ℝ`, with `Im φ` bounded
in every horizontal strip. There is a continuous
superexponentially decreasing potential `V` with the same eigenvalues such that `w_V = w_{V₀}` and
`B_V = e^{iφ} B_{V₀}`. It has compact support if and only if `φ(k) = αk`, and then
`V(x) = V₀(x + α/2)`. If `φ(k) = a sin(bk)`, then at each end the lower limit of
`log(1/|V(x)|) / (|x| log|x|)` is `2/|b|`, with `log(1/0) = +∞`. -/
theorem phase_change (V₀ : ℝ → ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) V₀) (hsupp : HasCompactSupport V₀)
    (h0 : V₀ ≠ 0) (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ)
    (hodd : ∀ k, φ (-k) = -φ k) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hstrip : ∀ Y : ℝ, ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → |(φ k).im| ≤ C) :
    ∃ V : ℝ → ℝ, Continuous V ∧ SuperexpDecreasing V ∧
      (∀ E : ℝ, IsEigenvalue V E ↔ IsEigenvalue V₀ E) ∧ jostFunction V = jostFunction V₀ ∧
      (∀ k : ℂ, jostB V k = cexp (I * φ k) * jostB V₀ k) ∧
      (EssCompactSupport V ↔ ∃ α : ℝ, ∀ k : ℂ, φ k = α * k) ∧
      (∀ α : ℝ, (∀ k : ℂ, φ k = α * k) → ∀ x : ℝ, V x = V₀ (x + α / 2)) ∧
      ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → (∀ k : ℂ, φ k = a * Complex.sin (b * k)) →
        liminf (fun x : ℝ => ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖V x‖ₑ) atTop
          = ((2 / |b| : ℝ) : EReal) ∧
        liminf (fun x : ℝ => ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖V x‖ₑ) atBot
          = ((2 / |b| : ℝ) : EReal) := by
  exact phase_change_main V₀ hsmooth hsupp h0 φ hφ hodd hreal hstrip

/-- A consequence of **Theorem 1.4**. The Jost function on the whole plane does not determine
whether the support is compact. -/
theorem jostFunction_not_determine_support :
    ∃ V W : ℝ → ℝ, Continuous V ∧ Continuous W ∧ SuperexpDecreasing V ∧ SuperexpDecreasing W ∧
      NoEigenvalues V ∧ NoEigenvalues W ∧ jostFunction V = jostFunction W ∧
      EssCompactSupport V ∧ ¬ EssCompactSupport W := by
  exact not_determine_main

/-- **Theorem 7.1** and its extension in **Theorem 8.6**. A superexponentially decreasing
potential, possibly with eigenvalues, has compact support if and only if the entire function
`k B_V(k)` has exponential type. -/
theorem compactSupport_iff (V : ℝ → ℝ) (hV : SuperexpDecreasing V) :
    EssCompactSupport V ↔ ∃ C A : ℝ, ∀ k : ℂ, ‖k * jostB V k‖ ≤ C * Real.exp (A * ‖k‖) := by
  exact compactSupport_main hV.em

/-! ### Potentials with eigenvalues -/

/-- The eigenvalues are the numbers `-κ²`, where `iκ`, `κ > 0`, is a zero of the Jost function. -/
theorem isEigenvalue_iff (V : ℝ → ℝ) (hV : SuperexpDecreasing V) (E : ℝ) :
    IsEigenvalue V E ↔ ∃ κ : ℝ, 0 < κ ∧ E = -κ ^ 2 ∧ jostFunction V (κ * I) = 0 := by
  exact isEigenvalue_iff' hV.em E

/-- **Theorem 8.1**, criterion. Here `ε = 1` stands for `w(0) = 0` and `ε = -1` for `w(0) ≠ 0`. -/
theorem resonanceSet_eigen_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (K : Finset ℝ)
    (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ HasResonanceSet V (addEigen S K) ∧
      (jostFunction V 0 = 0 ↔ ε = 1)) ↔ Admissible S ∧ ParityCondition S K ε := by
  exact eigen_iff_main hS hpos hε

/-- **Theorem 8.1**, second part. Admissible data are realized by uncountably many nonzero
continuous potentials. -/
theorem uncountable_potentials_eigen (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (K : Finset ℝ)
    (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hA : Admissible S) (hP : ParityCondition S K ε) :
    ¬ {V : ℝ → ℝ | V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧
        HasResonanceSet V (addEigen S K) ∧ (jostFunction V 0 = 0 ↔ ε = 1)}.Countable := by
  exact uncountable_eigen_main hS hA hpos hε hP

/-- **Corollary 8.2**, first part. If `-κ₁² < -κ₂² < -κ₃²` are eigenvalues, then there is a resonance
of odd multiplicity on the open segment `-i(κ₃, κ₁)`. -/
theorem exists_odd_resonance (V : ℝ → ℝ) (hV : SuperexpDecreasing V) (κ₁ κ₂ κ₃ : ℝ) (h₃ : 0 < κ₃)
    (h₃₂ : κ₃ < κ₂) (h₂₁ : κ₂ < κ₁) (h₁ : IsEigenvalue V (-κ₁ ^ 2)) (h₂ : IsEigenvalue V (-κ₂ ^ 2))
    (h₃' : IsEigenvalue V (-κ₃ ^ 2)) :
    ∃ β : ℝ, κ₃ < β ∧ β < κ₁ ∧ Odd (resonanceMult V (-(β * I))).toNat := by
  exact exists_odd_main hV.em h₃ h₃₂ h₂₁ h₁ h₂ h₃'

/-- **Corollary 8.2**, second part. Any two eigenvalues are realized without resonances in the
lower half-plane, and every such potential is generic. -/
theorem two_eigenvalues (κ₁ κ₂ : ℝ) (h₂ : 0 < κ₂) (h₂₁ : κ₂ < κ₁) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ HasResonanceSet V (addEigen 0 {κ₁, κ₂})) ∧
    ∀ V : ℝ → ℝ, SuperexpDecreasing V → HasResonanceSet V (addEigen 0 {κ₁, κ₂}) →
      jostFunction V 0 ≠ 0 := by
  exact two_eigenvalues_main h₂ h₂₁

/-- **Theorem 8.5**, existence. For finite `S` and admissible data the potential can be chosen as
in Theorem 1.2. -/
theorem finite_resonanceSet_eigen (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : ∀ z, S (-conj z) = S z) (hfin : {z | S z ≠ 0}.Finite) (K : Finset ℝ)
    (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hP : ParityCondition S K ε) (a : ℝ) (ha : 0 < a) :
    ∃ V : ℝ → ℝ, V ≠ 0 ∧ Continuous V ∧ HasResonanceSet V (addEigen S K) ∧
      (jostFunction V 0 = 0 ↔ ε = 1) ∧ (∀ x ≤ 0, V x = 0) ∧
      ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|)) := by
  obtain ⟨V, h1, h2, -, h3, h4, h5, h6⟩ := finite_main hS hsymm hfin hpos hε hP ha
  exact ⟨V, h1, h2, h3, h4, h5, h6⟩

end ResonanceSets
