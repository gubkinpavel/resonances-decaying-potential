module

public import Mathlib

/-!
# Resonance sets of superexponentially decreasing potentials on the line: statements

Main results of `decaying_potential.tex` ("Resonance sets of superexponentially decreasing
potentials on the line", P. Gubkin), Sections 1 and 6-8.

For a real superexponentially decreasing potential `V` the resonances of `-d²/dx² + V` are the
nonzero zeros, with multiplicities, of the Jost function `w(k) = W(f₋(·,k), f₊(·,k))`. In the
absence of eigenvalues a multiset in the open lower half-plane is a resonance set if and only if
it is symmetric about the imaginary axis and finite in every horizontal strip
(`resonanceSet_iff`). In particular there is a potential of unbounded support whose Jost function
has no zeros (`exists_no_zeros`), so Backus' conjecture is false (`not_backusConjecture`). When
there are eigenvalues, the resonance sets are described by a parity condition on the imaginary
axis (`resonanceSet_eigen_iff`).

Multisets in `ℂ` are represented by their multiplicity functions `S : ℂ → ℕ`. Potentials are
functions `ℝ → ℝ`; conditions on a measurable potential are imposed almost everywhere.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace ResonanceSets

/-! ### Potentials and solutions -/

/-- `V` is superexponentially decreasing, (1.2): `V ∈ L¹_loc(ℝ)` and for every `N > 0` there are
`C` and `X` with `|V(x)| ≤ C e^{-N|x|}` for almost all `|x| ≥ X`. -/
def SuperexpDecreasing (V : ℝ → ℝ) : Prop :=
  LocallyIntegrable V ∧ ∀ N : ℝ, 0 < N → ∃ C X : ℝ, ∀ᵐ x : ℝ, X ≤ |x| →
    |V x| ≤ C * Real.exp (-N * |x|)

/-- `V` has compact support as an element of `L¹_loc(ℝ)`: it vanishes almost everywhere outside
a bounded interval. -/
def EssCompactSupport (V : ℝ → ℝ) : Prop := ∃ R : ℝ, ∀ᵐ x : ℝ, R ≤ |x| → V x = 0

/-- `f` solves `-f'' + V f = E f`. Since `V` is only locally integrable, this means that `f` is
continuously differentiable and `f'` is an antiderivative of `(V - E) f`. -/
def IsSolution (V : ℝ → ℝ) (E : ℂ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ a b : ℝ, deriv f b - deriv f a = ∫ x in a..b, ((V x : ℂ) - E) * f x

/-- `E` is an eigenvalue of the operator `-d²/dx² + V` in `L²(ℝ)`: the equation `-f'' + V f = E f`
has a nonzero square integrable solution. -/
def IsEigenvalue (V : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ f : ℝ → ℂ, f ≠ 0 ∧ IsSolution V E f ∧ MemLp f 2

/-- The operator `-d²/dx² + V` in `L²(ℝ)` has no eigenvalues. -/
def NoEigenvalues (V : ℝ → ℝ) : Prop := ∀ E : ℝ, ¬ IsEigenvalue V E

/-! ### Jost solutions and the Jost function -/

/-- `f = f₊(·,k)`: the solution of (1.1), `-f'' + V f = k² f`, with `f(x) = e^{ikx} (1 + o(1))` as
`x → +∞`. -/
def IsJostPlus (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  IsSolution V (k ^ 2) f ∧ Tendsto (fun x : ℝ => f x * cexp (-I * k * x)) atTop (𝓝 1)

/-- `f = f₋(·,k)`: the solution of (1.1), `-f'' + V f = k² f`, with `f(x) = e^{-ikx} (1 + o(1))`
as `x → -∞`. -/
def IsJostMinus (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  IsSolution V (k ^ 2) f ∧ Tendsto (fun x : ℝ => f x * cexp (I * k * x)) atBot (𝓝 1)

/-- The Wronskian `W(u,v) = u v' - u' v` at the point `0`. For two solutions of the same equation
the Wronskian does not depend on the point. -/
def wronskian (u v : ℝ → ℂ) : ℂ := u 0 * deriv v 0 - deriv u 0 * v 0

/-- `w` is the Jost function of `V`: the entire function with `w(k) = W(f₋(·,k), f₊(·,k))` for
`Im k ≥ 0`, where the Jost solutions are determined by their asymptotics. In the lower half-plane
`w` is the analytic continuation. -/
def IsJostFunction (V : ℝ → ℝ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ k : ℂ, 0 ≤ k.im → ∃ fm fp : ℝ → ℂ,
    IsJostMinus V k fm ∧ IsJostPlus V k fp ∧ w k = wronskian fm fp

/-- The Jost function `w_V`. It is chosen by its defining property `IsJostFunction`; by
`jostFunction_spec` there is exactly one such function when `V` is superexponentially
decreasing. -/
def jostFunction (V : ℝ → ℝ) : ℂ → ℂ := Classical.epsilon (IsJostFunction V)

/-- `B` is the coefficient (2.2): it is analytic on `ℂ ∖ {0}` and
`B(k) = -W(f₋(·,k), f₊(·,-k)) / (2ik)` for real `k ≠ 0`. The value at zero, where `B` may have a
pole, is set to be zero. -/
def IsReflectionNumerator (V : ℝ → ℝ) (B : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ B {0}ᶜ ∧ B 0 = 0 ∧ ∀ k : ℝ, k ≠ 0 → ∃ fm fp : ℝ → ℂ,
    IsJostMinus V k fm ∧ IsJostPlus V (-k) fp ∧ B k = -wronskian fm fp / (2 * I * k)

/-- The coefficient `B_V`. With `D = w/(2ik)`, the quotient `B/D` is the right reflection
coefficient. By `jostB_spec` there is exactly one function with the defining property when `V` is
superexponentially decreasing. -/
def jostB (V : ℝ → ℝ) : ℂ → ℂ := Classical.epsilon (IsReflectionNumerator V)

/-! ### Resonance sets -/

/-- The multiplicity of `k` in the multiset `Res V` of the nonzero zeros of the Jost function. -/
def resonanceMult (V : ℝ → ℝ) (k : ℂ) : ℕ∞ :=
  if k = 0 then 0 else analyticOrderAt (jostFunction V) k

/-- `Res V = S`, where the multiset `S` is given by its multiplicity function. -/
def HasResonanceSet (V : ℝ → ℝ) (S : ℂ → ℕ) : Prop := ∀ k : ℂ, resonanceMult V k = S k

/-- The multiset `S` lies in the open lower half-plane. -/
def InLowerHalfPlane (S : ℂ → ℕ) : Prop := ∀ z : ℂ, S z ≠ 0 → z.im < 0

/-- The two conditions of Theorem 1.1 on a multiset in the lower half-plane: `S = -S̄`, and `S` has
finitely many points with `Im λ > -N` for every `N`. -/
def Admissible (S : ℂ → ℕ) : Prop :=
  (∀ z : ℂ, S (-conj z) = S z) ∧ ∀ N : ℝ, {z : ℂ | S z ≠ 0 ∧ -N < z.im}.Finite

/-- Backus' conjecture (Conjecture 1.4 of Backus, *The Breit-Wigner series for noncompactly
supported potentials on the line*, 2020) for real potentials: the Breit-Wigner series
`-∑ Im λ / |λ|²` over the nonzero resonances, with multiplicities, converges if and only if `V`
has compact support. All but finitely many resonances lie in the lower half-plane, so convergence
is the same as absolute convergence. Backus also allows complex potentials; the restriction to
real ones weakens the conjecture and so strengthens its negation. -/
def BackusConjecture : Prop :=
  ∀ V : ℝ → ℝ, SuperexpDecreasing V →
    ((Summable fun k : ℂ => ((resonanceMult V k).toNat : ℝ) * (-k.im / ‖k‖ ^ 2)) ↔
      EssCompactSupport V)

/-! ### Data with eigenvalues -/

/-- The multiset `S ⊔ {iκ : κ ∈ K}`. -/
def addEigen (S : ℂ → ℕ) (K : Finset ℝ) (z : ℂ) : ℕ :=
  S z + if z.re = 0 ∧ z.im ∈ K then 1 else 0

/-- `n_S(y) = #{κ ∈ K : κ < y} + ∑_{0<β<y} m_S(-iβ)`. The sum is finite for admissible `S`. -/
def axisCount (S : ℂ → ℕ) (K : Finset ℝ) (y : ℝ) : ℕ :=
  (K.filter (· < y)).card + ∑ᶠ β ∈ Set.Ioo 0 y, S (-(β * I))

/-- Condition (8.1): between any two neighbouring points `κ' < κ` of `K` there is `y` with
`-iy ∉ S` and `ε (-1)^{n_S(y)} = 1`. -/
def ParityCondition (S : ℂ → ℕ) (K : Finset ℝ) (ε : ℤ) : Prop :=
  ∀ κ' ∈ K, ∀ κ ∈ K, κ' < κ → (∀ t ∈ K, ¬ (κ' < t ∧ t < κ)) →
    ∃ y : ℝ, κ' < y ∧ y < κ ∧ S (-(y * I)) = 0 ∧ ε * (-1) ^ axisCount S K y = 1

/-! ### The direct problem -/

/-- For `Im k ≥ 0` each of the two Jost solutions exists and is determined by its asymptotics. -/
theorem existsUnique_jost (V : ℝ → ℝ) (hV : SuperexpDecreasing V) (k : ℂ) (hk : 0 ≤ k.im) :
    (∃! f : ℝ → ℂ, IsJostMinus V k f) ∧ ∃! f : ℝ → ℂ, IsJostPlus V k f := by
  sorry

/-- The Jost function is well defined: the function `W(f₋(·,k), f₊(·,k))`, `Im k ≥ 0`, has exactly
one entire extension. It is not identically zero, so all multiplicities are finite. -/
theorem jostFunction_spec (V : ℝ → ℝ) (hV : SuperexpDecreasing V) :
    IsJostFunction V (jostFunction V) ∧ (∀ w, IsJostFunction V w → w = jostFunction V) ∧
      ∀ k : ℂ, analyticOrderAt (jostFunction V) k ≠ ⊤ := by
  sorry

/-- The coefficient `B_V` is well defined. -/
theorem jostB_spec (V : ℝ → ℝ) (hV : SuperexpDecreasing V) :
    IsReflectionNumerator V (jostB V) ∧ ∀ B, IsReflectionNumerator V B → B = jostB V := by
  sorry

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1**, first part. A multiset in the open lower half-plane is the resonance set of a
real superexponentially decreasing potential without eigenvalues if and only if it is symmetric
about the imaginary axis and finite in every horizontal strip. -/
theorem resonanceSet_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ NoEigenvalues V ∧ HasResonanceSet V S) ↔
      Admissible S := by
  sorry

/-- **Theorem 1.1**, second part. Every such multiset is the resonance set of uncountably many
nonzero continuous potentials with `w(0) = 0` (exceptional) and of uncountably many with
`w(0) ≠ 0` (generic). -/
theorem uncountable_potentials (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hA : Admissible S) :
    ¬ {V : ℝ → ℝ | V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧ NoEigenvalues V ∧
        HasResonanceSet V S ∧ jostFunction V 0 = 0}.Countable ∧
    ¬ {V : ℝ → ℝ | V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧ NoEigenvalues V ∧
        HasResonanceSet V S ∧ jostFunction V 0 ≠ 0}.Countable := by
  sorry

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
  sorry

/-- **Theorem 1.2**, converse, and its extension in **Theorem 8.5**. If `V` has finitely many
resonances and is `O(e^{-a|x| log(2+|x|)})` at infinity for every `a > 0`, then `V = 0` almost
everywhere. Eigenvalues are allowed. -/
theorem eq_zero_of_finite_resonances (V : ℝ → ℝ) (hV : SuperexpDecreasing V)
    (hfin : {k | resonanceMult V k ≠ 0}.Finite)
    (hdecay : ∀ a : ℝ, 0 < a → ∃ C X : ℝ, ∀ᵐ x : ℝ, X ≤ |x| →
      |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|))) :
    ∀ᵐ x : ℝ, V x = 0 := by
  sorry

/-- **Corollary 6.3** and its extension in **Theorem 8.5**. If `V ≠ 0` and the Jost function has
finite order, then `∑ 1/|λ| = ∞` over the resonances. -/
theorem not_summable_inv_of_finite_order (V : ℝ → ℝ) (hV : SuperexpDecreasing V)
    (h0 : ¬ ∀ᵐ x : ℝ, V x = 0)
    (hord : ∃ C ρ : ℝ, ∀ k : ℂ, ‖jostFunction V k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ ρ)) :
    ¬ Summable fun k : ℂ => ((resonanceMult V k).toNat : ℝ) / ‖k‖ := by
  sorry

/-! ### Backus' conjecture -/

/-- A variant of **Corollary 1.3** with an empty resonance set. There is a continuous
superexponentially decreasing potential without eigenvalues and of unbounded support whose Jost
function has no zeros in `ℂ`. -/
theorem exists_no_zeros :
    ∃ V : ℝ → ℝ, Continuous V ∧ SuperexpDecreasing V ∧ NoEigenvalues V ∧
      (∀ k : ℂ, jostFunction V k ≠ 0) ∧ ¬ EssCompactSupport V := by
  sorry

/-- Backus' conjecture is false. -/
theorem not_backusConjecture : ¬ BackusConjecture := by
  sorry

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
  sorry

/-- A consequence of **Theorem 1.4**. The Jost function on the whole plane does not determine
whether the support is compact. -/
theorem jostFunction_not_determine_support :
    ∃ V W : ℝ → ℝ, Continuous V ∧ Continuous W ∧ SuperexpDecreasing V ∧ SuperexpDecreasing W ∧
      NoEigenvalues V ∧ NoEigenvalues W ∧ jostFunction V = jostFunction W ∧
      EssCompactSupport V ∧ ¬ EssCompactSupport W := by
  sorry

/-- **Theorem 7.1** and its extension in **Theorem 8.6**. A superexponentially decreasing
potential, possibly with eigenvalues, has compact support if and only if the entire function
`k B_V(k)` has exponential type. -/
theorem compactSupport_iff (V : ℝ → ℝ) (hV : SuperexpDecreasing V) :
    EssCompactSupport V ↔ ∃ C A : ℝ, ∀ k : ℂ, ‖k * jostB V k‖ ≤ C * Real.exp (A * ‖k‖) := by
  sorry

/-! ### Potentials with eigenvalues -/

/-- The eigenvalues are the numbers `-κ²`, where `iκ`, `κ > 0`, is a zero of the Jost function. -/
theorem isEigenvalue_iff (V : ℝ → ℝ) (hV : SuperexpDecreasing V) (E : ℝ) :
    IsEigenvalue V E ↔ ∃ κ : ℝ, 0 < κ ∧ E = -κ ^ 2 ∧ jostFunction V (κ * I) = 0 := by
  sorry

/-- **Theorem 8.1**, criterion. Here `ε = 1` stands for `w(0) = 0` and `ε = -1` for `w(0) ≠ 0`. -/
theorem resonanceSet_eigen_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (K : Finset ℝ)
    (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ HasResonanceSet V (addEigen S K) ∧
      (jostFunction V 0 = 0 ↔ ε = 1)) ↔ Admissible S ∧ ParityCondition S K ε := by
  sorry

/-- **Theorem 8.1**, second part. Admissible data are realized by uncountably many nonzero
continuous potentials. -/
theorem uncountable_potentials_eigen (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (K : Finset ℝ)
    (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hA : Admissible S) (hP : ParityCondition S K ε) :
    ¬ {V : ℝ → ℝ | V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧
        HasResonanceSet V (addEigen S K) ∧ (jostFunction V 0 = 0 ↔ ε = 1)}.Countable := by
  sorry

/-- **Corollary 8.2**, first part. If `-κ₁² < -κ₂² < -κ₃²` are eigenvalues, then there is a resonance
of odd multiplicity on the open segment `-i(κ₃, κ₁)`. -/
theorem exists_odd_resonance (V : ℝ → ℝ) (hV : SuperexpDecreasing V) (κ₁ κ₂ κ₃ : ℝ) (h₃ : 0 < κ₃)
    (h₃₂ : κ₃ < κ₂) (h₂₁ : κ₂ < κ₁) (h₁ : IsEigenvalue V (-κ₁ ^ 2)) (h₂ : IsEigenvalue V (-κ₂ ^ 2))
    (h₃' : IsEigenvalue V (-κ₃ ^ 2)) :
    ∃ β : ℝ, κ₃ < β ∧ β < κ₁ ∧ Odd (resonanceMult V (-(β * I))).toNat := by
  sorry

/-- **Corollary 8.2**, second part. Any two eigenvalues are realized without resonances in the
lower half-plane, and every such potential is generic. -/
theorem two_eigenvalues (κ₁ κ₂ : ℝ) (h₂ : 0 < κ₂) (h₂₁ : κ₂ < κ₁) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ HasResonanceSet V (addEigen 0 {κ₁, κ₂})) ∧
    ∀ V : ℝ → ℝ, SuperexpDecreasing V → HasResonanceSet V (addEigen 0 {κ₁, κ₂}) →
      jostFunction V 0 ≠ 0 := by
  sorry

/-- **Theorem 8.5**, existence. For finite `S` and admissible data the potential can be chosen as
in Theorem 1.2. -/
theorem finite_resonanceSet_eigen (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hsymm : ∀ z, S (-conj z) = S z) (hfin : {z | S z ≠ 0}.Finite) (K : Finset ℝ)
    (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hP : ParityCondition S K ε) (a : ℝ) (ha : 0 < a) :
    ∃ V : ℝ → ℝ, V ≠ 0 ∧ Continuous V ∧ HasResonanceSet V (addEigen S K) ∧
      (jostFunction V 0 = 0 ↔ ε = 1) ∧ (∀ x ≤ 0, V x = 0) ∧
      ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|)) := by
  sorry

end ResonanceSets
