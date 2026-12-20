import Derivatives
import LocalRows

/-!
# Time derivatives of the two values at every order

At fixed weight the derivative of the value difference is the difference
of two smooth compositions. Commuting the time direction past the given
word puts only the original word on these coefficients. The only loss is
the half power needed to remove the spacing from the square integral.
-/
namespace Cusp.ValueRate
open Frame Normal FromGraph Chain Filter MeasureTheory Slice
open scoped ContDiff Topology
noncomputable section

variable {κ D E ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vector-valued derivatives in fixed directions commute with the time derivative. -/
theorem commute (e : κ → D) (t : κ) (α : List κ) {f : D → E}
    (hf : ContDiff ℝ ∞ f) :
    directional e t (mixed e α f) = mixed e α (directional e t f) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    have hd (j : κ) : ContDiff ℝ ∞ (directional e j f) := Composition.smooth e [j] hf
    have he : directional e t (directional e i f) = directional e i (directional e t f) := by
      funext x
      exact cross_derivatives (e := e) (i := i) (j := t) hf EventuallyEq.rfl EventuallyEq.rfl
        ((contDiff_infty_iff_fderiv.mp (hd i)).1 x).hasFDerivAt
        ((contDiff_infty_iff_fderiv.mp (hd t)).1 x).hasFDerivAt
    rw [mixed_cons, mixed_cons, ih (hd i), he]

def values (u : D → Q ι E) (φ : D → ℝ) (x : D) : E × ℝ := ((u x).1, φ x)

variable [Fintype ι] {u v : D → Q ι E} {φ ψ : D → ℝ} {x : D}

theorem values_smooth (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (values u φ) :=
  hu.fst.prodMk hφ

variable [DecidableEq ι] {b : Symbols ι E} {e : κ → D} {t a : κ} {y : ι → κ}

def rhs (b : Symbols ι E) (z : Q ι E) : E × ℝ :=
  (-Compatible.flux b z - (b.coeff z).σ • longitudinal b z,
    b.Λ (Symbols.uk z) - z.2.1.1 * (b.coeff z).σ)

theorem rhs_smooth {z : Q ι E} (h : b.RegularAt z) :
    ContDiffAt ℝ ∞ (rhs b) z := by
  have hs := h.smooth
  have hid : ContDiffAt ℝ ∞ (fun p : Q ι E => p) z := contDiffAt_id
  have hk : ContDiffAt ℝ ∞ Symbols.uk z := hid.fst.prodMk hid.snd.fst.snd
  have hf : ContDiffAt ℝ ∞ (longitudinal b) z := hs.R.add (hs.J.smul hs.V)
  exact ((Compatible.flux_smooth h).neg.sub (hs.σ.smul hf)).prodMk
    ((h.Λ.comp z hk).sub (hs.J.mul hs.σ))

/-- These two equations also suffice for the reference, even where its
spacing vanishes or changes sign. -/
structure Equations (e : κ → D) (t : κ) (b : Symbols ι E) (u : D → Q ι E)
    (φ : D → ℝ) (x : D) : Prop where
  state_t : mixed e [t] (fun z => (u z).1) =ᶠ[𝓝 x]
    fun z => -Compatible.flux b (u z) - (b.coeff (u z)).σ • longitudinal b (u z)
  phi_t : mixed e [t] φ =ᶠ[𝓝 x]
    fun z => b.Λ (Symbols.uk (u z)) - (u z).2.1.1 * (b.coeff (u z)).σ

theorem equations_of_evolution (h : Evolution e t a y b u v φ x) :
    Equations e t b u φ x :=
  ⟨h.state_t, h.phi_t⟩

theorem Equations.pair (h : Equations e t b u φ x)
    (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) :
    directional e t (values u φ) =ᶠ[𝓝 x] rhs b ∘ u := by
  filter_upwards [h.state_t, h.phi_t] with z hz hp
  have hd := ((contDiff_infty_iff_fderiv.mp hu.fst).1 z).hasFDerivAt.prodMk
    ((contDiff_infty_iff_fderiv.mp hφ).1 z).hasFDerivAt
  exact (DFunLike.congr_fun hd.fderiv (e t)).trans (Prod.ext hz hp)

/-- Differentiate the two local equations after subtraction. -/
theorem rate_eq (α : List κ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hq : Equations e t b u φ x) (hr : Equations e t b v ψ x) :
    directional e t (mixed e α (values u φ - values v ψ)) x =
      mixed e α ((rhs b ∘ u) - (rhs b ∘ v)) x := by
  have h₁ := values_smooth hu hφ
  have h₂ := values_smooth hv hψ
  rw [commute e t α (f := values u φ - values v ψ) (h₁.sub h₂)]
  have he : directional e t (values u φ - values v ψ) =
      directional e t (values u φ) - directional e t (values v ψ) :=
    mixed_sub e [t] h₁ h₂
  rw [he]
  exact (Germ.mixed_eventuallyEq e α ((hq.pair hu hφ).sub (hr.pair hv hψ))).eq_of_nhds

variable {T Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq κ] [Fintype κ] [FiniteDimensional ℝ E]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ}
  {X : T → Ω → D} {q r : T → D → Q ι E} {K U : Set (Q ι E)} {C : ℝ}

section Slices
variable {φ ψ : T → D → ℝ}

theorem estimate (h : Composition.Data m P d N e t X q r K C)
    (hU : IsOpen U) (hKU : K ⊆ U) (hs : ∀ z ∈ U, b.RegularAt z)
    (hφ : ∀ s, ContDiff ℝ ∞ (φ s)) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s))
    (hq : ∀ s z, Equations e t b (q s) (φ s) (X s z))
    (hr : ∀ s z, Equations e t b (r s) (ψ s) (X s z)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m 1 (fun z => directional e t
          (mixed e α (values (q s) (φ s) - values (r s) (ψ s))) (X s z)) ≤
        L * P.μ s ^ (-1/2 : ℝ) * P.F s := by
  have hf : ContDiffOn ℝ ∞ (rhs b) U := fun z hz => (rhs_smooth (hs z hz)).contDiffWithinAt
  obtain ⟨L,hL,hl⟩ := h.uniform_local hU hKU hf
  refine ⟨L,hL,?_⟩
  intro α hn s
  let g := fun z => directional e t
    (mixed e α (values (q s) (φ s) - values (r s) (ψ s))) (X s z)
  have hc : Continuous g :=
    (Composition.smooth e [t] (Composition.smooth e α
      ((values_smooth (h.state s) (hφ s)).sub
       (values_smooth (h.ref s) (hψ s))))).continuous.comp (h.cont s)
  have hw : Slice.weight P d α.length (α.count t) s * Exchange.size m (P.J s) g ≤
      L * P.F s := by
    have he : g = fun z => mixed e α ((rhs b ∘ q s) - (rhs b ∘ r s)) (X s z) :=
      funext fun z => rate_eq α (h.state s) (h.ref s) (hφ s) (hψ s) (hq s z) (hr s z)
    rw [he]
    exact hl α hn s
  have hb : Exchange.size m 1 g ≤ P.μ s ^ (-1/2 : ℝ) * Exchange.size m (P.J s) g := by
    simpa only [Exchange.size, norm_norm, neg_div] using
      (Product.remove_density (P.pos s) (Eventually.of_forall (P.lo s))
        hc.norm.aemeasurable (int_sq m (P.cont s) hc.norm)).2
  refine (mul_le_mul_of_nonneg_left hb (Slice.positive P d α.length (α.count t) s).le).trans ?_
  rw [mul_left_comm, mul_comm L, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (Real.rpow_pos_of_pos (P.pos s) _).le

theorem from_evolution (h : Composition.Data m P d N e t X q r K C)
    (hU : IsOpen U) (hKU : K ⊆ U) (hs : ∀ z ∈ U, b.RegularAt z)
    (hφ : ∀ s, ContDiff ℝ ∞ (φ s)) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s))
    (hq : ∀ s z, Evolution e t a y b (q s) (r s) (φ s) (X s z))
    (hr : ∀ s z, Equations e t b (r s) (ψ s) (X s z)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m 1 (fun z => directional e t
          (mixed e α (values (q s) (φ s) - values (r s) (ψ s))) (X s z)) ≤
        L * P.μ s ^ (-1/2 : ℝ) * P.F s :=
  estimate h hU hKU hs hφ hψ (fun s z => equations_of_evolution (hq s z)) hr

end Slices
end
end Cusp.ValueRate
