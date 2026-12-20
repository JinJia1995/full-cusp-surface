import FiberShape
import TerminalFiberJets

open Set Filter
open Cusp.Strip Cusp.Chain
open scoped Topology ContDiff

namespace Cusp.SimpleWave.Axes

variable {ι : Type} {κ D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ} (ax : Axes e t a y θ l lo up R)

/-- Restricting a mixed directional jet to a fixed transverse fiber adds one
longitudinal direction. This applies to both the position and state charts. -/
theorem labelLine_mixed_jet_deriv {q : D → V} (hq : ContDiff ℝ ∞ q)
    (s : ℝ) (z : Icc lo up) (j : List κ) (p : ℝ) :
    HasDerivAt (fun u => mixed e j q (ax.labelLine s z u))
      (mixed e (a :: j) q (ax.labelLine s z p)) p := by
  have hd : HasDerivAt (fun u => mixed e j q (ax.labelLine s z u))
      (directional e a (mixed e j q) (ax.labelLine s z p)) p :=
    ((contDiff_infty_iff_fderiv.mp (Composition.smooth e j hq)).1 _).hasFDerivAt.comp_hasDerivAt p
      (ax.labelLine_deriv s z p)
  rw [ValueRate.commute e a j hq, ← mixed_cons] at hd
  exact hd

omit [NormedSpace ℝ V] in
/-- Uniform box convergence restricts to any fixed transverse fiber with
uniform convergence on the full label interval, including both endpoints. -/
theorem tendstoUniformlyOn_labelLine {β : Type*} {L : Filter β}
    {F : β → D → V} {u : β → ℝ} {G : Icc lo up → V}
    (h : TendstoUniformly (fun i z => F i (ax.point (u i) z)) G L)
    (z : Icc lo up) :
    TendstoUniformlyOn (fun i p => F i (ax.labelLine (u i) z p))
      (fun p => G (ax.withLabel z p)) L (Icc (-R) R) := by
  rw [Metric.tendstoUniformly_iff] at h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h ε hε] with i hi p hp
  simpa only [ax.point_withLabel _ z hp] using hi (ax.withLabel z p)

/-- All compatible regular jets on a common box give compatible terminal
longitudinal jets, without assuming that the terminal inverse is smooth. -/
theorem terminal_labelLine_jets {β : Type*} {L : Filter β} [NeBot L]
    {F : β → D → V} {u : β → ℝ} {G : ℕ → Icc lo up → V} {m : ℕ}
    (hsmooth : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (hlim : ∀ k ≤ m, TendstoUniformly
      (fun i z => mixed e (List.replicate k a) (F i) (ax.point (u i) z)) (G k) L)
    (z : Icc lo up) :
    ∀ k < m, ∀ p ∈ Ioo (-R) R,
      HasDerivAt (fun x => G k (ax.withLabel z x)) (G (k+1) (ax.withLabel z p)) p := by
  apply Cusp.TerminalFiber.hasDerivAt_limit_jet (L := L) (I := Ioo (-R) R)
    (F := fun k i p => mixed e (List.replicate k a) (F i) (ax.labelLine (u i) z p))
    (G := fun k p => G k (ax.withLabel z p)) isOpen_Ioo
  · intro k hk
    exact (ax.tendstoUniformlyOn_labelLine (hlim k hk) z).mono Ioo_subset_Icc_self
  · intro k _
    filter_upwards [hsmooth] with i hi p _
    simpa only [List.replicate_succ] using ax.labelLine_mixed_jet_deriv hi (u i) z
      (List.replicate k a) p

end Cusp.SimpleWave.Axes

#print axioms Cusp.SimpleWave.Axes.labelLine_mixed_jet_deriv
#print axioms Cusp.SimpleWave.Axes.tendstoUniformlyOn_labelLine
#print axioms Cusp.SimpleWave.Axes.terminal_labelLine_jets

namespace Cusp.StripNorm

open Frame SimpleWave
open Asymptotics

variable {ι E κ : Type} {D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {n : ℕ} {lo up : Point n}
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}

/-- The existing all-label quadratic estimate fixes curvature on the
actual terminal position fiber once the terminal jets have been passed. -/
theorem Longitudinal.position_cubic_at_zero {win : ShapeWindow ref}
    {ξ : ℝ} {G P : Icc lo up → ℝ} (hshape : Longitudinal ax win ξ G P)
    {z : Icc lo up} (hz : G z = 0) {Q : ℕ → ℝ → ℝ}
    (hcont : ∀ j ≤ 4, ContinuousOn (Q j) (Ioo (-win.r) win.r))
    (hderiv : ∀ j < 4, ∀ x ∈ Ioo (-win.r) win.r, HasDerivAt (Q j) (Q (j+1) x) x)
    (hP : ∀ x ∈ Ioo (-win.r) win.r, Q 0 x = P (ax.withLabel z x))
    (hJ : ∀ x ∈ Ioo (-win.r) win.r, Q 1 x = G (ax.withLabel z x)) :
    let u := z.val ax.k
    let c := win.m/2/2
    2*c ≤ Q 3 u ∧ 0 < Q 3 u ∧
      (fun x => P (ax.withLabel z x) - P z - (Q 3 u / 6) * (x-u)^3) =O[𝓝 u]
        (fun x => (x-u)^4) := by
  intro u c
  obtain ⟨hinside, _, hquad⟩ := hshape z hz
  have hI : u ∈ Ioo (-win.r) win.r := abs_lt.mp hinside
  have hj : Q 1 u = 0 := by
    rw [hJ u hI, show u = z.val ax.k from rfl, ax.withLabel_self, hz]
  have hp : Q 0 u = P z := by
    rw [hP u hI, show u = z.val ax.k from rfl, ax.withLabel_self]
  have hevent : ∀ᶠ x in 𝓝 u, x ∈ Ioo (-win.r) win.r := isOpen_Ioo.mem_nhds hI
  have hl : ∀ᶠ x in 𝓝 u, c*(x-u)^2 ≤ Q 1 x := by
    filter_upwards [hevent] with x hx
    rw [hJ x hx]
    exact (hquad x ⟨hx.1.le,hx.2.le⟩).1
  have hc : 0 < c := half_pos (half_pos win.lower)
  have ⟨h2,h3⟩ := Cusp.TerminalFiber.spacing_jets_at_zero isOpen_Ioo (convex_Ioo _ _) hI hc
    (J := fun j => Q (j+1))
    (fun j hj => hcont (j+1) (Nat.succ_le_succ hj))
    (fun j hj => hderiv (j+1) (Nat.succ_lt_succ hj))
    hj hl
  refine ⟨h3,by linarith,?_⟩
  have h := Cusp.TerminalFiber.position_cubic_remainder isOpen_Ioo (convex_Ioo _ _) hI
    hcont hderiv hj h2
  apply h.congr'
  · filter_upwards [hevent] with x hx
    rw [hP x hx, hp]
  · rfl

end Cusp.StripNorm

#print axioms Cusp.StripNorm.Longitudinal.position_cubic_at_zero
