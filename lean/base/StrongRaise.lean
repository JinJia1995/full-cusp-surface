import CellStrong
import SlabUniform
import SlabCone
import SlabSystem

/-!
# Raising the uniform spatial derivative bound on a strict time interval

Write s = ⌊d/2⌋ + 1. At order k we compare each member of a tail with
one fixed smooth member of that tail. The initial difference has mass at
most one on the enlarged cell. All derivatives of the fixed member are
bounded there, with a constant allowed to depend on its index.

The comparison through order k+s+1 only needs k derivatives of the
first field in the supremum norm, since k+s ≤ 2(k-1)+1. Spatial
embedding then gives k+1 bounded derivatives on the smaller cell.
The last step uses k = p+1, so the initial mass parameter p+1+s suffices.
We will use p = N-s-1, so that this last comparison uses the full initial order.
-/
namespace Cusp.Cartesian
open Set Filter SimpleWave StripNorm Chain Weights
open scoped ContDiff Topology

variable {n N : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E]

section Bounds
variable [NormedSpace ℝ E]

/-- Discard the words above a given order on the same spatial cell. -/
theorem slab_mass_order {k : ℕ} (hk : k ≤ N) (period : Fin n → ℝ) (a t : ℝ)
    {U V : Space n → E} (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V) :
    Reg.mass e none k (lower a) (upper a period) (Axes.origin e none) (spatial n) U V t ≤
    Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n) U V t := by
  rw [Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ hu hv,
    Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ hu hv]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro α hα
  obtain ⟨len,space⟩ := Cell.mem_spatialWords.mp hα
  exact Cell.mem_spatialWords.mpr ⟨len.trans (Nat.succ_le_succ hk),space⟩

/-- A single smooth periodic reference has bounded derivatives of any
prescribed finite order on a slab of finite longitudinal width. -/
theorem slab_reference_bound (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (b a : ℝ) (ha : 0 < a) (m : ℕ) {V : Space n → E} (hv : ContDiff ℝ ∞ V)
    (pv : ∀ i, Function.Periodic V ((axes hr period hp).period i)) :
    ∃ L : ℝ, ∀ x, time n x ∈ Icc 0 b → |longitudinal n x| ≤ a →
      ∀ α : List (Index n), α.length ≤ m → ‖mixed e α V x‖ ≤ L := by
  let ax := axes ha period hp
  obtain ⟨L,bound⟩ := compact_word_bound e m ax.continuous (f := V) (t₀ := 0) (t₁ := b)
    (fun _ _ _ => hv.contDiffAt)
  have per (i) : Function.Periodic V (ax.period i) := by
    rw [show ax.period i = (axes hr period hp).period i by simp [ax]]
    exact pv i
  refine ⟨L,?_⟩
  intro x ht hx α hα
  obtain ⟨z,Δ,loc,_,_,shift⟩ := ax.representative_exists V (axes_span ha period hp) per x
  obtain ⟨w,_,eq⟩ := ax.relabel (time n x) z (longitudinal n x) (abs_le.mp hx)
  have place : x = ax.point (time n x) w + Δ := by rw [eq]; exact loc
  rw [place,Reg.level_periodic_word shift]
  exact bound α hα _ ht w

end Bounds

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 4800000 in
theorem slab_raise (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (compact : IsCompact H) (safe : H ⊆ Ω) (b : ℝ) (hb : 0 ≤ b) (M : ℝ)
    (V : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (V i))
    (per : ∀ i j, Function.Periodic (V i) ((axes hr period hp).period j))
    (live : ∀ᶠ i in atTop, ∀ x, time n x ∈ Icc 0 b →
      (∀ᶠ y in 𝓝 x, equation A D (V i) y) ∧
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H (V i) (time n x) M)
    {p : ℕ} (hp₀ : sob (n+1) ≤ p) (hN : p+1+sob (n+1) ≤ N)
    (initial : ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k,
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) 0 ≤ ε)
    (a : ℝ) (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop, ∀ x, time n x ∈ Icc 0 b → |longitudinal n x| ≤ a →
      V i x ∈ H ∧ ∀ α : List (Index n), α.length ≤ p+2 → none ∉ α →
        ‖mixed e α (V i) x‖ ≤ L := by
  obtain ⟨dir,C,F,normal,law,s,hW⟩ := slab_system hr period hp sys compact safe
  have raiseOrder (r : ℕ) : sob (n+1)+r ≤ p → ∀ u : ℝ, 0 < u →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop, ∀ x, time n x ∈ Icc 0 b → |longitudinal n x| ≤ u →
        V i x ∈ H ∧ ∀ α : List (Index n), α.length ≤ sob (n+1)+2+r → none ∉ α →
          ‖mixed e α (V i) x‖ ≤ L := by
    induction r with
    | zero =>
      intro _ u hu
      obtain ⟨L,hL,bound⟩ := slab_uniform hr hp prof u hu M
      refine ⟨L,hL,?_⟩
      filter_upwards [live] with i good
      exact fun x ht hx => bound (V i) (sm i) (per i) H x hx (good x ht).2
    | succ r ih =>
      intro last u hu
      let k := sob (n+1)+2+r
      have available : k + sob (n+1) ≤ N := by omega
      let S : Reg.System e none dir C B F (k-1) (k+sob (n+1)) :=
        {s with order := by omega}
      obtain ⟨d,hd,run⟩ := slab_cone hr period hp b hb u hu S normal
      have width := hu.trans_le (le_max_left u d)
      obtain ⟨L,hL,low⟩ := ih (by omega) (max u d) width
      obtain ⟨i₀,tail⟩ := eventually_atTop.mp (live.and low)
      obtain ⟨i₁,small⟩ := initial d hd 1 one_pos
      let j := max i₀ i₁
      have j₀ : i₀ ≤ j := le_max_left _ _
      have j₁ : i₁ ≤ j := le_max_right _ _
      obtain ⟨P,refBound⟩ := slab_reference_bound hr hp b (max u d) width
        (k+sob (n+1)+2) (sm j) (per j)
      have pos : 0 ≤ max L P := hL.trans (le_max_left _ _)
      obtain ⟨G,hG,estimate⟩ := run (max L P) pos
      obtain ⟨Q,hQ,embed⟩ := slab_low (E := E) (K := k) (N := k+sob (n+1)) hr hp hu le_rfl
      refine ⟨Q * Real.sqrt G + max L P,add_nonneg (mul_nonneg hQ (Real.sqrt_nonneg _)) pos,?_⟩
      filter_upwards [eventually_ge_atTop j] with i hi
      have i₀' := j₀.trans hi
      have inside (x : Space n) (ht : time n x ∈ Icc 0 b) (hx : |longitudinal n x| ≤ d) :
          ({S with L := max L P, nonneg := pos} :
            Reg.System e none dir C B F (k-1) (k+sob (n+1))).At (V i) (V j) x := by
        have hx' := hx.trans (le_max_right u d)
        obtain ⟨ui,bi⟩ := (tail i i₀').2 x ht hx'
        have uj := ((tail j j₀).2 x ht hx').1
        refine ⟨sm i,sm j,hW.symm ▸ ui,hW.symm ▸ uj,slab_solves law ((tail i i₀').1 x ht).1,
          slab_solves law ((tail j j₀).1 x ht).1,?_,?_⟩
        · exact fun α hα hn => (bi α (by omega) hn).trans (le_max_left _ _)
        · exact fun α hα _ => (refBound x ht hx' α hα).trans (le_max_right _ _)
      have start := (slab_mass_order available period d 0 (sm i) (sm j)).trans
        (small i (j₁.trans hi) j j₁)
      intro x ht hx
      have hx' := hx.trans (le_max_left u d)
      refine ⟨((tail i i₀').2 x ht hx').1,?_⟩
      intro α hα hn
      have mass := (estimate _ _ (per i) (per j) inside (time n x) ht).trans
        (mul_le_mul_of_nonneg_left start hG.le)
      rw [mul_one] at mass
      have diff := embed _ _ (sm i) (sm j) (per i) (per j) _ x rfl hx α hα hn
      have close := diff.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mass) hQ)
      exact (sub_le_iff_le_add.mp (norm_sub_norm_le (mixed e α (V i) x)
        (mixed e α (V j) x))).trans (add_le_add close
          ((refBound x ht hx' α (by omega)).trans (le_max_right _ _)))
  rw [show p+2 = sob (n+1)+2+(p-sob (n+1)) by omega]
  exact raiseOrder (p-sob (n+1)) (by omega) a ha

end Cusp.Cartesian
