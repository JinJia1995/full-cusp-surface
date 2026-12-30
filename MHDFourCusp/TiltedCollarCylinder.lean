import MHDFourCusp.TiltedChartWallPhysical
import MHDFourCusp.TiltedChartCubic
import MHDFourCusp.CollarChartPullback
import MHDFourCusp.PressureEigenScale

/-!
# Physical cylinders before collar inversion

Fix a pressure label and one angular representative. All estimates below
are on actual horizontal and vertical segments of the physical cylinder.
No pressure chart at a positive elapsed time is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel)
open PressureRows (Chart Eigen D HasD db label)
open PressureRows.Chart (restartRayAt)
open GraphVector.FixedWall (graph_ray ray_deriv)
open Divergence (Field dt SolvesAt)
open scoped ContDiff

variable {q : Chart} {y : Strip.Point 2} {N : ℕ} {A ε t₀ t x : ℝ}

def center (q : Chart) (y : Strip.Point 2) (t₀ : ℝ) := q.Φ (atLabel t₀ y)
def phys (y : Strip.Point 2) (t x : ℝ) := restartRayAt (atLabel t y) x
def spanTime (t₀ ε : ℝ) := Icc t₀ (t₀+6*ε^50)
def cross (X ε : ℝ) := Icc (X-ε^18) (X+ε^18)

theorem cross_iff {X : ℝ} : x ∈ cross X ε ↔ |x-X| ≤ ε^18 := by
  rw [cross,mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem center_mem (X ε : ℝ) : X ∈ cross X ε := by
  rw [cross_iff,sub_self,abs_zero]
  positivity

theorem start_mem (t₀ ε : ℝ) : t₀ ∈ spanTime t₀ ε :=
  ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

theorem phys_center (q : Chart) (y : Strip.Point 2) (t₀ : ℝ) :
    phys y t₀ (center q y t₀) = q.graph (atLabel t₀ y) := rfl

theorem label_at (t : ℝ) (y : Strip.Point 2) : label (atLabel t y) = y 0 := by
  rw [atLabel,map_add,map_smul,PressureRows.label_t,smul_zero,zero_add]
  rfl

theorem phys_time (y : Strip.Point 2) (t x : ℝ) :
    HasDerivAt (fun s => phys y s x) dt t := by
  have eq : (fun s => phys y s x) =
      fun s => s • dt + Cartesian.spatial 2 y + (x-y 0) • db := by
    funext s
    rw [phys,restartRayAt,label_at]
    rfl
  rw [eq]
  simpa only [one_smul] using
    ((((hasDerivAt_id' t).smul_const dt).add_const (Cartesian.spatial 2 y)).add_const
      ((x-y 0) • db))

def Cylinder (q : Chart) (y : Strip.Point 2) (N : ℕ) (A ε t₀ : ℝ) : Prop :=
  ∀ t ∈ spanTime t₀ ε, ∀ x ∈ cross (center q y t₀) ε,
    let p := phys y t x
    ContDiffAt ℝ ∞ q.u p ∧ (∀ᶠ w in 𝓝 p, SolvesAt q.u w) ∧
    ∀ β : Word, β.length ≤ N+1 → ‖jet β q.u p‖ ≤ A/ε^(8*β.length)

private theorem along {f : ℝ → State} {I : Set ℝ} {a b M : ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I)
    (h : ∀ s ∈ I, ∃ w : State, HasDerivAt f w s ∧ ‖w‖ ≤ M) :
    ‖f b - f a‖ ≤ M*|b-a| := by
  rw [← Real.norm_eq_abs]
  exact hI.norm_image_sub_le_of_norm_deriv_le (fun s hs => by
    obtain ⟨w,hw,_⟩ := h s hs
    exact hw.differentiableAt) (fun s hs => by
      obtain ⟨w,hw,hM⟩ := h s hs
      rwa [hw.deriv]) ha hb

/-- Follow the centre in time first, and then the longitudinal line. -/
theorem rectangle_drift {X M : ℝ} {f : Field}
    (hM : 0 ≤ M) (ht : t ∈ spanTime t₀ ε) (hx : x ∈ cross X ε)
    (data : ∀ s ∈ spanTime t₀ ε, ∀ z ∈ cross X ε,
      let p := phys y s z
      DifferentiableAt ℝ f p ∧ ‖D dt f p‖ ≤ M ∧ ‖D db f p‖ ≤ M) :
    ‖f (phys y t x)-f (phys y t₀ X)‖ ≤ M*(|x-X|+6*ε^50) := by
  have ha := center_mem X ε
  have Δ := along (f := fun z => f (phys y t z)) (M := M) (convex_Icc _ _) ha hx
    (fun z hz => ⟨_,(data t ht z hz).1.hasFDerivAt.comp_hasDerivAt z
      (ray_deriv (atLabel t y) z),(data t ht z hz).2.2⟩)
  have τ := along (f := fun s => f (phys y s X)) (M := M) (convex_Icc _ _)
    (start_mem t₀ ε) ht (fun s hs => ⟨_,(data s hs X ha).1.hasFDerivAt.comp_hasDerivAt s
      (phys_time y s X),(data s hs X ha).2.1⟩)
  have hτ : |t-t₀| ≤ 6*ε^50 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2]
  rw [mul_add]
  have tri := dist_triangle (f (phys y t x)) (f (phys y t X)) (f (phys y t₀ X))
  simp only [dist_eq_norm] at tri
  exact tri.trans (add_le_add Δ (τ.trans (mul_le_mul_of_nonneg_left hτ hM)))

theorem Cylinder.first (h : Cylinder q y N A ε t₀) (he : 0 < ε) (hA : 0 ≤ A)
    (ht : t ∈ spanTime t₀ ε) (hx : x ∈ cross (center q y t₀) ε) :
    ‖q.u (phys y t x)-q.U (atLabel t₀ y)‖ ≤ A/ε^8*(|x-center q y t₀|+6*ε^50) := by
  refine rectangle_drift (f := q.u) (y := y) (by positivity) ht hx ?_
  intro s hs z hz
  obtain ⟨smooth,_,words⟩ := h s hs z hz
  exact ⟨smooth.differentiableAt (by simp),words [none] (by simp),words [some 0] (by simp)⟩

theorem Cylinder.second (h : Cylinder q y N A ε t₀) (hN : 1 ≤ N)
    (he : 0 < ε) (hA : 0 ≤ A) (ht : t ∈ spanTime t₀ ε)
    (hx : x ∈ cross (center q y t₀) ε) (i : Index) :
    ‖D (Cartesian.e i) q.u (phys y t x)-D (Cartesian.e i) q.u (q.graph (atLabel t₀ y))‖ ≤
      A/ε^16*(|x-center q y t₀|+6*ε^50) := by
  refine rectangle_drift (f := D (Cartesian.e i) q.u) (y := y) (by positivity) ht hx ?_
  intro s hs z hz
  obtain ⟨smooth,_,words⟩ := h s hs z hz
  have h₂ := smooth.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  exact ⟨(HasD.mixed h₂ dt (Cartesian.e i)).diff,words [i,none] (by simp [hN]),
    words [i,some 0] (by simp [hN])⟩

def rowCost (e : Eigen) (A : ℝ) := (1+‖e.ℓ‖)*A

variable {e : Eigen}

theorem rowCost_ge (e : Eigen) (hA : 0 ≤ A) : A ≤ rowCost e A := by
  unfold rowCost
  linarith only [mul_nonneg (norm_nonneg e.ℓ) hA]

theorem project_drift (he : 0 < ε) (hA : 0 ≤ A) (row : q.e = e.scaled ε)
    {v w : State} {m : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : ‖v-w‖ ≤ A/ε^m*L) :
    |q.e.ℓ v-q.e.ℓ w| ≤ rowCost e A/ε^(m+1)*L := by
  rw [← map_sub,row]
  change |ε⁻¹ * e.ℓ (v-w)| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr he),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((e.ℓ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (inv_pos.mpr he).le).trans ?_
  calc
    _ = ‖e.ℓ‖*A/ε^(m+1)*L := by rw [pow_succ]; field_simp; ring
    _ ≤ _ := by
      unfold rowCost
      gcongr
      exact le_add_of_nonneg_left zero_le_one

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
