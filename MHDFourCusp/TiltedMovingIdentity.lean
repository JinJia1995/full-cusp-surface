import MHDFourCusp.TiltedMovingTerminal

/-!
# Exact terminal compression identity in pressure variables

The variation of K in the normal direction is reconstructed by the
same symmetric derivative that yields the variation of Λ. The projected
time and normal letters are read on the actual trial, and stationarity
is a consequence of nonnegativity on the terminal slab.
-/
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Chart Eigen Args)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab terminal follow inset sectionAt angle_in)
open Lifted (readSpacing)
open scoped ContDiff

variable {ε t₀ κ B c k A : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

def angularGradient (T : Angles → ℝ) (z : Angles) : Angles :=
  fun j => fderiv ℝ T z (Pi.single j 1)

/-- The same direction in the slope argument that occurs when the
oriented normal (1,−K) changes by (0,∇T). -/
def groupFactor (e : Eigen) (x : Args) (w : Angles) :=
  1 + fderiv ℝ e.speed x (0,w)

namespace Roof

theorem contact_identity {e : Eigen} {z : Angles} {F : Q} {L : X →L[ℝ] Q}
    (reg : (symbols e).RegularAt F) (zero : F.2.1.1 = 0)
    (station : (L ea).2.1.1 = 0)
    (drift : ∀ y, (L (angle_in y)).2.1.1 = -(L et).2.1.1 * fderiv ℝ T z y)
    (symm : ∀ v w : X, fderiv ℝ (Lifted.row e) F (L v) w =
      fderiv ℝ (Lifted.row e) F (L w) v)
    (column : (L ea).1 = e.vector (pressureArgs F)) :
    (L ea).2.1.2 = -(L et).2.1.1 • angularGradient T z ∧
    groupFactor e (pressureArgs F) (angularGradient T z) * (L et).2.1.1 =
      fderiv ℝ e.speed (pressureArgs F) (e.vector (pressureArgs F),0) := by
  have angle (y : Angles) : Roof.rowAt y (L ea).2.1.2 =
      -(L et).2.1.1 * fderiv ℝ T z y := by
    rw [← Lifted.row_angle reg, symm,Lifted.row_b reg,drift]
  have tilt : (L ea).2.1.2 = -(L et).2.1.1 • angularGradient T z := by
    funext j
    have eq := angle (Pi.single j 1)
    change (L ea).2.1.2 j = -(L et).2.1.1 * fderiv ℝ T z (Pi.single j 1)
    rw [Roof.rowAt_eval] at eq
    fin_cases j <;> simpa [Pi.single_apply] using eq
  have time := symm et ea
  rw [Lifted.row_b reg,Lifted.row_t reg zero station] at time
  have col : pressureArgs (L ea) = (e.vector (pressureArgs F),0) +
      (-(L et).2.1.1) • ((0,angularGradient T z) : Args) := by
    apply Prod.ext <;> simp [pressureArgs,tilt,column]
  rw [col,map_add,map_smul,smul_eq_mul] at time
  refine ⟨tilt,?_⟩
  unfold groupFactor
  linarith only [time]

end Roof

theorem CenteredPencil.field_stationary
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (started : 0 < t₀) (g : ContDiff ℝ 1 T)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (sm : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (pay : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j h.field x‖ ≤ B)
    (z : Angles) (zero : (follow T h.label h.field z).2.1.1 = 0) :
    let L := follow T h.label (fderiv ℝ h.field) z
    (L ea).2.1.1 = 0 ∧
    ∀ y, (L (angle_in y)).2.1.1 = -(L et).2.1.1 * fderiv ℝ T z y := by
  intro L
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have first (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1) (by decide)
  have second (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1+1) (by decide)
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at first second
  let p := sectionAt h.label z
  have mem : p ∈ slab (a 0) (b 0) := h.label_inside z
  have deriv := Roof.terminal_deriv hτ h.floor g sm first second mem
  have apply := readSpacing.hasFDerivAt.comp p deriv
  have min : IsLocalMin (readSpacing ∘ terminal T h.field) p :=
    eventually_of_mem ((Roof.open_slab _ _).mem_nhds mem) fun x hx =>
      zero.trans_le (h.field_positive started lo up x hx)
  have vanish (v : Base) : readSpacing (L (fderiv ℝ T z v.1,v)) = 0 := by
    have aux := DFunLike.congr_fun (min.hasFDerivAt_eq_zero apply) v
    simp only [ContinuousLinearMap.comp_apply,Roof.graph_apply (g.differentiable le_rfl)] at aux
    exact aux
  constructor
  · have eq := vanish (0,1)
    simp only [map_zero] at eq
    exact eq
  · intro y
    have eq := vanish (y,0)
    have split : ((fderiv ℝ T z y,y,0) : X) = fderiv ℝ T z y • et + angle_in y := by
      change ((_,y,0) : X) = _ • et + ((0,y,0) : X)
      simp [et]
    change readSpacing (L (fderiv ℝ T z y,y,0)) = 0 at eq
    rw [split,map_add,map_smul,map_add,map_smul,smul_eq_mul] at eq
    change readSpacing (L (angle_in y)) = -readSpacing (L et) * fderiv ℝ T z y
    linarith only [eq]

/-- The denominator is the actual time word in the tilted history.
No derivative of J or of an eigenvalue is an input to this estimate. -/
theorem Budget.terminal_identity (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ∀ (z : Angles) {W D : Icc a b → ℝ} {Z v : Icc a b → Q}
        {R : Icc a b → State} {B : ℝ},
      let d := h.trial z
      let G := (h.sheet z).G
      let y := h.center z
      DomainTrace u d.q d.F d.T G W Z R D →
      Differential u d.q d.F d.T G i ε B Z v →
      groupFactor d.q.e (pressureArgs (Z y)) (angularGradient T z) * (v y).2.1.1 =
        fderiv ℝ d.q.e.speed (pressureArgs (Z y)) (d.q.e.vector (pressureArgs (Z y)),0) := by
  obtain ⟨C,_,price⟩ := w.field_bounds i
  filter_upwards [price,w.time_regular i hk,w.final_range i,w.last_derivatives i hk]
    with ε cost clock range words
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src z W D Z v R B d G y tr diff
  have pay := cost h started hr left right lo up
  have sm (x) (hx : x ∈ below T (a 0) (b 0)) := (pay x hx).1
  have bound (x) (hx : x ∈ below T (a 0) (b 0)) (j : ℕ) (hj : j ≤ 3) :=
    (pay x hx).2 j (hj.trans (by decide))
  have g : ContDiff ℝ 1 T := (clock h hr left right lo up src).2.1.of_le (by decide)
  let F := follow T h.label h.field z
  let L := follow T h.label (fderiv ℝ h.field) z
  have eq : F = Z y := (h.terminal_matches started z (h.phase z) tr).2.1
  have reg : (symbols d.q.e).RegularAt F := by
    rw [eq]
    exact (range d y (Z y) (tr.packed.tendsto_at y)).2
  have zero : F.2.1.1 = 0 := by rw [eq,tr.spacing]; exact h.zero z
  have last := (h.sheet z).last
  rw [h.chart,h.map,h.time] at last
  obtain ⟨Z₁,Z₂,Z₃,props,along⟩ := words d src last tr
  have room : 0 ∈ span y := ⟨sub_neg.mpr (h.label_inside z).1,sub_pos.mpr (h.label_inside z).2⟩
  have der : HasDerivAt (Z ∘ line y) (Z₁ y) 0 := by simpa only [line_zero] using (along y 0 room).2.1
  have normal : L ea = Z₁ y := h.field_normal started g sm bound z tr der
  have column : (L ea).1 = d.q.e.vector (pressureArgs F) := by
    rw [normal,eq,(props y).2.2.2.2.2.2]
    rw [h.zero,zero_smul,add_zero]
  have time : L et = v y := h.field_time started sm bound z diff
  obtain ⟨station,drift⟩ := h.field_stationary started g lo up sm bound z zero
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have row (x) (hx : x ∈ below T (a 0) (b 0)) :
      HasFDerivAt h.position (Lifted.row d.q.e (h.field x)) x := by
    rw [d.row]
    exact h.position_deriv started lo up g.continuous hx
  have symm := Roof.row_symmetry hτ h.floor g.continuous h.label_inside
    (fun x hx => h.position_smooth lo up g.continuous hx) row sm bound z (Lifted.row_smooth reg)
  have law := (Roof.contact_identity (T := T) (z := z) (L := L)
    reg zero station drift symm column).2
  rw [time,eq] at law
  exact law

#print axioms Roof.contact_identity
#print axioms Budget.terminal_identity
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
