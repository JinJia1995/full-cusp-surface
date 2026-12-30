import MHDFourCusp.GeneralEntranceInlet

/-!
# The actual smooth pressure inverse in the clock normalization
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}


/-- A pressure value in the physical clock normalization is divided
by the compression ratio when using the calibrated inverse. -/
def originalLabel (i : Family) (b ε a r : ℝ) (d : Localization.Profile) (U : Profile) (z : State)
    (q : Point) :=
  Pressure.inverse (calibrated i b ε d U z) a r (q.1,q.2/ratio i d)

def pressureWidth (J r : ℝ) := r/(4*J)

def opening (J r t : ℝ) := {q : Point | q.1 ∈ Ioo (t-r) t ∧ |q.2| < pressureWidth J r}

theorem opening_open (J r t : ℝ) : IsOpen (opening J r t) :=
  (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_snd.abs continuous_const)

variable (h : Inlet c i b ε w r B J t a x d R U z N)
include h

theorem Inlet.width : 0 < pressureWidth J r :=
  div_pos h.radius.1 (mul_pos (by norm_num) (zero_lt_one.trans h.cost.one))

theorem Inlet.room_label (hm : |m| < pressureWidth J r) : |m/ratio i d| < r/4 := by
  have pos := zero_lt_one.trans h.cost.one
  rw [div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr (ratio_pos i d))]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.cost.inverse (abs_nonneg _))
  exact (lt_div_iff₀ pos).mp (by rw [div_div]; exact hm)

theorem Inlet.leaf (hu : u ∈ Ico (t-r) t) (hm : |m| < pressureWidth J r) :
    let y := originalLabel i b ε a r d U z (u,m)
    y ∈ Ioo (a-r) (a+r) ∧ calibrated i b ε d U z (u,y) = m/ratio i d ∧
      mark i b ε U z (u,y) = m ∧
      ∀ y' ∈ Icc (a-r) (a+r), mark i b ε U z (u,y') = m → y' = y := by
  let q := (u,m/ratio i d)
  have root := h.strip.spec (q := q) hu (h.room_label hm).le
  intro y
  have eq : calibrated i b ε d U z (u,y) = m/ratio i d := root.2.1
  refine ⟨root.1,eq,?_,?_⟩
  · rw [mark_eq i b ε d,eq,mul_div_cancel₀ _ (ratio_pos i d).ne']
  intro v hv ev
  rw [mark_eq i b ε d,mul_comm] at ev
  exact root.2.2 v hv ((eq_div_iff (ratio_pos i d).ne').mpr ev)

theorem Inlet.label_smooth (hq : q ∈ opening J r t) :
    ContDiffAt ℝ ∞ (originalLabel i b ε a r d U z) q := by
  let p' := fun x : Point => (x.1,x.2/ratio i d)
  let f := calibrated i b ε d U z
  let y := originalLabel i b ε a r d U z q
  have hu := Ioo_subset_Ico_self hq.1
  have inside : y ∈ Ioo (a-r) (a+r) := (h.leaf hu hq.2).1
  have hy := (abs_lt.mpr ⟨show -r < y-a by linarith only [inside.1],
    show y-a < r by linarith only [inside.2]⟩).le.trans h.radius.2
  have live := h.band.strip _ ⟨(sub_le_sub_left h.radius.2 t).trans hu.1,hu.2⟩ _ hy
  have hf : ContDiffAt ℝ ∞ f (q.1,y) :=
    ((rayPressure_smooth h.bg live.2.2.1).sub contDiffAt_const).div_const _
  have sm := h.strip.smooth (q := p' q) (mem_of_superset
    (Ioo_mem_nhds hq.1.1 hq.1.2) Ioo_subset_Ico_self) (h.room_label hq.2) hf
  have coord : ContDiff ℝ ∞ p' := contDiff_fst.prodMk (contDiff_snd.div_const _)
  exact sm.comp q coord.contDiffAt

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.opening_open
#print axioms MHDFourCusp.MHD.General.Inlet.width
#print axioms MHDFourCusp.MHD.General.Inlet.room_label
#print axioms MHDFourCusp.MHD.General.Inlet.leaf
#print axioms MHDFourCusp.MHD.General.Inlet.label_smooth
