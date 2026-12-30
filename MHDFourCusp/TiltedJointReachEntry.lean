import MHDFourCusp.TiltedJointReach
import MHDFourCusp.TiltedJointEntryBox
import MHDFourCusp.LowerMatrixTrace
import MHDFourCusp.PrefixRestartUniqueness
import MHDFourCusp.TiltedRestart27Prefix

/-!
# A positive tilted interval in the greatest physical development

The starting prefix is an ordinary physical one. Each tilted stage uses
the original field, pressure gauge and branch, but may choose its own
periodic position. Only points on the tested cell are required to be in
the development. The early part of the final representative is taken
from the original chart, even at labels outside the shrinking cell.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
open Cusp FullBoundary Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureWord.Top (lowerLapse)
open MHD.PressureWord.Top.Joint.Cut (entry_profile_bound)
open MHD.PressureEnergy (Box Space event)
open MHD.PressureRows (label dy Axis)
open MHD.Divergence (dt)
open MHD.CartesianEnergy (bottom)
open MHDFourCusp.TiltedReach (Atlas)
open scoped ContDiff

variable {b B : Box} {g ψ : Point → ℝ} {q : PressureRows.Chart} {ε d H v : ℝ}

structure Lapse (B : Box) (g : Point → ℝ) : Prop where
  cont : Continuous g
  fixed : ∀ s z, g (event s z) = g (event 0 z)
  periodic : ∀ j, Function.Periodic g (B.shift j)
  size : ∀ z ∈ Icc B.lo B.hi, g (event 0 z) ∈ Ioc 0 2

/-- The parent aperture, not the moving aperture, pays for the bound
on the lapse. This controls the whole incoming face. -/
theorem lapse_eventually (d : ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (ht : ∀ x (s : ℝ), ψ (x+s • dt) = ψ x)
    (hp : ∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ B : Box, B.lo = bottom d → B.hi = CartesianEnergy.top d →
      Lapse B (lowerLapse ψ ε) := by
  obtain ⟨G,_,hG⟩ := entry_profile_bound d hψ
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε*G < 1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simp)
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε he heG
  change 0 < ε at he
  intro B hl hr
  refine ⟨continuous_const.add (continuous_const.mul hψ.continuous),?_,?_,?_⟩
  · intro s z
    have eq : event s z = event 0 z + s • dt := by
      rw [event,event,zero_smul,zero_add,add_comm]
      rfl
    simp only [eq,lowerLapse,ht]
  · intro j x
    have shift : B.shift j = (2*Real.pi) • dy j := by
      rw [Box.shift,hr,hl,CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
      rfl
    simp only [shift,lowerLapse,hp j x]
  · intro z hz
    rw [hl,hr] at hz
    have hs := (mul_le_mul_of_nonneg_left (hG d le_rfl z hz) he.le).trans_lt heG
    rw [← abs_of_pos he,← abs_mul,abs_lt] at hs
    unfold lowerLapse
    exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩

def sectionPoint (B : Box) (g : Point → ℝ) (s : ℝ) (z : Space) :=
  event (B.start + s*g (event 0 z)) z

theorem sectionPoint_eq (hg : Lapse B g) (s : ℝ) (z : Space) :
    sectionPoint B g s z =
      affineClock (Cartesian.time 2) (B.start • dt) g (event s z) := by
  have hc : Cartesian.time 2 (event s z) = s := by
    simp [event,PressureEnergy.vec,Cartesian.e,Cartesian.time]
  rw [sectionPoint,affineClock,PressureRows.clockChange,hc,hg.fixed s]
  change (B.start+s*g (event 0 z)) • dt + Cartesian.spatial 2 z =
    s • dt + Cartesian.spatial 2 z + (s*(g (event 0 z)-1)) • dt + B.start • dt
  rw [show B.start+s*g (event 0 z) = s+s*(g (event 0 z)-1)+B.start by ring,add_smul,add_smul]
  abel

def localTime (B : Box) (g : Point → ℝ) (p : Point) :=
  (Cartesian.time 2 p - B.start) / g p

theorem localTime_section (hg : Lapse B g) (s : ℝ) {z : Space} (hz : z ∈ Icc B.lo B.hi) :
    localTime B g (sectionPoint B g s z) = s := by
  have hc (t : ℝ) : Cartesian.time 2 (event t z) = t := by
    simp [event,PressureEnergy.vec,Cartesian.e,Cartesian.time]
  rw [localTime,sectionPoint,hc,add_sub_cancel_left,hg.fixed (B.start+s*g (event 0 z)) z,
    mul_div_cancel_right₀ _ (hg.size z hz).1.ne']

theorem localTime_cont (hg : Lapse B g) (s : ℝ) {z : Space} (hz : z ∈ Icc B.lo B.hi) :
    ContinuousAt (localTime B g) (event s z) :=
  ((Cartesian.time 2).continuous.continuousAt.sub continuousAt_const).div hg.cont.continuousAt
    ((hg.fixed s z).trans_ne (hg.size z hz).1.ne')

def position (q : PressureRows.Chart) (φ : Point → ℝ) : PressureRows.Chart := { q with Φ := φ }

/-- The membership and the field germ refer to the very same solution,
not to a new development selected separately at each restart. -/
structure Represents (D : Set Point) (U : Point → State) (q : PressureRows.Chart) (c : ℝ) (x : Point) : Prop where
  smooth : Smooth q x
  gauge : ∀ᶠ y in 𝓝 x, q.e.ℓ (q.U y) = label y + c
  inside : q.graph x ∈ D
  field : q.u =ᶠ[𝓝 (q.graph x)] U

theorem Represents.transfer {D : Set Point} {U : Point → State} {c : ℝ} {x : Point}
    {φ χ : Point → ℝ} (h : Represents D U (position q φ) c x) (he : χ =ᶠ[𝓝 x] φ) :
    Represents D U (position q χ) c x := by
  have hg : SameChartGerm (position q φ) (position q χ) x := ⟨rfl,he,EventuallyEq.rfl⟩
  refine ⟨hg.smooth h.smooth,?_,?_,?_⟩
  · filter_upwards [hg.value h.smooth,h.gauge] with y hy hq
    rw [hy]
    exact hq
  · rw [hg.graph.eq_of_nhds]
    exact h.inside
  · rw [hg.graph.eq_of_nhds]
    exact h.field

def atlas (q : PressureRows.Chart) (D : Set Point) (U : Point → State) (c : ℝ)
    (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hg : Lapse B g) :
    Atlas Point (Top.Cell b) Axis where
  clock := localTime B g
  point := fun s z => sectionPoint B g s z
  path := fun z => ((continuous_const.add (continuous_id.mul continuous_const)).smul
      continuous_const).add continuous_const
  stamp := fun s z => localTime_section hg s (sub z.property)
  localClock := fun _ z => localTime_cont hg _ (sub z.property)
  turn := fun j x => x+B.shift j
  clockTurn := by
    intro j x
    rw [localTime,localTime,time_shift_pressure,hg.periodic j x]
  initial := fun z => q.Φ (event B.start z)
  test := fun φ s z => Represents D U (position q φ) c (sectionPoint B g s z)
  transfer := fun h he => h.transfer he
  regular := fun h => h.smooth.graph.continuousAt
  meet := by
    intro φ χ s z h h' he
    refine pressure_germ_unique h.smooth h'.smooth h.gauge h'.gauge ?_ rfl EventuallyEq.rfl
    simp only [position,PressureRows.Chart.graph,he]

private theorem retain_start {X Y ι : Type*} [TopologicalSpace X] {A : Atlas X Y ι}
    {f φ : X → ℝ} {a T : ℝ} (ha : 0 < a) (hat : a ≤ T) (hseed : A.Runs f a)
    (hφ : ∀ s ∈ Ico 0 T, A.Runs φ s) :
    ∃ χ, (∀ x, A.clock x < a/2 → ContinuousAt A.clock x → χ =ᶠ[𝓝 x] f) ∧
      ∀ s ∈ Ico 0 T, A.Runs χ s := by
  have h₀ := (half_pos ha).le
  have ht := (half_lt_self ha).trans_le hat
  have base := hseed.restrict (half_le_self ha.le)
  refine ⟨A.switchAt (a/2) f φ,?_,?_⟩
  · intro x hx hc
    filter_upwards [hc.eventually_lt continuousAt_const hx] with p hp
    exact if_pos hp.le
  · intro s hs
    let t := max (a/2) s
    have later := hφ t ⟨h₀.trans (le_max_left _ _),max_lt ht hs.2⟩
    have hst : a/2 ≤ t := le_max_left _ _
    have pasted := base.paste h₀ hst later.periodic
      (fun z => (base.agree later ⟨h₀,le_rfl⟩ hst z).self_of_nhds)
      (fun _ hu => later.valid _ (Icc_subset_Icc_left h₀ hu))
    exact pasted.restrict (le_max_right _ _)

variable {P : FullBoundary.Problem 2 State} {u : Development P}

/-- A positive physical interval seeds a tilted stage. Apply this with
the endpoint supplied by `Cell.prefix_of_face`, or with the end of the
actual incoming physical box. The cap H may be `2*ε^50`. -/
theorem maximal_of_physical (hU : Greatest u) (hB : 0 < B.start)
    (hv : B.start < v) (hp : v ∈ physicalPrefixes P B q) (hH : 0 < H)
    (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hg : Lapse B g) :
    ∃ c : ℝ, let A := atlas q u.dom u.sol c sub hg
      let S := A.times H
      let T := sSup S
      S.Nonempty ∧ BddAbove S ∧ T ∈ Ioc 0 H ∧ T ∈ upperBounds S ∧
      ∃ φ : Point → ℝ, MatchesFace B q B (position q φ) ∧
        (∀ z ∈ Icc B.lo B.hi, φ =ᶠ[𝓝 (event B.start z)] q.Φ) ∧
        (∀ j, Function.Periodic q.u (B.shift j)) ∧
        (∀ j, Function.Periodic φ (B.shift j)) ∧
        ∀ s ∈ Ico 0 T, A.Runs φ s := by
  obtain ⟨hv₀,strip,rep⟩ := hp
  have hp : v ∈ physicalPrefixes P B q := ⟨hv₀,strip,rep⟩
  obtain ⟨c,gauge⟩ := strip.fixed_gauge
  refine ⟨c,?_⟩
  intro A S T
  let a := min H ((v-B.start)/2)
  have ha : 0 < a := lt_min hH (half_pos (sub_pos.mpr hv))
  have haH : a ≤ H := min_le_left _ _
  have seed : A.Runs q.Φ a := by
    refine ⟨strip.coordinate,?_,?_⟩
    · intro z
      change q.Φ (sectionPoint B g 0 z) = q.Φ (event B.start z)
      simp [sectionPoint]
    · intro s hs z
      have sz := hg.size z (sub z.property)
      have ht : B.start+s*g (event 0 z) ∈ Icc B.start v := by
        refine ⟨le_add_of_nonneg_right (mul_nonneg hs.1 sz.1.le),?_⟩
        have hh := mul_le_mul_of_nonneg_left sz.2 hs.1
        have hs' : s ≤ (v-B.start)/2 := hs.2.trans (min_le_right _ _)
        linarith only [hh,hs']
      have reach := physical_prefix_representation hp hU (hB.trans_le ht.1) ht (sub z.property)
      exact ⟨strip.smooth _ ht z (sub z.property),gauge _ ht z (sub z.property),reach.1,reach.2.1⟩
  obtain ⟨ne,bd,mx,up,φ,hφ⟩ := Atlas.maximal ⟨ha,haH⟩ seed
  have haT : a ≤ T := up ⟨⟨ha.le,haH⟩,q.Φ,seed⟩
  obtain ⟨χ,he,run⟩ := retain_start ha haT seed hφ
  have pos (z) (hz : z ∈ Icc B.lo B.hi) : χ =ᶠ[𝓝 (event B.start z)] q.Φ := by
    refine he _ ?_ (localTime_cont hg _ hz)
    change localTime B g (event B.start z) < a/2
    have eq := localTime_section hg 0 hz
    simpa only [sectionPoint,zero_mul,add_zero] using eq.trans_lt (half_pos ha)
  refine ⟨ne,bd,mx,up,χ,⟨rfl,rfl,?_⟩,pos,strip.solution,(run 0 ⟨le_rfl,mx.1⟩).periodic,run⟩
  intro z hz
  have h : SameChartGerm q (position q χ) (event B.start z) := ⟨rfl,pos z hz,EventuallyEq.rfl⟩
  exact h.state (strip.smooth _ (left_mem_Icc.mpr hv₀) z hz)

/-- It suffices to restart cuts arbitrarily close to the supremum, with
a radius uniform in the cut but allowed to depend on the positive floor.
The new chart is spliced before T; no value of the old chart there is used. -/
theorem progress_of_patches {X Y ι : Type*} [TopologicalSpace X] {A : Atlas X Y ι}
    {f : X → ℝ} {T : ℝ} {m : ℝ → ℝ} (he : 0 < ε) (hT : 0 < T)
    (before : ∀ s ∈ Ico 0 T, A.Runs f s)
    (ht : T ≤ (51/49)*ε^50) (j : ℝ) (hj : 0 < j) (floor : ∀ s ∈ Ico 0 T, j ≤ m s)
    (restart : ∀ l > (0:ℝ), (∀ s ∈ Ico 0 T, l ≤ m s) →
      ∃ r > (0:ℝ), ∀ᶠ s in 𝓝[<] T, A.Patch f s (s+r)) :
    ∃ v ∈ A.times (2*ε^50), T < v := by
  obtain ⟨r,hr,patch⟩ := restart j hj floor
  have hH : T < 2*ε^50 := ht.trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) (pow_pos he 50))
  have tail : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo (max 0 (T-r)) T :=
    Ioo_mem_nhdsLT (max_lt hT (sub_lt_self T hr))
  obtain ⟨s,⟨hs,hsT⟩,g,hg,hm,hv⟩ := (tail.and patch).exists
  have hs₀ := (le_max_left _ _).trans_lt hs
  have hlt : T < min (2*ε^50) (s+r) :=
    lt_min hH ((sub_lt_iff_lt_add).mp ((le_max_right _ _).trans_lt hs))
  have run := (before s ⟨hs₀.le,hsT⟩).paste hs₀.le (le_add_of_nonneg_right hr.le) hg hm hv
  exact ⟨_,⟨⟨(hT.trans hlt).le,min_le_left _ _⟩,_,run.restrict (min_le_right _ _)⟩,hlt⟩

end MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.Tilted.lapse_eventually
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.Tilted.maximal_of_physical
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.Tilted.progress_of_patches
