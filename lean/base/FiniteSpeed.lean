import GlobalTube
import SlabFlow

/-!
# Finite propagation on the cylinder

Strict separation from the moving interval leaves a positive margin
for the base of a comparison domain. Since the separation persists
in a neighborhood, the fields agree there. For a restart we also
record how the base of the domain projects to the periodic cylinder.
-/
namespace Cusp.Reg
open Set Filter Frame Normal SimpleWave Strip
open scoped Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {s r c ν : ℝ} {U V : D → E}

theorem Geometry.outside [DecidableEq κ] [Fintype κ] (geo : Geometry ax aux b A ν)
    (hu : Tube ax aux s r U) (hv : Tube ax aux s r V) (hc : c ∈ Ioo s r)
    {p d : ℝ} (same : ∀ z, θ z = c → d ≤ |l z-p| → U z = V z)
    {x : D} (hx : θ x ∈ Ioo s r) (far : d+ν*|θ x-c| < |l x-p|) :
    U =ᶠ[𝓝 x] V := by
  have move : Continuous (fun z => d+ν*|θ z-c|) :=
    continuous_const.add (continuous_const.mul (θ.continuous.sub continuous_const).abs)
  have dist : Continuous (fun z => |l z-p|) := (l.continuous.sub continuous_const).abs
  filter_upwards [(θ.continuous.tendsto x).eventually (isOpen_Ioo.mem_nhds hx),
    move.continuousAt.eventually_lt dist.continuousAt far] with z hz gap
  have sub : Icc (min c (θ z)) (max c (θ z)) ⊆ Icc s r :=
    Icc_subset_Icc (le_min hc.1.le hz.1.le) (max_le hc.2.le hz.2.le)
  let η := |l z-p| - (d+ν*|θ z-c|)
  have pos : 0 < η := sub_pos.mpr gap
  refine propagate_band ax aux.zeroOrder aux.chart.normal geo.speed geo.nonneg geo.span
    hu.smooth hv.smooth hu.per hv.per (hc.1.trans hc.2) (Ioo_subset_Icc_self hc) z
    (Ioo_subset_Icc_self hz) pos (fun w hw _ => hu.phys w (sub hw))
    (fun w hw _ => hv.phys w (sub hw)) ?_
  intro w hw near
  apply same w hw
  have tri := abs_sub_le (l z) (l w) p
  rw [abs_sub_comm (l z) (l w)] at tri
  unfold η at near
  linarith only [near,tri]

theorem Geometry.cover (geo : Geometry ax aux b A ν)
    (hu : Tube ax aux s r U) (hv : Tube ax aux s r V) (hs : s < r)
    {x : D} (hx : θ x ∈ Ioo s r) :
    ∀ᶠ z in 𝓝 x, ∃ p : ConeDomain κ n U V, p.contains z ∧
      ∀ i ∈ Icc p.lo p.up, ∃ q Δ, p.o p.a + p.L i = ax.cylinder s q + Δ ∧
        Function.Periodic U Δ ∧ Function.Periodic V Δ := by
  filter_upwards [(θ.continuous.tendsto x).eventually (isOpen_Ioo.mem_nhds hx)] with z hz
  obtain ⟨p,here,base⟩ := forward_domain ax aux.zeroOrder aux.chart.normal geo.speed geo.nonneg
    geo.span hu.per hv.per hs z (Ioo_subset_Icc_self hz) 1 one_pos
    (fun w hw _ => hu.phys w hw) (fun w hw _ => hv.phys w hw)
  refine ⟨p,here,?_⟩
  intro i hi
  have pair := ax.cylinder_pair geo.span hu.per hv.per (p.o p.a + p.L i)
  rwa [(base i hi).1] at pair

end Cusp.Reg
