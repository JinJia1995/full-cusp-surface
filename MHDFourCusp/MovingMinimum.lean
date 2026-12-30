import MHDFourCusp.MinimumRate

/-!
# The pressure minimum of the actual plane solution

As the terminal time is approached every minimizing label tends to
zero. The leading coefficient of the minimum is consequently the
negative time derivative at the terminal center. No selection of a
smooth minimizing curve is required.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open scoped ContDiff

variable {ε η D r R ρ L H s y : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {d : Development (planeProblem ε)}
  {w : Reference ε η R U τ a x i} {m : ℝ → ℝ}

def Center (w : Reference ε η R U τ a x i) (ρ : ℝ) (m : ℝ → ℝ) :=
  ∀ s ∈ Ioc ((timingData i).time ε-η) (τ i), Tube.Minimizes (fiber w.J s) ρ (m s)

namespace PhysicalTube
variable (g : PhysicalTube ε η R ρ L H U τ a x d i w)
include g

theorem center_exists : ∃ m, Center w ρ m := by
  classical
  let I := Ioc ((timingData i).time ε-η) (τ i)
  let m : ℝ → ℝ := fun s => if h : s ∈ I then (g.shape s h).minimum.choose else 0
  refine ⟨m,fun s hs => ?_⟩
  rw [show m s = _ from dif_pos (show s ∈ I from hs)]
  exact (g.shape s hs).minimum.choose_spec

theorem last_shape (hy : y ∈ Tube.Labels ρ) :
    lower i * y^2 ≤ w.J (τ i,y) ∧ w.J (τ i,y) ≤ upper i * y^2 := by
  have he := (g.shape _ (right_mem_Ioc.mpr w.ch.start)).bounds y hy
  simpa only [fiber,w.ray_terminal,sub_self,sub_zero,mul_zero,zero_add] using he

theorem last_unique (hy : y ∈ Tube.Labels ρ) : w.J (τ i,y) = 0 ↔ y = 0 := by
  constructor
  · intro hz
    have h := (g.last_shape hy).1.trans_eq hz
    by_contra he
    exact not_le_of_gt (mul_pos (lower_pos i) (sq_pos_of_ne_zero he)) h
  · rintro rfl
    exact w.critical.1

theorem center_last (hm : Center w ρ m) : m (τ i) = 0 := by
  have h := hm _ (right_mem_Ioc.mpr w.ch.start)
  have he : (0:ℝ) ∈ Tube.Labels ρ := ⟨neg_nonpos.mpr g.size.1.le,g.size.1.le⟩
  apply (g.last_unique h.1).mp
  exact le_antisymm ((h.2 0 he).trans_eq w.critical.1)
    ((mul_nonneg (lower_pos i).le (sq_nonneg _)).trans (g.last_shape h.1).1)

theorem center_limit (hm : Center w ρ m) : Tendsto m (𝓝[<] (τ i)) (𝓝 0) := by
  have hv := (w.ray_equation (right_mem_Ioc.mpr w.ch.start)).continuousWithinAt
  have hr : Tendsto w.ray (𝓝[<] (τ i)) (𝓝 0) := by
    rw [← w.ray_terminal]
    exact (hv.mono_of_mem_nhdsWithin (mem_of_superset
      (Ioo_mem_nhdsLT w.ch.start) Ioo_subset_Ioc_self)).tendsto
  have ht : Tendsto (fun s => s) (𝓝[<] (τ i)) (𝓝 (τ i)) := nhdsWithin_le_nhds
  have he : Tendsto (fun s => Real.sqrt (upper i/lower i * (ε*(τ i-s)))) (𝓝[<] (τ i)) (𝓝 0) := by
    simpa only [sub_self,mul_zero,Real.sqrt_zero] using
      (((ht.const_sub (τ i)).const_mul ε).const_mul (upper i/lower i)).sqrt
  have h₀ : Tendsto (fun s => m s - w.ray s) (𝓝[<] (τ i)) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
    filter_upwards [Ioo_mem_nhdsLT w.ch.start] with s hs
    have hu := Ioo_subset_Ioc_self hs
    exact Real.le_sqrt_of_sq_le (by rw [Function.comp_apply,sq_abs]; exact (g.shape _ hu).shift (hm _ hu))
  simpa only [sub_add_cancel,zero_add] using h₀.add hr

theorem center_path (hm : Center w ρ m) :
    Tendsto (fun s => (s,m s)) (𝓝[<] (τ i))
      (𝓝[outgoing (Ioc ((timingData i).time ε-η) (τ i)) R] (τ i,0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(show Tendsto id (𝓝[<] (τ i)) (𝓝 (τ i)) from
    nhdsWithin_le_nhds).prodMk_nhds (g.center_limit hm),?_⟩
  filter_upwards [Ioo_mem_nhdsLT w.ch.start] with s hs
  exact in_window (Ioo_subset_Ioc_self hs) g.size.2 (hm _ (Ioo_subset_Ioc_self hs)).1

theorem minimum_rate (hm : Center w ρ m) :
    Tendsto (fun s => w.J (s,m s)/(τ i-s)) (𝓝[<] (τ i))
      (𝓝 (-(w.ch.position 1 1 (τ i,a i)/w.μ (τ i,a i)))) := by
  have he := Tube.minimum_rate w.smooth_J w.ch.start g.size.1 g.size.2 w.critical.1
    (fun y hy => (mul_nonneg (lower_pos i).le (sq_nonneg y)).trans (g.last_shape hy).1)
    (m := m) (eventually_of_mem (Ioo_mem_nhdsLT w.ch.start)
      fun _ hs => hm _ (Ioo_subset_Ioc_self hs)) (g.center_limit hm)
  have hd := (Tube.vertical w.smooth_J (right_mem_Ioc.mpr w.ch.start)
    (abs_lt.mpr w.center.2)).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE w.ch.start)
  have hg := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Iic (τ i) _ (mem_Iic.mpr le_rfl))
    hd w.compression.1
  rwa [hg] at he

theorem center_position (hm : Center w ρ m) :
    Tendsto (fun s => w.Φ (s,m s)) (𝓝[<] (τ i)) (𝓝 (x i)) := by
  have he := (w.smooth_Φ.continuousOn _ w.center).tendsto.comp (g.center_path hm)
  rwa [w.at_contact.1] at he

theorem center_state (hm : Center w ρ m) :
    Tendsto (fun s => w.Z (s,m s)) (𝓝[<] (τ i)) (𝓝 (w.ch.state (τ i,a i))) := by
  have he := (w.smooth_Z.continuousOn _ w.center).tendsto.comp (g.center_path hm)
  rwa [w.at_contact.2] at he

end PhysicalTube
end MHDFourCusp.Terminal
end
