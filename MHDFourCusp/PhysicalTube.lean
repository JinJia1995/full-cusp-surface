import MHDFourCusp.PhysicalGradient

/-!
# Uniform physical tubes on the four incoming sheets

The center of the tube is a minimizing pressure label on each slice.
The estimate applies to every such label. The radius, the constants
in the gradient estimate and the pressure interval are fixed before
the solution is chosen.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open scoped ContDiff

variable {ε η D r R B ρ s m L H : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {K : Set State} {d : Development (planeProblem ε)}

def scale (ε t s X z : ℝ) := ε*(t-s)+|z-X|^((2:ℝ)/3)

def Profile (d : Development (planeProblem ε)) (t s X ρ L H : ℝ) :=
  ∀ z, |z-X| < ρ → ∀ y, event s z y ∈ d.dom ∧
    L*ε / scale ε t s X z ≤ ‖gradient d s z y‖ ∧
    ‖gradient d s z y‖ ≤ H*ε / scale ε t s X z

def Scaling (i : Family) (B L H : ℝ) :=
  ∀ {r h u m a : ℝ} {J X : ℝ → ℝ},
    Tube.Slice J r (lower i) (upper i) h u → 0 < h → Tube.Minimizes J r m →
    (∀ a ∈ Tube.Labels r, HasDerivAt X (J a) a) → a ∈ Tube.Labels r →
    ∀ V : ℝ, 0 ≤ V → |Pressure.slope i| ≤ J a * V → J a * V ≤ vectorCost B →
    L ≤ (h+|X a-X m|^((2:ℝ)/3))*V ∧ (h+|X a-X m|^((2:ℝ)/3))*V ≤ H

theorem scaling (i : Family) (hB : 0 < B) : ∃ L H, 0 < L ∧ 0 < H ∧ Scaling i B L H :=
  Tube.physical_scale (lower_pos i) (upper_pos i) (abs_pos.mpr (slope_ne _)) (vectorCost_pos hB)

theorem in_window {l t : ℝ} (hs : s ∈ Ioc l t) (hR : ρ < R/4)
    (hm : m ∈ Tube.Labels ρ) : (s,m) ∈ outgoing (Ioc l t) R :=
  ⟨hs,abs_lt.mp ((abs_le.mpr hm).trans_lt hR)⟩

theorem scaling_at_time (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (hd : PlaneConclusion ε η D r C T U τ a x d)
    (w : Reference ε η R U τ a x i) (hsc : Scaling i B L H) (hR : ρ < R/4)
    (hs : s ∈ Ioo ((timingData i).time ε-η) (τ i))
    (g : Tube.Slice (fiber w.J s) ρ (lower i) (upper i) (ε*(τ i-s)) (w.ray s))
    (hsmall : upper i/lower i * (ε*(τ i-s)) ≤ (ρ/4)^2)
    (hm : Tube.Minimizes (fiber w.J s) ρ m) :
    Profile d (τ i) s (w.Φ (s,m)) (Tube.radius (lower i) ρ) L H := by
  have ht := mul_pos c.pos (sub_pos.mpr hs.2)
  have hx (a) (ha : a ∈ Tube.Labels ρ) : HasDerivAt (fiber w.Φ s) (fiber w.J s a) a :=
    w.spacing (in_window (Ioo_subset_Ioc_self hs) hR ha)
  intro z hz y
  obtain ⟨a',ha,he,_⟩ := g.root ht hm hsmall hx hz
  have ha' := Ioo_subset_Icc_self ha
  have hv := in_window (Ioo_subset_Ioc_self hs) hR ha'
  have eq : w.Φ (s,a') = z := he
  subst z
  have hg := gradient_bounds h c hd.greatest w hv hs.2 y
  obtain ⟨h₁,h₂⟩ := hsc g ht hm hx ha' _ (div_nonneg (norm_nonneg _) c.pos.le) hg.1 hg.2
  let p := scale ε (τ i) s (w.Φ (s,m)) (w.Φ (s,a'))
  have hp : 0 < p := add_pos_of_pos_of_nonneg ht (Real.rpow_nonneg (abs_nonneg _) _)
  have h₃ : L ≤ p * (‖gradient d s (w.Φ (s,a')) y‖ / ε) := h₁
  have h₄ : p * (‖gradient d s (w.Φ (s,a')) y‖ / ε) ≤ H := h₂
  rw [←mul_div_assoc,le_div_iff₀ c.pos,mul_comm p] at h₃
  rw [←mul_div_assoc,div_le_iff₀ c.pos,mul_comm p] at h₄
  exact ⟨(incoming_physical h hd w hv hs.2 y).1,(div_le_iff₀ hp).mpr h₃,(le_div_iff₀ hp).mpr h₄⟩

theorem ray_small (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i))
    (he : B*ε^3*(2*η) ≤ ρ/4*|denom i ε|) : |w.ray s| ≤ ρ/4 := by
  have hv := (vertical_pressure h c w.P hs 0 (by decide)).trans he
  rw [w.P.state w.ch (show (s,a i) ∈ closed _ _ _ from ⟨hs,middle _⟩),
    w.P.state w.ch (show (τ i,a i) ∈ closed _ _ _ from
      ⟨right_mem_Ioc.mpr w.ch.start,middle _⟩)] at hv
  exact (abs_div _ _).le.trans ((div_le_iff₀ (abs_pos.mpr (denom_ne i c.pos))).mpr hv)

structure PhysicalTube (ε η R ρ L H : ℝ) (U : Field) (τ a x : Family → ℝ)
    (d : Development (planeProblem ε)) (i : Family) (w : Reference ε η R U τ a x i) : Prop where
  size : ρ ∈ Ioo (0:ℝ) (R/4)
  shape : ∀ s ∈ Ioc ((timingData i).time ε-η) (τ i),
    Tube.Slice (fiber w.J s) ρ (lower i) (upper i) (ε*(τ i-s)) (w.ray s)
  interior : ∀ s ∈ Ioc ((timingData i).time ε-η) (τ i),
    ∀ m, Tube.Minimizes (fiber w.J s) ρ m → |m| ≤ ρ/2
  gradient : ∀ s ∈ Ioo ((timingData i).time ε-η) (τ i),
    ∀ m, Tube.Minimizes (fiber w.J s) ρ m →
      Profile d (τ i) s (w.Φ (s,m)) (Tube.radius (lower i) ρ) L H

theorem uniform_tube (η : ℝ) (C : Family → ℝ) (hr : 0 < r) (hR : 0 < R) :
    ∃ (ρ : ℝ) (L H : Family → ℝ), ρ ∈ Ioo (0:ℝ) (R/4) ∧ (∀ i, 0 < L i ∧ 0 < H i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D T U τ a x d}, Ready ε η D r C T U τ a x →
      PlaneConclusion ε η D r C T U τ a x d →
      ∀ i (w : Reference ε η R U τ a x i), PhysicalTube ε η R ρ (L i) (H i) U τ a x d i w := by
  obtain ⟨K,B,hc⟩ := controlled
  obtain ⟨_,c₀⟩ := hc.exists
  choose L H hl hh sc using fun i => scaling i c₀.cost
  let ρ := min R r / 8
  have hρ : 0 < ρ := div_pos (lt_min hR hr) (by norm_num)
  have hs : ρ < R/4 := by unfold ρ; linarith only [min_le_left R r,hR]
  have he : ∀ᶠ ε in 𝓝 (0:ℝ), 3*ρ+PlaneEndpoint.budget C * ε < r := by
    apply (show Continuous (fun ε => 3*ρ+PlaneEndpoint.budget C*ε) by fun_prop).continuousAt.eventually_lt
      continuousAt_const
    unfold ρ
    linarith only [min_le_right R r,hr]
  have hd : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, upper i/lower i * (ε*(2*η)) < (ρ/4)^2 := by
    refine eventually_all.mpr fun i => ?_
    apply (show Continuous (fun ε : ℝ => upper i/lower i * (ε*(2*η))) by fun_prop).continuousAt.eventually_lt
      continuousAt_const
    simpa using (show 0 < (ρ/4)^2 by positivity)
  refine ⟨ρ,L,H,⟨hρ,hs⟩,fun i => ⟨hl i,hh i⟩,?_⟩
  filter_upwards [hc,window_drift B η (show 0 < 2*ρ by positivity),
    eventually_nhdsWithin_of_eventually_nhds he,eventually_nhdsWithin_of_eventually_nhds hd]
    with ε c drift hsmall hb D T U τ a x d h hg i w
  have h₀ := drift i
  rw [show 2*ρ/8 = ρ/4 by ring] at h₀
  have h₁ (s) (ht : s ∈ Ioc ((timingData i).time ε-η) (τ i)) :=
    window_shape h w hρ hs hsmall.le ht (ray_small h c w ht h₀)
  have h₂ (s) (ht : s ∈ Ioc ((timingData i).time ε-η) (τ i)) :
      upper i/lower i * (ε*(τ i-s)) ≤ (ρ/4)^2 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := (h.formation.hit i).trace
    apply le_trans _ (hb i).le
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [hit.early,ht.1]) c.pos.le)
      (div_pos (upper_pos i) (lower_pos i)).le
  exact ⟨⟨hρ,hs⟩,h₁,fun s ht _ hm => (h₁ _ ht).middle hm (h₂ _ ht),
    fun s ht _ hm => scaling_at_time h c hg w (sc i) hs ht (Ioo_subset_Ioc_self ht |> h₁ _)
      (h₂ _ (Ioo_subset_Ioc_self ht)) hm⟩

end MHDFourCusp.Terminal
end
