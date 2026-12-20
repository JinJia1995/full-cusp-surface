import FullCuspJetCalc
import FullCuspLift

/-!
# First transverse derivatives and the flat reference

An angular derivative at fixed physical time changes the native time.
The extra term is the native time derivative multiplied by the angular
derivative of the delay. On the flat cut every such delay vanishes.
The plane background also has zero angular derivatives at every order.
-/

namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent JetCalc
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

section PlaneDerivatives

theorem mixed_zero_of_letter {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {v : Space 2 → Z} (hv : ContDiff ℝ ∞ v) {j : Cartesian.Index 2}
    (hz : directional e j v = 0)
    {α : List (Cartesian.Index 2)} (hj : j ∈ α) : mixed e α v = 0 := by
  induction α with
  | nil => simp at hj
  | cons k α ih =>
    rw [mixed_cons]
    rcases List.mem_cons.mp hj with eq | tail
    · rw [← eq,hz,Reg.mixed_zero]
    · rw [← Reg.commute_dir e α k hv,ih tail]
      funext x
      simp [directional]

theorem plane_angular_zero (g : Setup A D B Ω f w x₀ ℓ)
    {α : List (Cartesian.Index 2)} (trans : ∃ j : Fin 2, some j.succ ∈ α) :
    mixed e α (background g.ref (time 2) (Cartesian.longitudinal 2)) = 0 := by
  obtain ⟨j,mem⟩ := trans
  let F := background g.ref (time 2) (Cartesian.longitudinal 2)
  have reg : ContDiff ℝ ∞ F := smooth_background g.wave
  apply mixed_zero_of_letter reg _ mem
  funext x
  have line : HasDerivAt (fun t : ℝ => x + t • e (some j.succ))
      (e (some j.succ)) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (e (n := 2) (some j.succ))).const_add x
  have diff := (reg.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have eq : F ∘ (fun t : ℝ => x + t • e (some j.succ)) = fun _ => F x := by
    funext t
    simp [F,background,StripNorm.join,planeState,planePosition,Cartesian.longitudinal,Cartesian.time,e,
      Pi.single_apply]
  rw [eq] at diff
  exact diff.unique (hasDerivAt_const _ _)

end PlaneDerivatives

namespace Cut
variable (c : Cut b J i) (m : c.graph.Graph)

theorem native_closed (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (y : Plane)
    (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y)) :
    t/(1+i.d y) ∈ Ioc (Plane.T w x₀-τ) c.S := by
  have low := initial_margin (i := i) hτ hT narrow y
  have pos : 0 < 1+i.d y := by linarith [low.1]
  exact ⟨low.2.trans_le (div_le_div_of_nonneg_right ht.1 pos.le),(div_le_iff₀ pos).mpr ht.2⟩

theorem time_box (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (y : Plane)
    (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y)) :
    t ∈ Icc (-(4*Plane.T w x₀)) (4*Plane.T w x₀) := by
  have sm : δ ≤ 1/12 := by apply le_of_mul_le_mul_left _ (hτ.trans hT); linarith
  have size : 1 + i.d y ≤ 2 := by
    have u : |i.d y| ≤ 10*i.κ := (modes_bounds i.slope i.z y).1
    linarith [i.radius,(abs_le.mp u).2]
  have cap : c.H y ≤ c.S*2 := mul_le_mul_of_nonneg_left size c.source.positive.le
  unfold baseTime at ht
  constructor <;> linarith [c.cap_time.2,ht.1,ht.2]

theorem angle_curve {t a : ℝ} {y : Plane} (k : Fin 2)
    (ht : t/(1+i.d y) ∈ Ioo (Plane.T w x₀-τ) c.S)
    (delayDiff : DifferentiableAt ℝ (delay i.d) (t,y,a))
    (diff : DifferentiableAt ℝ (liftJet m []) (t/(1+i.d y),y,a))
    (cols : ∀ j, directional dir j (liftJet m []) (t/(1+i.d y),y,a) =
      liftJet m [j] (t/(1+i.d y),y,a)) :
    HasDerivAt (fun h : ℝ => c.entry m [] t (y + h • (Pi.single k 1 : Plane)) a)
      (c.entry m [some k.succ] t y a +
        directional dir (some k.succ) (delay i.d) (t,y,a) • c.entry m [none] t y a) 0 := by
  let x := (t,y,a)
  let j := some k.succ
  let path := fun h : ℝ => x + h • dir j
  have curve : HasDerivAt path (dir j) 0 := by
    simpa [path] using ((hasDerivAt_id' (0:ℝ)).smul_const (dir j)).const_add x
  have zero : path 0 = x := by simp [path]
  let R := (fderiv ℝ (delay i.d) x).smulRight (dir none)
  have hF : HasFDerivAt (tilted i.d) (ContinuousLinearMap.id ℝ Coord + R) x := by
    rw [tilted_shift]
    exact (hasFDerivAt_id (𝕜 := ℝ) x).add (delayDiff.hasFDerivAt.smul_const _)
  have lift := hF.comp_hasDerivAt_of_eq 0 curve zero.symm
  have path_eq : (tilted i.d ∘ path) 0 = (t/(1+i.d y),y,a) := by rw [Function.comp_apply,zero]; rfl
  have final := diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 lift path_eq.symm
  have agree : (fun h : ℝ => c.entry m [] t (y + h • (Pi.single k 1 : Plane)) a) =ᶠ[𝓝 0]
      liftJet m [] ∘ (tilted i.d ∘ path) := by
    have live : ((tilted i.d ∘ path) 0).1 ∈ Ioo (Plane.T w x₀-τ) c.S := by rwa [path_eq]
    filter_upwards [lift.continuousAt.fst.eventually (isOpen_Ioo.mem_nhds live)] with h hh
    have pos : path h = (t,y + h • (Pi.single k 1 : Plane),a) := by
      simp [path,x,j,dir]
    rw [Function.comp_apply,pos] at hh
    unfold entry
    rw [c.coord_eq _ _ _ (Ioo_subset_Icc_self hh),Function.comp_apply,Function.comp_apply,pos]
    rfl
  apply (final.congr_of_eventuallyEq agree).congr_deriv
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    show R (dir j) = directional dir j (delay i.d) x • dir none from rfl,map_add,map_smul]
  unfold entry
  rw [c.coord_eq _ _ _ (Ioo_subset_Icc_self ht),← cols,← cols]
  rfl

/-- These are the two differential statements for the intrinsic graph
at positive spacing. -/
def NativeFirst : Prop :=
  ∀ t ∈ Ioo (Plane.T w x₀-τ) c.S, ∀ y, ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
    DifferentiableAt ℝ (liftJet m []) (t,y,a) ∧
    ∀ j, directional dir j (liftJet m []) (t,y,a) = liftJet m [j] (t,y,a)

def FirstBound (C : ℝ) : Prop :=
  ∀ y, ∀ t ∈ Ioo (baseTime w x₀ τ) (c.H y), ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
    c.P m 1 t y a ≤ C ∧ ‖c.Q m 1 t y a‖ ≤ C ∧
    ∀ k : Fin 2, ∃ (K : ℝ) (Z : E), |K| ≤ C ∧ ‖Z‖ ≤ C ∧
      HasDerivAt (fun h : ℝ => c.P m 0 t (y + h • (Pi.single k 1 : Plane)) a) K 0 ∧
      HasDerivAt (fun h : ℝ => c.Q m 0 t (y + h • (Pi.single k 1 : Plane)) a) Z 0

end Cut

set_option maxHeartbeats 900000 in
theorem FrameData.first_of_native (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ L > (0:ℝ), ∀ {δ : ℝ} {J : Init E} {i : Parameter δ}
      (c : Cut b J i) (m : c.graph.Graph), 160*Plane.T w x₀ *δ ≤ τ →
      c.NativeFirst m → c.FirstBound m L := by
  obtain ⟨C,hC,entry⟩ := b.entry_bound
  obtain ⟨M,hM,clock⟩ := uniform_delay (4*Plane.T w x₀) g.ref.r
  let B₀ := C + M*C
  have hB₀ : 0 < B₀ := by unfold B₀; positivity
  let π := FullShear.Aug.physical (E := E) (W := W)
  let L := B₀ + ‖π‖ * B₀
  have hL : 0 < L := by unfold L; positivity
  have bound (v : Frame.Q (Fin 2) (V E) × ℝ) (hv : ‖v‖ ≤ B₀) :
      |v.2| ≤ L ∧ ‖π v.1.1‖ ≤ L :=
    ⟨(norm_snd_le v).trans (hv.trans (le_add_of_nonneg_right (by positivity))),
      (π.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        ((norm_fst_le _).trans ((norm_fst_le _).trans hv)) (norm_nonneg _)).trans
        (le_add_of_nonneg_left hB₀.le))⟩
  refine ⟨L,hL,?_⟩
  intro δ J i c m narrow native y t ht a ha
  have step := bound (c.entry m [some 0] t y a) ((entry c m _ (by decide) t y a).trans
    (le_add_of_nonneg_right (mul_nonneg hM.le hC.le)))
  refine ⟨(le_abs_self _).trans step.1,step.2,?_⟩
  intro k
  have sm : δ ≤ 1/12 := by apply le_of_mul_le_mul_left _ (hτ.trans hT); linarith
  have control := clock sm i t y a (c.time_box hτ hT narrow y t (Ioo_subset_Icc_self ht))
    (Ioo_subset_Icc_self ha)
  have hn := c.in_native_time hτ hT narrow y t (Ioo_subset_Ico_self ht)
  obtain ⟨diff,cols⟩ := native _ hn y a ha
  have deriv := c.angle_curve m k hn (control.smooth.differentiableAt (by norm_num)) diff cols
  let l := directional dir (some k.succ) (delay i.d) (t,y,a)
  let v := c.entry m [some k.succ] t y a + l • c.entry m [none] t y a
  have hl : ‖l‖ ≤ M := control.bound [some k.succ] (by simp)
  have hv : ‖v‖ ≤ B₀ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact add_le_add (entry c m _ (by simp) _ _ _)
      (mul_le_mul hl (entry c m _ (by decide) _ _ _) (norm_nonneg _) hM.le)
  exact ⟨v.2,π v.1.1,(bound v hv).1,(bound v hv).2,deriv.snd,
    π.hasFDerivAt.comp_hasDerivAt 0 deriv.fst.fst⟩

end
end Cusp.FullClock
#print axioms Cusp.FullClock.FrameData.first_of_native
#print axioms Cusp.FullClock.plane_angular_zero
