import MHDFourCusp.PressureTraceTaylorBounds

/-!
# The physical trace from a nonnegative spacing with a quadratic zero

The spacing decreases to its zero from the left and increases to
the right. The position is therefore strictly increasing through the
critical label. Inverting this one position map gives the physical
field on both sides of the critical point.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Set Filter Topology

variable {a : ℝ} {I : Set ℝ} {X J J₁ J₂ J₃ : ℝ → ℝ}

theorem stationary (hI : I ∈ 𝓝 a) (hJ : ∀ r ∈ I, HasDerivAt J (J₁ r) r)
    (hz : J a = 0) (hn : ∀ r ∈ I, 0 ≤ J r) : J₁ a = 0 := by
  have hm : IsLocalMin J a := by
    filter_upwards [hI] with x hx
    exact hz.trans_le (hn x hx)
  exact hm.hasDerivAt_eq_zero (hJ a (mem_of_mem_nhds hI))

theorem increasing (hI : I ∈ 𝓝 a)
    (hX : ∀ r ∈ I, HasDerivAt X (J r) r)
    (hJ : ∀ r ∈ I, HasDerivAt J (J₁ r) r)
    (h₁ : ∀ r ∈ I, HasDerivAt J₁ (J₂ r) r)
    (hz : J a = 0) (hs : J₁ a = 0) (hpos : ∀ᶠ x in 𝓝 a, 0 < J₂ x) :
    ∃ V ∈ 𝓝 a, V ⊆ I ∧ StrictMonoOn X V := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hI hpos)
  rw [Real.closedBall_eq_Icc] at hb
  have hi : Icc (a-r) (a+r) ⊆ I := fun _ hx => (hb hx).1
  have hd (x) (hx : x ∈ Icc (a-r) (a+r)) := h₁ x (hi hx)
  have hm : StrictMonoOn J₁ (Icc (a-r) (a+r)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact (hb hx').2
  have hl := (sub_lt_self a hr).le
  have hu := (lt_add_of_pos_right a hr).le
  have ha : a ∈ Icc (a-r) (a+r) := ⟨hl,hu⟩
  have hs₁ : Icc (a-r) a ⊆ Icc (a-r) (a+r) := Icc_subset_Icc le_rfl hu
  have hs₂ : Icc a (a+r) ⊆ Icc (a-r) (a+r) := Icc_subset_Icc hl le_rfl
  have hc : ContinuousOn J (Icc (a-r) (a+r)) :=
    fun x hx => (hJ x (hi hx)).continuousAt.continuousWithinAt
  have hleft : StrictAntiOn J (Icc (a-r) a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono hs₁)
    rw [interior_Icc]
    intro x hx
    have hx' := hs₁ (Ioo_subset_Icc_self hx)
    rw [(hJ x (hi hx')).deriv]
    exact (hm hx' ha hx.2).trans_eq hs
  have hright : StrictMonoOn J (Icc a (a+r)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono hs₂)
    rw [interior_Icc]
    intro x hx
    have hx' := hs₂ (Ioo_subset_Icc_self hx)
    rw [(hJ x (hi hx')).deriv]
    exact hs ▸ hm ha hx' hx.1
  have hxc : ContinuousOn X (Icc (a-r) (a+r)) :=
    fun x hx => (hX x (hi hx)).continuousAt.continuousWithinAt
  refine ⟨Icc (a-r) (a+r),Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr),hi,?_⟩
  rw [← Icc_union_Icc_eq_Icc hl hu]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc hl) (isLeast_Icc hu)
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hxc.mono hs₁)
    rw [interior_Icc]
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(hX x (hi (hs₁ hx'))).deriv]
    exact hz ▸ hleft hx' (right_mem_Icc.mpr hl) hx.2
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hxc.mono hs₂)
    rw [interior_Icc]
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(hX x (hi (hs₂ hx'))).deriv]
    exact hz ▸ hright (left_mem_Icc.mpr hu) hx' hx.1

/-- A local two-sided cube-root expansion from the terminal jets alone.
The field U agrees with the state at the critical point as well. -/
theorem trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z Z₁ Z₂ : ℝ → E} (hI : I ∈ 𝓝 a)
    (hX : ∀ r ∈ I, HasDerivAt X (J r) r)
    (hJ : ∀ r ∈ I, HasDerivAt J (J₁ r) r)
    (h₁ : ∀ r ∈ I, HasDerivAt J₁ (J₂ r) r)
    (h₂ : ∀ r ∈ I, HasDerivAt J₂ (J₃ r) r)
    (hc : ContinuousOn J₃ I) (hz : J a = 0) (hn : ∀ r ∈ I, 0 ≤ J r) (hp : 0 < J₂ a)
    (hZ : ∀ r ∈ I, HasDerivAt Z (Z₁ r) r)
    (hd : ∀ r ∈ I, HasDerivAt Z₁ (Z₂ r) r) (he : ContinuousOn Z₂ I) :
    ∃ V ∈ 𝓝 a, V ⊆ I ∧ StrictMonoOn X V ∧
      ∃ U : ℝ → E, (∀ b ∈ V, U (X b) = Z b) ∧
        ∃ K > (0:ℝ), ∀ᶠ x in 𝓝[≠] (X a),
          CubeTrace.Expansion V X U a (J₂ a / 6) K (Z a) (Z₁ a) x := by
  have hs := stationary hI hJ hz hn
  have hpos := (h₂ _ (mem_of_mem_nhds hI)).continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨V,hV,hi,hm⟩ := increasing hI hX hJ h₁ hz hs hpos
  obtain ⟨M,hM,hp'⟩ := position hI hX hJ h₁ h₂ hc hz hs
  obtain ⟨L,hL,hq⟩ := state_remainder hI hZ hd he
  let U : ℝ → E := Z ∘ Function.invFunOn X V
  have hu (b) (hb : b ∈ V) : U (X b) = Z b :=
    congrArg Z (hm.injOn.leftInvOn_invFunOn hb)
  have hx : ContinuousOn X V := fun b hb =>
    (hX b (hi hb)).continuousAt.continuousWithinAt
  refine ⟨V,hV,hi,hm,U,hu,CubeTrace.of_quadratic hV hx hm
    (div_pos hp (by norm_num)) hM hp' hL ?_⟩
  refine Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [hV,hq] with b hb he'
  rwa [hu b hb]

end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
