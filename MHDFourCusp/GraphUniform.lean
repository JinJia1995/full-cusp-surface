import MHDFourCusp.GraphProfileSlice

/-!
# Uniform restart from physical trace estimates

The input consists of a fixed compact set of physical states, a common
support radius, six derivatives of the trace and six derivatives of the
slope. A second, open state set controls the range of the restarted
solution. The resulting time width is independent of the graph height.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.GraphRestart
open PlaneBlock PlaneEquations Set
open scoped ContDiff
noncomputable section

theorem safe_speed {u : State} (hu : u ∈ safe) (i : Family) : |eigenvalue i u| < 2 := by
  have h := ConeSpeed.symbol_bound 0 hu.1.1 (column i u)
  have hpos := metric_pos hu.1.1 _ (column_ne i hu.1.1)
  change |metric u (longitudinal u (column i u)) (column i u)| ≤ _ at h
  rw [column_eigen i hu.1,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    abs_mul,abs_of_pos hpos] at h
  exact (le_of_mul_le_mul_right h hpos).trans_lt (hu.2.trans (by norm_num))

def tube (W : Set State) := domain ∩ decode ⁻¹' W

def box (K : Set State) := (fun q : State × ℝ => encode q.1 q.2) ''
  ((K ∩ {u : State | u (v 2) = 0}) ×ˢ Icc (-(1/2:ℝ)) (1/2))

variable {W K : Set State}

theorem tube_open (ho : IsOpen W) : IsOpen (tube W) :=
  domain_open.inter (ho.preimage decode.continuous)

theorem box_compact (hk : IsCompact K) : IsCompact (box K) := by
  have closed : IsClosed {u : State | u (v 2) = 0} :=
    isClosed_eq (coord (v 2)).continuous continuous_const
  exact ((hk.inter_right closed).prod isCompact_Icc).image
    ((decode.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const))

theorem box_sub (hk : K ⊆ W) (hw : W ⊆ safe) : box K ⊆ tube W := by
  rintro _ ⟨⟨u,h⟩,⟨⟨hu,hz⟩,hh⟩,rfl⟩
  change u (v 2) = 0 at hz
  have hd : decode u = u := by rw [decode_eq,hz,zero_smul,sub_zero]
  have hl : |h| ≤ 1/2 := abs_le.mpr hh
  change encode u h ∈ tube W
  simp only [tube,domain,mem_inter_iff,mem_preimage,mem_setOf_eq,decode_encode,hd,encode_slot]
  exact ⟨⟨hw (hk hu),by linarith⟩,hk hu⟩

theorem Solution.physical_range {R : ℝ → ℝ} {u : ℝ → State} {b r : ℝ} {U : Field}
    (h : Solution (tube W) R u b r U) {z : Point} (hz : |z.1 - R z.2| < r) :
    U z ∈ W := by
  have hm : decode (encode (U z) (deriv R z.2)) ∈ W := (h.range z hz).2
  rwa [decode_encode,decode_plane (h.physical z hz).plane.self_of_nhds] at hm

/-- A common lifespan for all admissible traces. Each output solves the
physical coplanar equations on the full two-sided strip. -/
theorem uniform_physical (ho : IsOpen W) (hw : W ⊆ safe)
    (hc : IsCompact K) (hk : K ⊆ W) (D M L : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (R : ℝ → ℝ) (u : ℝ → State) (b : ℝ),
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ u → (∀ x, Plane b (u x)) →
      (∀ x, u x ∈ K) → (∀ x, |deriv R x| ≤ 1/2) →
      (∀ x, D ≤ |x| → u x = rest) → (∀ x, D ≤ |x| → deriv R x = 0) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, ‖iteratedDeriv k u x‖ ≤ M) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, |iteratedDeriv (k+1) R x| ≤ L) →
      ∃ U, Solution (tube W) R u b r U := by
  obtain ⟨B,hB,energy⟩ := GraphSlice.uniform_graph D M L (box K)
  obtain ⟨r,hr,solve⟩ := uniform (tube_open ho) (inter_subset_left)
    (box_compact hc) (box_sub hk hw) (f := fun _ => rest) contDiff_const
    ⟨0,fun _ _ _ => rfl⟩ hB
  refine ⟨r,hr,?_⟩
  intro R u b hR hu pl range slope tail flat hM hL
  have hb (x : ℝ) : profile R u x ∈ box K :=
    ⟨(u x,deriv R x),⟨⟨range x,(pl x).2.2.1⟩,abs_le.mp (slope x)⟩,rfl⟩
  exact solve R u b hR hu pl (energy R u hR hu tail flat hb hM hL)

end
end MHDFourCusp.MHD.GraphRestart

