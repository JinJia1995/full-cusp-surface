import MHDFourCusp.GeneralCanonical

/-!
# A limiting graph for a strictly advancing family

A small common tilt of the whole roof makes each preceding graph
strictly interior, even away from the moving bump. The supremum is
taken over actual solutions, and all interior events below the
limiting roof are covered.
-/

set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Regional (Paths)
open PlaneFlow (Below)
open scoped ContDiff

variable {F : ℝ → ℝ → ℝ} {D H M b ε s r : ℝ} {φ : ℝ → State}

theorem step_after (path : Paths F D H M) (hM : 0 < M)
    (hs : s ∈ Ico (0:ℝ) 1) (hr : 0 < r)
    (h : ∃ U, Patch b φ ε (fun x => F s x + r) U) :
    ∃ t ∈ Icc (0:ℝ) 1, s < t ∧ Reached b φ ε (F t) := by
  obtain ⟨U,hU⟩ := h
  let t := min (s+r/2/M) 1
  have ht : s < t := lt_min (lt_add_of_pos_right s (by positivity)) hs.2
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans ht.le,min_le_right _ _⟩
  refine ⟨t,ht',ht,_,U,hU,?_⟩
  intro x
  have h₁ := path.growth s (Ico_subset_Icc_self hs) t ht' ht.le x
  have h₂ : M*(t-s) ≤ r/2 :=
    (le_div_iff₀' hM).mp (sub_le_iff_le_add'.mpr (min_le_left _ _))
  exact sub_lt_iff_lt_add'.mp (h₁.trans_lt (h₂.trans_lt (half_lt_self hr)))

theorem limiting_graph (path : Paths F D H M) (hM : 0 < M)
    (start : ∃ t ∈ Icc (0:ℝ) 1, s < t ∧ Reached b φ ε (F t)) :
    ∃ u ∈ Ioc s 1,
      (∀ z, Below (F u) z → covered b φ ε z) ∧
      (∀ r > (0:ℝ), (∃ U, Patch b φ ε (fun x => F u x + r) U) → u = 1) := by
  let E := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ Reached b φ ε (F t)}
  obtain ⟨t,ht,hst,hreach⟩ := start
  have ht' : t ∈ E := ⟨ht,hreach⟩
  have hne : E.Nonempty := ⟨t,ht'⟩
  have up (v) (hv : v ∈ E) : v ≤ 1 := hv.1.2
  have hbd : BddAbove E := ⟨1,up⟩
  let u := sSup E
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨ht.1.trans (le_csSup hbd ht'),csSup_le hne up⟩
  refine ⟨u,⟨hst.trans_le (le_csSup hbd ht'),hu.2⟩,?_,?_⟩
  · intro z hz
    have hd := div_pos (sub_pos.mpr hz.2) hM
    obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self u hd)
    have hg := path.growth v hv.1 u hu (le_csSup hbd hv) z.2
    have hw := (lt_div_iff₀' hM).mp (sub_lt_comm.mp hv')
    obtain ⟨T,U,hU,above⟩ := hv.2
    refine ⟨T,U,hU,hz.1,lt_trans ?_ (above _)⟩
    linarith only [hg,hw]
  · intro r hr h
    refine hu.2.eq_or_lt.resolve_right fun hlt => ?_
    obtain ⟨v,hv,hv',reach⟩ := step_after path hM ⟨hu.1,hlt⟩ hr h
    exact (not_le.mpr hv') (le_csSup hbd (show v ∈ E from ⟨hv,reach⟩))

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.limiting_graph
