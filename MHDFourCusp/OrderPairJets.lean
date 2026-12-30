import MHDFourCusp.OrderSchedule

/-!
# Continuity of all profile jets as the leading times vary
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}
variable (l : Layout I a)

theorem Layout.mix_iterated (w : Family → ℝ) (n : ℕ) :
    iteratedDeriv n (l.mix w) = fun x =>
      ∑ i, w i * iteratedDeriv n (l.piece i) x := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    apply HasDerivAt.deriv
    apply HasDerivAt.sum (A := fun i y => w i * iteratedDeriv n (l.piece i) y)
    intro i _
    have h := (contDiff_infty.mp (l.piece_smooth i) (n+1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)
    rw [iteratedDeriv_succ]
    exact (h x).hasDerivAt.const_mul (w i)

theorem Layout.mix_continuous (w : Schedule → Family → ℝ)
    (h : ∀ i, Continuous fun s => w s i) (n : ℕ) :
    Continuous fun z : Schedule × ℝ => iteratedDeriv n (l.mix (w z.1)) z.2 := by
  simp_rw [l.mix_iterated]
  apply continuous_finset_sum
  intro i _
  exact ((h i).comp continuous_fst).mul
    (((contDiff_infty.mp (l.piece_smooth i) n).continuous_iteratedDeriv n le_rfl).comp
      continuous_snd)

theorem Layout.profile_iterated (b : Fixed) (α : Family → ℝ) (n : ℕ) :
    iteratedDeriv n (l.profile b α) = fun x =>
      iteratedDeriv n (l.P b α) x • acoustic 1 0 +
      iteratedDeriv n (l.V b α) x • acoustic 0 1 := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact funext fun _ => acoustic_split _ _
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ,iteratedDeriv_succ]
    funext x
    have h (w : Family → ℝ) :=
      (contDiff_infty.mp (l.mix_smooth w) (n+1)).differentiable_iteratedDeriv n
        (by exact_mod_cast Nat.lt_succ_self n)
    exact (((h _ x).hasDerivAt.smul_const _).add ((h _ x).hasDerivAt.smul_const _)).deriv

def Layout.datumFamily (s : Schedule) := l.profile s.1 (targets s)

theorem Layout.datum_plane (s : Schedule) : PlaneProfile (l.datumFamily s) :=
  l.plane _ _

theorem Layout.jets (n : ℕ) : Continuous (jet l.datum_plane n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : Schedule × ℝ => iteratedDeriv n (l.profile z.1.1 (targets z.1)) z.2
  simp_rw [l.profile_iterated]
  have hp := l.mix_continuous (fun s i => pressure s.1 i (targets s i)) pressure_continuous n
  have hv := l.mix_continuous (fun s i => velocity s.1 i (targets s i)) velocity_continuous n
  exact (hp.smul continuous_const).add (hv.smul continuous_const)

theorem Layout.supported (s : Schedule) (x : ℝ) (hx : 1 < |x|) :
    l.datumFamily s x = 0 := by
  have ho : x ∉ ⋃ i, I i := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (not_le.mpr hx) (abs_le.mpr (Ioo_subset_Icc_self (l.bounded i hi)))
  rw [datumFamily,profile,P,V,(l.mix_off _ ho).eq_of_nhds,(l.mix_off _ ho).eq_of_nhds,
    acoustic_zero]

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.mix_iterated
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.mix_continuous
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.profile_iterated
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.datum_plane
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.jets
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.supported
