import MHDFourCusp.PressureEmbeddingDrift
import SpacingLimit

/-!
# Compression on every closed prefix

We use the physical minimum of J. To bound its drop from above we
test at a minimizer of the later slice and do not differentiate
a choice of minimizer.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube Cell level μ)
open Hierarchy (direct)
open Sobolev (Embeds path factor)
open scoped ContDiff

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State}
  {r R D c s t A M C L Y : ℝ} {N : ℕ} {β : Word} {z : Space}

theorem squeeze (h : Tube b q cut u r R D c) (ht : t ∈ Icc b.start b.stop)
    (hs : s ∈ Icc b.start t) (x : Cell b) :
    level b q t x + c * (t-s) ≤ level b q s x ∧
    level b q s x ≤ level b q t x + ((1+1/20)*c) * (t-s) := by
  rcases hs.2.eq_or_lt with he|hlt
  · simp [he]
  obtain ⟨J,V,hj,he⟩ := h.toStrip.spacing_extension
  have ha : Formation.Compression J s t c ((1+1/20)*c) := by
    refine ⟨hlt,h.rate,by linarith only [h.rate],?_,?_⟩
    · intro z
      exact (hj.joint.comp (continuous_id.prodMk (continuous_const (y := z)))).continuousOn
    · intro z v hv
      have hv' : v ∈ Ico b.start b.stop := ⟨hs.1.trans hv.1,hv.2.trans_le ht.2⟩
      have hb := Ico_subset_Icc_self hv'
      refine ⟨_,(hj.deriv v hv' z).hasDerivWithinAt,?_,?_⟩
      · rw [(he v hb z).2]
        linarith only [h.falls v hb z z.property]
      · rw [(he v hb z).2]
        exact h.narrow v hb z z.property
  unfold level
  rw [← (he t ht x).1, ← (he s ⟨hs.1,hs.2.trans ht.2⟩ x).1]
  exact Formation.spacing_at ha x

theorem drop (h : Tube b q cut u r R D c) (ht : t ∈ Icc b.start b.stop)
    (hs : s ∈ Icc b.start t) :
    μ b q s - μ b q t ≤ ((1+1/20)*c) * (t-s) := by
  obtain ⟨x,hx⟩ := (h.toStrip.minimum ht).1
  have hl := (h.toStrip.minimum (show s ∈ Icc b.start b.stop from ⟨hs.1,hs.2.trans ht.2⟩)).2
    (show level b q s x ∈ range (level b q s) from ⟨x,rfl⟩)
  rw [← hx, sub_le_iff_le_add,add_comm]
  exact hl.trans (squeeze h ht hs x).2

def radius (c Y h : ℝ) := (2*Y/c) * Real.sqrt (((1+1/20)*c) * h)

theorem holder (e : Embeds b C) (hC : 0 ≤ C) (h : Tube b q cut u r R D c)
    (hn : 16 ≤ N) (hc : ∀ y ∈ Icc b.start t, Sobolev.Collar b q N A y)
    (hm : ∀ y ∈ Icc b.start t, direct b q N y ≤ M)
    (ht : t ∈ Icc b.start b.stop) (hs : s ∈ Icc b.start t)
    (hb : β.length ≤ 13) (hz : z ∈ Icc b.lo b.hi) :
    ‖path q β z t - path q β z s‖ ≤ radius c (factor b C A M) (t-s) :=
  (ShortStrip.restrict h.clock ht).point_holder (Sobolev.factor_nonneg b hC A M)
    ((Sobolev.path_cont h β hz).mono (Icc_subset_Icc_right ht.2))
    (e.path_bound h hn hc hm ht hb hz) hs.1 hs.2 le_rfl (drop h ht hs)

end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
