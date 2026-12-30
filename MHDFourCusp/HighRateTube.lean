import MHDFourCusp.HighRateBarrier
import MHDFourCusp.HighRestriction

/-!
# A temporary tube on each prefix with weak compression

The trace estimate does not depend on the three range constants of
the tube. Hence, on a fixed regular strip we may take these constants
from compactness, even if they depend on the strip. Once the lower
compression bound holds, monotonicity gives J ≤ 1 from the initial
face alone.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event vec)
open MHD.PressureWord.Top (dJ Tube)
open scoped ContDiff

variable {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {c : ℝ}

theorem rate_identity {p : Point} (h : Smooth f p) :
    dJ f p .t = jet [none] f.J p := by
  rw [dJ,PressureEnergy.partial_eq (h.valid.J_D 0).diff]
  rfl

theorem upper_of_falls (h : Strip B f v) (hc : 0 < c)
    (hu : ∀ z ∈ Icc B.lo B.hi, f.J (event B.start z) ≤ 1)
    (hf : B.On (fun x => c ≤ -dJ f x .t)) :
    B.On (fun x => f.J x ≤ 1) := by
  intro t ht z hz
  rcases ht.1.eq_or_lt with he | he
  · rw [← he]
    exact hu z hz
  have hd (s) (hs : s ∈ Icc B.start t) :
      HasDerivAt (fun r => f.J (event r z)) (dJ f (event s z) .t) s := by
    have hv : HasDerivAt (fun r => event r z) (vec .t) s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
    have hp := ((h.smooth s ⟨hs.1,hs.2.trans ht.2⟩ z hz).valid.J_D 0).diff
    rw [dJ,PressureEnergy.partial_eq hp]
    exact hp.hasFDerivAt.comp_hasDerivAt s hv
  obtain ⟨s,hs,heq⟩ := exists_hasDerivAt_eq_slope _ _ he
    (HasDerivAt.continuousOn hd) (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have h₁ := hf s ⟨hs.1.le,hs.2.le.trans ht.2⟩ z hz
  have h₂ := (div_le_iff₀ (sub_pos.mpr he)).mp (heq.symm.le.trans (le_neg.mp h₁))
  have h₃ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sub_nonneg.mpr he.le)
  exact (sub_nonpos.mp (h₂.trans h₃)).trans (hu z hz)

theorem tube_of_band (h : Strip B f v) (hc : 0 < c)
    (hu : ∀ z ∈ Icc B.lo B.hi, f.J (event B.start z) ≤ 1)
    (hf : B.On (fun x => -dJ f x .t ∈ band c)) :
    ∃ κ E D : ℝ, Tube B f v rest κ E D c := by
  obtain ⟨κ,_,hk⟩ := bounded (B := B) (f := fun x => f.args x - (rest,0)) (by
    intro s hs z hz
    have hh := (h.smooth s hs z hz).packed.continuousAt
    exact (hh.fst.prodMk_nhds hh.snd.fst.snd).sub continuousAt_const)
  obtain ⟨E,_,hE⟩ := bounded (B := B) (f := state f)
    (fun s hs z hz => (h.smooth s hs z hz).packed.continuousAt)
  obtain ⟨D,_,hD⟩ := bounded (B := B) (f := PressureWord.gradient (state f))
    (fun s hs z hz => (gradient_smooth (h.smooth s hs z hz).packed).continuousAt)
  have hl : B.On (fun x => c ≤ -dJ f x .t) := fun s hs z hz => (hf s hs z hz).1
  exact ⟨κ,E,D,h,hc,fun s hs z hz => by simpa only [dist_eq_norm] using hk s hs z hz,
    hE,fun s hs z hz j => (norm_le_pi_norm _ j).trans (hD s hs z hz),
    upper_of_falls h hc hu hl,hl,fun s hs z hz => (hf s hs z hz).2⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
