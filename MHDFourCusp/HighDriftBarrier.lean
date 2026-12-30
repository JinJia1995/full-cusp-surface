import MHDFourCusp.HighRateBarrier
import MHDFourCusp.PressureTracePrefix

/-!
# Simultaneous control of all low pressure derivatives

At each label take the maximum norm of the tuple of increments
indexed by all words of length at most thirteen. This is a finite
tuple, so its norm is continuous on the whole strip. A first contact
in time can then be taken over the spatial cell alone. All words
satisfy their closed bounds at that time, allowing a joint improvement.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open TerminalTrace (through)

/-- Include the state itself, corresponding to the empty word. -/
def Near (b : Box) (f : PressureRows.Chart) (ε : ℝ) : Prop :=
  ∀ s ∈ Icc b.start b.stop, ∀ z : Top.Cell b, ∀ α : Word, α.length ≤ 13 →
    ‖jet α (state f) (event s z) - jet α (state f) (event b.start z)‖ ≤ 2*ε^5

variable {b : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {ε : ℝ}

private abbrev LowWords := (k : Fin 14) × (Fin k → Index)

private def increments (b : Box) (f : PressureRows.Chart) (s : ℝ) (z : Top.Cell b) :
    LowWords → Q := fun α =>
  jet (List.ofFn α.2) (state f) (event s z) - jet (List.ofFn α.2) (state f) (event b.start z)

private theorem increments_continuous (h : Strip b f v) :
    ContinuousOn (fun w : ℝ × Top.Cell b => ‖increments b f w.1 w.2‖)
      (Icc b.start b.stop ×ˢ univ) := by
  have h₁ : Continuous fun w : ℝ × Top.Cell b => event w.1 w.2 :=
    Box.event_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h₂ : Continuous fun w : ℝ × Top.Cell b => event b.start w.2 :=
    Box.event_cont.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  apply ContinuousOn.norm
  rintro ⟨s,z⟩ ⟨hs,_⟩
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro α
  have hx := (jet_smooth (h.smooth s hs z z.property).packed (List.ofFn α.2)).continuousAt
  have hy := (jet_smooth
    (h.smooth b.start (left_mem_Icc.mpr b.time) z z.property).packed (List.ofFn α.2)).continuousAt
  exact (hx.comp (x := (s,z)) (f := fun w : ℝ × Top.Cell b => event w.1 w.2)
    h₁.continuousAt).sub (hy.comp (x := (s,z))
      (f := fun w : ℝ × Top.Cell b => event b.start w.2) h₂.continuousAt)

/-- A factor of two at the endpoint suffices for the entire closed
prefix. The time of first contact need not have a unique spatial label
or a unique derivative word. -/
theorem near_prefix (h : Strip b f v) (he : 0 < ε)
    (improve : ∀ t, ∀ ht : t ∈ Icc b.start b.stop, Near (through b t ht.1) f ε →
      ∀ z : Top.Cell b, ∀ α : Word, α.length ≤ 13 →
        ‖jet α (state f) (event t z) - jet α (state f) (event b.start z)‖ ≤ ε^5) :
    Near b f ε := by
  let F := fun (s : ℝ) (z : Top.Cell b) => ‖increments b f s z‖
  have h₀ (z : Top.Cell b) : F b.start z ∈ Iio (2*ε^5) := by
    have hz : increments b f b.start z = 0 := funext fun _ => sub_self _
    simp only [F,hz,norm_zero,mem_Iio]
    positivity
  have step (t : ℝ) (ht : t ∈ Icc b.start b.stop)
      (hh : ∀ s ∈ Icc b.start t, ∀ z, F s z ∈ Iic (2*ε^5)) :
      ∀ z, F t z ∈ Iio (2*ε^5) := by
    have hn : Near (through b t ht.1) f ε := by
      intro s hs z α hα
      let a : LowWords := ⟨⟨α.length,by omega⟩,α.get⟩
      have hh' := (norm_le_pi_norm (increments b f s z) a).trans (show F s z ≤ 2*ε^5 from hh s hs z)
      simpa only [increments,a,List.ofFn_get] using hh'
    intro z
    have hb : F t z ≤ ε^5 := (pi_norm_le_iff_of_nonneg (pow_pos he 5).le).mpr
      fun α => improve t ht hn z (List.ofFn α.2) (by rw [List.length_ofFn]; omega)
    exact hb.trans_lt (by linarith only [pow_pos he 5])
  have ht := Compression.first_contact (F := F) (increments_continuous h)
    isOpen_Iio isClosed_Iic Iio_subset_Iic_self h₀ step
  intro s hs z α hα
  let a : LowWords := ⟨⟨α.length,by omega⟩,α.get⟩
  have hh := (norm_le_pi_norm (increments b f s z) a).trans (show F s z ≤ 2*ε^5 from le_of_lt (ht s hs z))
  simpa only [increments,a,List.ofFn_get] using hh

end MHDFourCusp.Terminal.EntranceCell
end
