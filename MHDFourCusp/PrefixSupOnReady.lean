import MHDFourCusp.PrefixCoreCosts
import MHDFourCusp.PressureEmbeddingDrift

/-! The same short-spacing scale used in the projected error gives the
relaxed supremum on this physical slice. Only the exterior collar
and the existing raw-energy bootstrap enter the embedding. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord
open ClockVariation
open PressureRows (Chart)
open PressureEnergy (Box)
open Hierarchy (direct sliceSup)

theorem prefix_slice_sup {i : Family}
    {κ R D D₂ A Λ : ℝ} {k : PrefixCosts i κ R D D₂ A Λ}
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c t C F K G L B : ℝ} {N : ℕ}
    (ready : k.Ready ψ b f ε c) (e : Sobolev.Embeds b C)
    (he : 0 < ε) (hε : ε ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ht : t ∈ Icc b.start b.stop) (hc : Sobolev.Collar b f N F t)
    (hb : ε^2 * direct b f N t ≤ K) (hL : Sobolev.Low b f L t)
    (hscale : MHD.PressureWord.Top.μ b f t ^ (1/10 : ℝ) ≤ G*ε)
    (hB : 1 ≤ B) (hLB : L ≤ B) (hFB : Sobolev.factor b C F K * G ≤ B) :
    sliceSup b f N B t := by
  have hraw : direct b f N t ≤ K / ε^2 := (le_div_iff₀ (pow_pos he 2)).mpr
    (by simpa only [mul_comm] using hb)
  apply Sobolev.Embeds.slice_of_short e ready.tube ht hc hraw hL hB hLB
  have hfactor := Sobolev.factor_scaled_direct (b := b) (A := F) he hε hC hK
  calc
    _ ≤ (Sobolev.factor b C F K / ε) * MHD.PressureWord.Top.μ b f t ^ (1/10 : ℝ) :=
      mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg (ready.tube.clock.pos t ht).le _)
    _ ≤ (Sobolev.factor b C F K / ε) * (G*ε) :=
      mul_le_mul_of_nonneg_left hscale (div_nonneg (Sobolev.factor_nonneg b hC F K) he.le)
    _ = Sobolev.factor b C F K * G := by field_simp [he.ne'] <;> ring
    _ ≤ B := hFB

end MHDFourCusp.Terminal.EntranceCell

#print axioms MHDFourCusp.Terminal.EntranceCell.prefix_slice_sup
