import MHDFourCusp.PrefixIncreasePlan
import MHDFourCusp.PrefixEndSignsFace
import MHDFourCusp.PressureCollarVolumeUnits
import MHDFourCusp.HighResidualFaceTransferSquared

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box)
open Hierarchy (sliceSup augmented direct damping EndSigns)

namespace IncreasePlan
variable {i : Family} {κ R D D₂ A S G G₀ : ℝ} {N : ℕ}
  (p : IncreasePlan i κ R D D₂ A S G G₀ N)

/-- The only exterior high-jet input is the original regular collar.
The interior high supremum is derived from the scaled direct bootstrap,
not imposed separately. The edge price is independent of ε. -/
theorem with_collar {J O H₀ C W V A₀ K_e C₀ F K L Oₛ j P : ℝ} {n₀ : ℕ}
    (o : FixedOrder i κ R J O n₀) (mc : MassControl i κ (R+1) C)
    (hW : 0 < W) (hD : 0 ≤ D) (hH : 0 < H₀) (hn : n₀ ≤ N)
    (hG : 1 ≤ G₀) (hS : 1 ≤ S) (hB : C₀+3 ≤ S) (he' : 0 ≤ K_e)
    (hK : 0 ≤ K) (hO : 0 ≤ Oₛ) (hP : 0 ≤ P)
    (range : Hierarchy.CollarUnits (fixedSelection i).e (rangeSet κ (R+1)) j P)
    (hL : L ≤ S) (hG₀ : A₀ ^ (1/10:ℝ) ≤ G₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart},
      p.k.Ready ψ b f ε (fraction i) → f.e = branch i ε →
      b.On (fun x => SmallCoefficient.Low f x ε (J+1)) →
      Top.Envelope f.e rest κ H₀ → EndSigns b f G →
      Sobolev.Embeds b Oₛ → Closing.Collar b f N j F →
      (∀ t ∈ Icc b.start b.stop, ε^2 * direct b f N t ≤ K) →
      (∀ t ∈ Icc b.start b.stop, Sobolev.Low b f L t) →
      Sobolev.factor b Oₛ F K * G₀ ≤ S →
      b.On (fun x => ∀ α : Word, α.length ≤ 13 → ‖(jet α (state f) x).2.2‖ ≤ (C₀+3)*ε^2) →
      ShortStrip.Scale (Top.μ b f) b.start (fraction i*ε) A₀ (fraction i) ε →
      b.stop-b.start ≤ 2*ε^50 → ContDiff ℝ 1 ψ →
      augmented b f ψ (p.k.ν₀/ε) N b.start ≤ V →
      Hierarchy.collarPrice b N P F ≤ K_e →
      Increase b f N W := by
  filter_upwards [p.eventually_increase o mc hW hD hH hn hG (zero_le_one.trans hS) hB he',
    Ioc_mem_nhdsGT zero_lt_one] with ε hc he
  intro ψ b f ready eq low env ends emb collar raw lowjet sf res scale dur smooth initial edge
  have sc (t : ℝ) (ht : t ∈ Icc b.start b.stop) : Top.μ b f t ^ (1/10:ℝ) ≤ G₀*ε :=
    (ShortStrip.tenth_gain ready.tube.clock scale he.2 ht).trans
      (mul_le_mul_of_nonneg_right hG₀ he.1.le)
  have sup (t : ℝ) (ht : t ∈ Icc b.start b.stop) : sliceSup b f N S t :=
    prefix_slice_sup ready emb he.1 he.2 hO hK ht (collar.sob ht) (raw t ht) (lowjet t ht)
      (sc t ht) hS hL sf
  have hkn : b.On (fun x => LowerMatrix.normalized ε (state f x) ∈ rangeSet κ (R+1)) :=
    fun t ht z hz => (ready.normalized t ht z hz).2.1
  have hE (t : ℝ) (ht : t ∈ Ico b.start b.stop) :
      Hierarchy.collars b f ψ (p.k.ν₀/ε) N t ≤ K_e/ε^8 := by
    have hi := Ico_subset_Icc_self ht
    have heq : f.e = (fixedSelection i).e.scaled ε := eq
    exact (Hierarchy.collar_uniform_bound_units ready.tube he.1 he.2 heq hi (o.low N hn)
      hP range hkn (collar.flux ready.bounds hi)).trans (edge.trans
      ((le_div_iff₀ (pow_pos he.1 8)).mpr (mul_le_of_le_one_right he' (pow_le_one₀ he.1.le he.2))))
  exact hc ready eq low env ends sup res sc scale dur smooth initial hE
end IncreasePlan
end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.IncreasePlan.with_collar
