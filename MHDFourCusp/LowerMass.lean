import MHDFourCusp.LowerSum
import MHDFourCusp.PressureCollar

/-!
# The lower inequality on a pressure slice

All weights are fixed at the time of integration. In particular
neither differentiation of a minimizing label nor a choice between
different minimizing points enters this estimate.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (w positive lower raw)
open Recovery.Product (power Data density size scale Coefficients LowerUniform)
open StripNorm (UniformTest)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {U P m A J₀ : ℝ}

variable {G L₁ L₂ T : ℝ}

open LowerMatrix (Separation First Threshold)


open Hierarchy (weighted remaining waveDamping bigBound sliceSup direct EndSigns)
open Recovery.Product (Uniform)

variable {B C δ₁ S V : ℝ}


def volume (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) :=
  weighted b q (lower N) (fun α => b.mass (err q cut ν α))

theorem split (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (t : ℝ) :
    Hierarchy.unpaid b q cut ν N t = volume b q cut ν N t + Hierarchy.collars b q cut ν N t := by
  unfold Hierarchy.unpaid volume Hierarchy.collars
  have hu : weighted b q (lower N) (Hierarchy.lowerRest b q cut ν) t =
      weighted b q (lower N) (fun α => b.mass (err q cut ν α)) t +
      weighted b q (lower N) (fun α => b.collar ((graph q cut ν).current (field q α))) t := by
    unfold weighted
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  rw [hu]
  ring

theorem mass_aggregate (f : Word → Point → ℝ)
    (hp : 0 < μ b q t) (ht : t ∈ Icc b.start b.stop) (hf : ∀ α, b.Joint (f α)) (N : ℕ) :
    b.Joint (aggregate N (μ b q t) f) ∧ b.mass (aggregate N (μ b q t) f) t =
      weighted b q (lower N) (fun α => b.mass (f α)) t := by
  obtain ⟨hj,he⟩ := Hierarchy.sum_mass (lower N)
    (fun α x => (weight (μ b q t) α)^2 * f α x)
    (fun α => (hf α).const_mul _) ht
  refine ⟨hj,he.trans ?_⟩
  simp only [b.mass_const_mul,square hp]
  rfl

variable (h : Tube b q cut u r R D c₀) (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
  (a : Bounds b q cut ν δ c L) (hc : 0 < c) (e : EndSigns b q V)
  (l : LowerUniform q.e K N (bigBound S R V L) A)
  (p : Uniform q.e K N (bigBound S R V L) P)
  (hs : Separation q.e K G) (hf : First q.e K D L L₁)
  (hb : LowerRows.Range q.e K D L₂)
  (he : b.On (Test q cut ν N G L₁ L₂ M H (bigBound S R V L) A c J₀ T))
include h g a hc e l p hs hf hb he

theorem mass (ht : t ∈ Icc b.start b.stop) (ha : sliceSup b q N S t) :
    volume b q cut ν N t ≤ 1/2 * weighted b q (lower N) (waveDamping b q cut ν c) t +
      fee N M L₁ L₂ (bigBound S R V L) P c J₀ T * ρ (μ b q t) * direct b q N t := by
  let m := μ b q t
  let C' := fee N M L₁ L₂ (bigBound S R V L) P c J₀ T * ρ m
  have hm : 0 < m := h.clock.pos t ht
  have hw := Hierarchy.full_slope h a e ht
  obtain ⟨hj,hh⟩ := mass_aggregate (err q cut ν) hm ht
    (fun α => ((h.column α).strip ν).errors ((h.column α).local_balance ν)) N
  obtain ⟨hd,hv⟩ := mass_aggregate (damp q cut ν c) hm ht
    (fun α => ((h.column α).strip ν).damping c) N
  obtain ⟨hg,hr⟩ := Recovery.Product.density_mass h ht N
  have hx := (hd.const_mul (1/2)).add (hg.const_mul C')
  have hu := Hierarchy.mass_at hj hx ht (by
    intro z hz
    have hk := Hierarchy.on_range h g t ht z hz
    have hD := h.derivative t ht z hz
    exact sum g.test hk (Recovery.Product.slice_data h ht ha hw hz) l
      (p.at_slice g h ht ha hw hz) hs hf hD a (fun _ hv => hv t ht z hz) hc
      (hb rfl (h.smooth t ht z hz) hk hD) (he t ht z hz))
  rw [hh,(hd.const_mul (1/2)).mass_add (hg.const_mul C') ht,
      b.mass_const_mul,b.mass_const_mul,hv,hr] at hu
  exact hu

end MHDFourCusp.MHD.PressureWord.LowerTest
end
