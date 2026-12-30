import MHDFourCusp.GeneralEndpointControl

/-!
# Common amplitude threshold on every terminal window

The last argument in each use of compactness is strict positivity
at zero amplitude. No minimum gap between different times occurs.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7800
namespace MHDFourCusp.MHD.General.Endpoint
open Set Filter Topology Localization
open scoped ContDiff
noncomputable section

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {d : P → Profile} {S : Set ℝ} {η L K D δ r C M : ℝ}

theorem windows (ht : Continuous fun p => (d p).τ)
    (hσ : Continuous fun p => (d p).σ) (hk : Continuous fun p => (d p).k)
    (hκ : Continuous fun p => (d p).curvature)
    (hη : 0 < η) (hδ : 0 < δ) (hr : 0 < r) (K L D : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p, let u := d p
      u.lowerCost η L D δ * ε < u.k*δ ∧
      2*u.lowerCost η L D δ * ε^2 < η/2*r^2 ∧
      u.secondCost K D δ * ε ≤ u.curvature/4 ∧ (D+K)*ε ≤ u.k/4 := by
  have hl := (lower_cont ht hσ η L D δ).comp (continuous_snd (X := ℝ))
  have hs := (second_cont ht hσ K D δ).comp (continuous_snd (X := ℝ))
  have h₁ := uniform_lt (hl.mul continuous_fst) ((hk.mul (continuous_const (y := δ))).comp
    continuous_snd) (fun p => by simpa using mul_pos (d p).k_pos hδ)
  have h₂ := uniform_lt (((continuous_const (y := (2:ℝ))).mul hl).mul (continuous_fst.pow 2))
    (continuous_const (y := η/2*r^2)) (fun p => by
      simpa using mul_pos (half_pos hη) (sq_pos_of_pos hr))
  have h₃ := uniform_lt (hs.mul continuous_fst) ((hκ.div_const 4).comp continuous_snd)
    (fun p => by simpa using div_pos (d p).curvature_pos (by norm_num : (0:ℝ)<4))
  have h₄ := uniform_lt (f := fun z : ℝ × P => (D+K)*z.1)
    (continuous_const.mul continuous_fst) ((hk.div_const 4).comp continuous_snd)
    (fun p => by simpa using div_pos (d p).k_pos (by norm_num : (0:ℝ)<4))
  filter_upwards [h₁,h₂,h₃,h₄] with ε h₁ h₂ h₃ h₄ p
  exact ⟨h₁ p,h₂ p,(h₃ p).le,(h₄ p).le⟩

theorem family {d : Family → P → Profile} {g : Family → P → ℝ}
    (hS : IsCompact S) (hv : Convex ℝ S)
    (hη : 0 < η) (hbase : ∀ i p, (d i p).Control S η L)
    (hg : ∀ i p, g i p ≠ 0) (hgc : ∀ i, Continuous (g i))
    (hc : ∀ i, Continuous fun p => (d i p).c)
    (ha : ∀ i, Continuous fun p => (d i p).a₀)
    (ht : ∀ i, Continuous fun p => (d i p).τ)
    (hσ : ∀ i, Continuous fun p => (d i p).σ)
    (hk : ∀ i, Continuous fun p => (d i p).k)
    (hP : ∀ i, LabelJets fun p => (d i p).P)
    (hB : ∀ i, LabelJets fun p => (d i p).B)
    (hQ : ∀ i, LabelJets fun p => (d i p).Q)
    (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ r₀ > (0:ℝ), ∃ M > (0:ℝ), ∀ r > (0:ℝ), r ≤ r₀ →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i p T U J X v G A,
        (d i p).JetRegion S D δ r (g i p) ε T U J X v G A →
          ∃ a, (d i p).Cusp δ r (g i p) ε T M J X v G a := by
  have hκ (i) := curvature_cont (d := d i) (hP i) (ha i) (ht i)
  have first := eventually_all.mpr (fun i => derivative_controls (d := d i) hS hv
    (fun p => (hbase i p).center) (hP i) (hB i) (hQ i))
  obtain ⟨K,hK,hder⟩ := ((eventually_gt_atTop (0:ℝ)).and first).exists
  have second := eventually_all.mpr (fun i =>
    narrow (d := d i) hK (ht i) (hk i) (hκ i))
  obtain ⟨r₀,hr₀,nar⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    second).exists
  have third := eventually_all.mpr fun i => eventually_bound
    (contact_cont (d := d i) (ht i) (hc i) (hσ i) (hk i) η L D δ)
  obtain ⟨C,initial⟩ := third.exists
  have fourth := eventually_all.mpr fun i => eventually_bound
    (cost_cont (d := d i) (ht i) (hσ i) (hκ i) (hgc i) (hg i) K D δ C)
  obtain ⟨M,hM,final⟩ := ((eventually_gt_atTop (0:ℝ)).and fourth).exists
  refine ⟨r₀,hr₀,M,hM,?_⟩
  intro r hr hr'
  have common := eventually_all.mpr fun i =>
    windows (d := d i) (ht i) (hσ i) (hk i) (hκ i) hη hδ hr K L D
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1),common]
    with ε he h i p T U J X v G A reg
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h i p
  exact Profile.endpoint_at (hbase i p) (hder i p) (hg i p) hD hδ hr (nar i p r hr')
    he.1 he.2.le h₁ h₂ h₃ h₄ (initial i p) (final i p) reg

end
end MHDFourCusp.MHD.General.Endpoint
#print axioms MHDFourCusp.MHD.General.Endpoint.family
