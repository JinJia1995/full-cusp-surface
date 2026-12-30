import MHDFourCusp.Family

namespace MHDFourCusp.Family

/-- Order the four families by their paper indices. -/
instance : LinearOrder Family := LinearOrder.lift' index index_injective

theorem lt_iff {i j : Family} : i < j ↔ i.index < j.index := Iff.rfl

end MHDFourCusp.Family
