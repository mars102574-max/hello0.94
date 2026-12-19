import Direct300.Schedule

namespace Direct300.S2425

def slice : Slice := ⟨8837643810, 8841117302, 28221688840, 28233333847, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217094 := by decide +kernel

def plan : Schedule 8837643810 8841117302 28221688840 28233333847 :=
  .leaf slice bounds.1

end Direct300.S2425
