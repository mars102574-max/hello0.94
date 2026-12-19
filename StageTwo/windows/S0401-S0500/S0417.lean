import Direct300.Schedule

namespace Direct300.S0417

def slice : Slice := ⟨1656588788, 1660357791, 4848641840, 4860273808, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235563 := by decide +kernel

def plan : Schedule 1656588788 1660357791 4848641840 4860273808 :=
  .leaf slice bounds.1

end Direct300.S0417
