import Direct300.Schedule

namespace Direct300.S2070

def slice : Slice := ⟨7600223171, 7603721711, 24087710490, 24099355501, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218659 := by decide +kernel

def plan : Schedule 7600223171 7603721711 24087710490 24099355501 :=
  .leaf slice bounds.1

end Direct300.S2070
