import Direct300.Schedule

namespace Direct300.S2155

def slice : Slice := ⟨7897328212, 7900820351, 25077536292, 25089181304, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218259 := by decide +kernel

def plan : Schedule 7897328212 7900820351 25077536292 25089181304 :=
  .leaf slice bounds.1

end Direct300.S2155
