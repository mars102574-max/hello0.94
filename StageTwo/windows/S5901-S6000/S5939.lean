import Direct300.Schedule

namespace Direct300.S5939

def slice : Slice := ⟨20767153970, 20770491788, 69140589854, 69152233805, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208614 := by decide +kernel

def plan : Schedule 20767153970 20770491788 69140589854 69152233805 :=
  .leaf slice bounds.1

end Direct300.S5939
