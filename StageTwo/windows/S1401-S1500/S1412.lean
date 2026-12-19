import Direct300.Schedule

namespace Direct300.S1412

def slice : Slice := ⟨5279162267, 5282722829, 16425294288, 16436939297, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222536 := by decide +kernel

def plan : Schedule 5279162267 5282722829 16425294288 16436939297 :=
  .leaf slice bounds.1

end Direct300.S1412
