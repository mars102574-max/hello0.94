import Direct300.Schedule

namespace Direct300.S1444

def slice : Slice := ⟨5393042783, 5396599652, 16797934590, 16809579598, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222305 := by decide +kernel

def plan : Schedule 5393042783 5396599652 16797934590 16809579598 :=
  .leaf slice bounds.1

end Direct300.S1444
