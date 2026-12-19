import Direct300.Schedule

namespace Direct300.S4344

def slice : Slice := ⟨15408638760, 15412022955, 50568461933, 50580106940, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211513 := by decide +kernel

def plan : Schedule 15408638760 15412022955 50568461933 50580106940 :=
  .leaf slice bounds.1

end Direct300.S4344
