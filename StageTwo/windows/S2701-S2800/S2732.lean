import Direct300.Schedule

namespace Direct300.S2732

def slice : Slice := ⟨9901093477, 9904548337, 31796706733, 31808351741, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215929 := by decide +kernel

def plan : Schedule 9901093477 9904548337 31796706733 31808351741 :=
  .leaf slice bounds.1

end Direct300.S2732
