import Direct300.Schedule

namespace Direct300.S2854

def slice : Slice := ⟨10322172984, 10325621065, 33217397883, 33229042894, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215506 := by decide +kernel

def plan : Schedule 10322172984 10325621065 33217397883 33229042894 :=
  .leaf slice bounds.1

end Direct300.S2854
