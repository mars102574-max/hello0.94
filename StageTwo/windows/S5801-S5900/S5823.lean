import Direct300.Schedule

namespace Direct300.S5823

def slice : Slice := ⟨20379799882, 20383140568, 67789891725, 67801535672, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208793 := by decide +kernel

def plan : Schedule 20379799882 20383140568 67789891725 67801535672 :=
  .leaf slice bounds.1

end Direct300.S5823
