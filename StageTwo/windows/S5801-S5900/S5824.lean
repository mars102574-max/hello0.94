import Direct300.Schedule

namespace Direct300.S5824

def slice : Slice := ⟨20383140568, 20386481230, 67801535672, 67813179622, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208792 := by decide +kernel

def plan : Schedule 20383140568 20386481230 67801535672 67813179622 :=
  .leaf slice bounds.1

end Direct300.S5824
