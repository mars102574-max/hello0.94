import Direct300.Schedule

namespace Direct300.S1704

def slice : Slice := ⟨6314220026, 6317749844, 19825637042, 19837282049, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220614 := by decide +kernel

def plan : Schedule 6314220026 6317749844 19825637042 19837282049 :=
  .leaf slice bounds.1

end Direct300.S1704
