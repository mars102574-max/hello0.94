import Direct300.Schedule

namespace Direct300.S0554

def slice : Slice := ⟨2169248268, 2172965638, 6442221677, 6453853647, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232336 := by decide +kernel

def plan : Schedule 2169248268 2172965638 6442221677 6453853647 :=
  .leaf slice bounds.1

end Direct300.S0554
