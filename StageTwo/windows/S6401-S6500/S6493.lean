import Direct300.Schedule

namespace Direct300.S6493

def slice : Slice := ⟨22612676509, 22616001413, 75591337825, 75602981776, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207807 := by decide +kernel

def plan : Schedule 22612676509 22616001413 75591337825 75602981776 :=
  .leaf slice bounds.1

end Direct300.S6493
