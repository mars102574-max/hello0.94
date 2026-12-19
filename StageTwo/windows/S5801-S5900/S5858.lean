import Direct300.Schedule

namespace Direct300.S5858

def slice : Slice := ⟨20496709076, 20500048891, 68197429952, 68209073903, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208739 := by decide +kernel

def plan : Schedule 20496709076 20500048891 68197429952 68209073903 :=
  .leaf slice bounds.1

end Direct300.S5858
