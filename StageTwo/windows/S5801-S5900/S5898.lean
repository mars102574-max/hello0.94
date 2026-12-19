import Direct300.Schedule

namespace Direct300.S5898

def slice : Slice := ⟨20630282331, 20633621155, 68663187930, 68674831878, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208677 := by decide +kernel

def plan : Schedule 20630282331 20633621155 68663187930 68674831878 :=
  .leaf slice bounds.1

end Direct300.S5898
