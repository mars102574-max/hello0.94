import Direct300.Schedule

namespace Direct300.S7532

def slice : Slice := ⟨26055911681, 26059215306, 87689401259, 87701045206, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206477 := by decide +kernel

def plan : Schedule 26055911681 26059215306 87689401259 87701045206 :=
  .leaf slice bounds.1

end Direct300.S7532
