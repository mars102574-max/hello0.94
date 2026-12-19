import Direct300.Schedule

namespace Direct300.S7764

def slice : Slice := ⟨26821851579, 26825150889, 90390797521, 90402441472, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206207 := by decide +kernel

def plan : Schedule 26821851579 26825150889 90390797521 90402441472 :=
  .leaf slice bounds.1

end Direct300.S7764
