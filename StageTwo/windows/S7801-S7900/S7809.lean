import Direct300.Schedule

namespace Direct300.S7809

def slice : Slice := ⟨26970302429, 26973600918, 90914775242, 90926419193, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206156 := by decide +kernel

def plan : Schedule 26970302429 26973600918 90914775242 90926419193 :=
  .leaf slice bounds.1

end Direct300.S7809
