import Direct300.Schedule

namespace Direct300.S5694

def slice : Slice := ⟨19948639922, 19951983874, 66287822251, 66299466201, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208997 := by decide +kernel

def plan : Schedule 19948639922 19951983874 66287822251 66299466201 :=
  .leaf slice bounds.1

end Direct300.S5694
