import Direct300.Schedule

namespace Direct300.S5693

def slice : Slice := ⟨19945295945, 19948639922, 66276178302, 66287822251, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208999 := by decide +kernel

def plan : Schedule 19945295945 19948639922 66276178302 66287822251 :=
  .leaf slice bounds.1

end Direct300.S5693
