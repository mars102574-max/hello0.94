import Direct300.Schedule

namespace Direct300.S4245

def slice : Slice := ⟨15073431820, 15076819462, 49415605998, 49427251010, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211728 := by decide +kernel

def plan : Schedule 15073431820 15076819462 49415605998 49427251010 :=
  .leaf slice bounds.1

end Direct300.S4245
