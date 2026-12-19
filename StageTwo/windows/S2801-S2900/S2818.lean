import Direct300.Schedule

namespace Direct300.S2818

def slice : Slice := ⟨10198005771, 10201455819, 32798177544, 32809822553, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215628 := by decide +kernel

def plan : Schedule 10198005771 10201455819 32798177544 32809822553 :=
  .leaf slice bounds.1

end Direct300.S2818
