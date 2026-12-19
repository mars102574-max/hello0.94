import Direct300.Schedule

namespace Direct300.S7185

def slice : Slice := ⟨24908392147, 24911702505, 83648950813, 83660594764, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206898 := by decide +kernel

def plan : Schedule 24908392147 24911702505 83648950813 83660594764 :=
  .leaf slice bounds.1

end Direct300.S7185
