import Direct300.Schedule

namespace Direct300.S1803

def slice : Slice := ⟨6663219837, 6666740520, 20978492975, 20990137983, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220043 := by decide +kernel

def plan : Schedule 6663219837 6666740520 20978492975 20990137983 :=
  .leaf slice bounds.1

end Direct300.S1803
