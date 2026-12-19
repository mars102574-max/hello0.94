import Direct300.Schedule

namespace Direct300.S8118

def slice : Slice := ⟨27988682088, 27991975074, 94512755610, 94524399558, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205812 := by decide +kernel

def plan : Schedule 27988682088 27991975074 94512755610 94524399558 :=
  .leaf slice bounds.1

end Direct300.S8118
