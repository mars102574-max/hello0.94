import Direct300.Schedule

namespace Direct300.S8481

def slice : Slice := ⟨29182908479, 29186195284, 98739509245, 98751153193, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205426 := by decide +kernel

def plan : Schedule 29182908479 29186195284 98739509245 98751153193 :=
  .leaf slice bounds.1

end Direct300.S8481
