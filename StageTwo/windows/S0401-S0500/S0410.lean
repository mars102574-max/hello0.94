import Direct300.Schedule

namespace Direct300.S0410

def slice : Slice := ⟨1630193315, 1633965439, 4767218051, 4778850021, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 235758 := by decide +kernel

def plan : Schedule 1630193315 1633965439 4767218051 4778850021 :=
  .leaf slice bounds.1

end Direct300.S0410
