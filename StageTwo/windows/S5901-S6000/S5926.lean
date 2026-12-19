import Direct300.Schedule

namespace Direct300.S5926

def slice : Slice := ⟨20723760115, 20727098251, 68989218513, 69000862463, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208634 := by decide +kernel

def plan : Schedule 20723760115 20727098251 68989218513 69000862463 :=
  .leaf slice bounds.1

end Direct300.S5926
