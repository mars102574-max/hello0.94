import Direct300.Schedule

namespace Direct300.S7333

def slice : Slice := ⟨25398110158, 25401417603, 85372255326, 85383899278, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206716 := by decide +kernel

def plan : Schedule 25398110158 25401417603 85372255326 85383899278 :=
  .leaf slice bounds.1

end Direct300.S7333
