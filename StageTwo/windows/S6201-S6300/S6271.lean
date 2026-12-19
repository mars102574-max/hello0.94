import Direct300.Schedule

namespace Direct300.S6271

def slice : Slice := ⟨21873991019, 21877320949, 73006381057, 73018025007, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208121 := by decide +kernel

def plan : Schedule 21873991019 21877320949 73006381057 73018025007 :=
  .leaf slice bounds.1

end Direct300.S6271
