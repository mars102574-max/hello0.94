import Direct300.Schedule

namespace Direct300.S6270

def slice : Slice := ⟨21870661067, 21873991019, 72994737109, 73006381057, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208122 := by decide +kernel

def plan : Schedule 21870661067 21873991019 72994737109 73006381057 :=
  .leaf slice bounds.1

end Direct300.S6270
