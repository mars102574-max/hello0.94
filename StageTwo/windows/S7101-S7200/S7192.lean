import Direct300.Schedule

namespace Direct300.S7192

def slice : Slice := ⟨24931564234, 24934874452, 83730458461, 83742102409, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206889 := by decide +kernel

def plan : Schedule 24931564234 24934874452 83730458461 83742102409 :=
  .leaf slice bounds.1

end Direct300.S7192
