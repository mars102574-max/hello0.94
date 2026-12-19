import Direct300.Schedule

namespace Direct300.S7193

def slice : Slice := ⟨24934874452, 24938184651, 83742102409, 83753746360, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206888 := by decide +kernel

def plan : Schedule 24934874452 24938184651 83742102409 83753746360 :=
  .leaf slice bounds.1

end Direct300.S7193
