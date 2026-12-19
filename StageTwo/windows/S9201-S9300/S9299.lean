import Direct300.Schedule

namespace Direct300.S9299

def slice : Slice := ⟨31866142616, 31869416485, 108264259857, 108275903808, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204617 := by decide +kernel

def plan : Schedule 31866142616 31869416485 108264259857 108275903808 :=
  .leaf slice bounds.1

end Direct300.S9299
