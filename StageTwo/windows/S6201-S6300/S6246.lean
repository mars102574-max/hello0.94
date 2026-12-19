import Direct300.Schedule

namespace Direct300.S6246

def slice : Slice := ⟨21790735273, 21794065781, 72715282321, 72726926272, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208157 := by decide +kernel

def plan : Schedule 21790735273 21794065781 72715282321 72726926272 :=
  .leaf slice bounds.1

end Direct300.S6246
