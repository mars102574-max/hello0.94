import Direct300.Schedule

namespace Direct300.S0932

def slice : Slice := ⟨3555622881, 3559249172, 10839106193, 10850738162, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226644 := by decide +kernel

def plan : Schedule 3555622881 3559249172 10839106193 10850738162 :=
  .leaf slice bounds.1

end Direct300.S0932
