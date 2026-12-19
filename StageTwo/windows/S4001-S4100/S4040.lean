import Direct300.Schedule

namespace Direct300.S4040

def slice : Slice := ⟨14378207723, 14381602786, 47028379066, 47040024077, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212192 := by decide +kernel

def plan : Schedule 14378207723 14381602786 47028379066 47040024077 :=
  .leaf slice bounds.1

end Direct300.S4040
