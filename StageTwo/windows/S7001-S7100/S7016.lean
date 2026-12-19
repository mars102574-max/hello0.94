import Direct300.Schedule

namespace Direct300.S7016

def slice : Slice := ⟨24348653273, 24351967038, 81681123367, 81692767314, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207111 := by decide +kernel

def plan : Schedule 24348653273 24351967038 81681123367 81692767314 :=
  .leaf slice bounds.1

end Direct300.S7016
