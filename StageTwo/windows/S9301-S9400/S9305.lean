import Direct300.Schedule

namespace Direct300.S9305

def slice : Slice := ⟨31885785603, 31889059381, 108334123556, 108345767504, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204612 := by decide +kernel

def plan : Schedule 31885785603 31889059381 108334123556 108345767504 :=
  .leaf slice bounds.1

end Direct300.S9305
