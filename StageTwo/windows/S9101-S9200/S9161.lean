import Direct300.Schedule

namespace Direct300.S9161

def slice : Slice := ⟨31414203606, 31417479568, 106657394842, 106669038790, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204748 := by decide +kernel

def plan : Schedule 31414203606 31417479568 106657394842 106669038790 :=
  .leaf slice bounds.1

end Direct300.S9161
