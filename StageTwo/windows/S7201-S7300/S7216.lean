import Direct300.Schedule

namespace Direct300.S7216

def slice : Slice := ⟨25011003997, 25014313739, 84009913248, 84021557196, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206859 := by decide +kernel

def plan : Schedule 25011003997 25014313739 84009913248 84021557196 :=
  .leaf slice bounds.1

end Direct300.S7216
