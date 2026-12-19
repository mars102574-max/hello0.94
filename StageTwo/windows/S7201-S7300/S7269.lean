import Direct300.Schedule

namespace Direct300.S7269

def slice : Slice := ⟨25186393101, 25189701797, 84627042567, 84638686515, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206794 := by decide +kernel

def plan : Schedule 25186393101 25189701797 84627042567 84638686515 :=
  .leaf slice bounds.1

end Direct300.S7269
