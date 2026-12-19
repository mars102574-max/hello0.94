import Direct300.Schedule

namespace Direct300.S7301

def slice : Slice := ⟨25292261646, 25295569715, 84999648945, 85011292895, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206755 := by decide +kernel

def plan : Schedule 25292261646 25295569715 84999648945 85011292895 :=
  .leaf slice bounds.1

end Direct300.S7301
