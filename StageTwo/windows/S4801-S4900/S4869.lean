import Direct300.Schedule

namespace Direct300.S4869

def slice : Slice := ⟨17180655162, 17184022100, 56681563989, 56693207941, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210434 := by decide +kernel

def plan : Schedule 17180655162 17184022100 56681563989 56693207941 :=
  .leaf slice bounds.1

end Direct300.S4869
