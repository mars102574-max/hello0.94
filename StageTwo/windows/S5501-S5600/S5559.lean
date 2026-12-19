import Direct300.Schedule

namespace Direct300.S5559

def slice : Slice := ⟨19496969229, 19500316684, 64715889080, 64727533028, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209216 := by decide +kernel

def plan : Schedule 19496969229 19500316684 64715889080 64727533028 :=
  .leaf slice bounds.1

end Direct300.S5559
