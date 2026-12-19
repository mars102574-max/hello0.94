import Direct300.Schedule

namespace Direct300.S9338

def slice : Slice := ⟨31993812359, 31997085642, 108718373885, 108730017835, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204581 := by decide +kernel

def plan : Schedule 31993812359 31997085642 108718373885 108730017835 :=
  .leaf slice bounds.1

end Direct300.S9338
