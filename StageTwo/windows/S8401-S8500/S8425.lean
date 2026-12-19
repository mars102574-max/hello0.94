import Direct300.Schedule

namespace Direct300.S8425

def slice : Slice := ⟨28998820778, 29002108518, 98087448079, 98099092028, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205484 := by decide +kernel

def plan : Schedule 28998820778 29002108518 98087448079 98099092028 :=
  .leaf slice bounds.1

end Direct300.S8425
