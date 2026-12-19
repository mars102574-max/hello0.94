import Direct300.Schedule

namespace Direct300.S8426

def slice : Slice := ⟨29002108518, 29005396241, 98099092028, 98110735978, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205483 := by decide +kernel

def plan : Schedule 29002108518 29005396241 98099092028 98110735978 :=
  .leaf slice bounds.1

end Direct300.S8426
