import Direct300.Schedule

namespace Direct300.S5741

def slice : Slice := ⟨20105778036, 20109120789, 66835087874, 66846731823, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208923 := by decide +kernel

def plan : Schedule 20105778036 20109120789 66835087874 66846731823 :=
  .leaf slice bounds.1

end Direct300.S5741
