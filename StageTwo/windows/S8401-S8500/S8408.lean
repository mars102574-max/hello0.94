import Direct300.Schedule

namespace Direct300.S8408

def slice : Slice := ⟨28942926635, 28946214660, 97889500938, 97901144889, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205502 := by decide +kernel

def plan : Schedule 28942926635 28946214660 97889500938 97901144889 :=
  .leaf slice bounds.1

end Direct300.S8408
