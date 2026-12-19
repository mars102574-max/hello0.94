import Direct300.Schedule

namespace Direct300.S6464

def slice : Slice := ⟨22516244621, 22519570170, 75253663294, 75265307242, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207847 := by decide +kernel

def plan : Schedule 22516244621 22519570170 75253663294 75265307242 :=
  .leaf slice bounds.1

end Direct300.S6464
