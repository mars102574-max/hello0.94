import Direct300.Schedule

namespace Direct300.S6312

def slice : Slice := ⟨22010499253, 22013828240, 73483782981, 73495426932, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208062 := by decide +kernel

def plan : Schedule 22010499253 22013828240 73483782981 73495426932 :=
  .leaf slice bounds.1

end Direct300.S6312
