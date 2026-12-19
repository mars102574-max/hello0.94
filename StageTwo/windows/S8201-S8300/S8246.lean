import Direct300.Schedule

namespace Direct300.S8246

def slice : Slice := ⟨28410043396, 28413334169, 96003181133, 96014825081, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205674 := by decide +kernel

def plan : Schedule 28410043396 28413334169 96003181133 96014825081 :=
  .leaf slice bounds.1

end Direct300.S8246
