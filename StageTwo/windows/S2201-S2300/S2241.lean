import Direct300.Schedule

namespace Direct300.S2241

def slice : Slice := ⟨8197386594, 8200872530, 26079007104, 26090652114, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217871 := by decide +kernel

def plan : Schedule 8197386594 8200872530 26079007104 26090652114 :=
  .leaf slice bounds.1

end Direct300.S2241
