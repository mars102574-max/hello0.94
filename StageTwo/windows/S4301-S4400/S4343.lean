import Direct300.Schedule

namespace Direct300.S4343

def slice : Slice := ⟨15405254530, 15408638760, 50556816923, 50568461933, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211515 := by decide +kernel

def plan : Schedule 15405254530 15408638760 50556816923 50568461933 :=
  .leaf slice bounds.1

end Direct300.S4343
