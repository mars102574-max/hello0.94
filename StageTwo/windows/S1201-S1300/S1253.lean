import Direct300.Schedule

namespace Direct300.S1253

def slice : Slice := ⟨4711481949, 4715062326, 14573737787, 14585382799, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 223774 := by decide +kernel

def plan : Schedule 4711481949 4715062326 14573737787 14585382799 :=
  .leaf slice bounds.1

end Direct300.S1253
