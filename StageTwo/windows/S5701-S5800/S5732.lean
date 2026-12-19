import Direct300.Schedule

namespace Direct300.S5732

def slice : Slice := ⟨20075692116, 20079035098, 66730292326, 66741936278, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208937 := by decide +kernel

def plan : Schedule 20075692116 20079035098 66730292326 66741936278 :=
  .leaf slice bounds.1

end Direct300.S5732
