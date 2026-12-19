import Direct300.Schedule

namespace Direct300.S8052

def slice : Slice := ⟨27771306326, 27774600468, 93744254949, 93755898897, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205884 := by decide +kernel

def plan : Schedule 27771306326 27774600468 93744254949 93755898897 :=
  .leaf slice bounds.1

end Direct300.S8052
