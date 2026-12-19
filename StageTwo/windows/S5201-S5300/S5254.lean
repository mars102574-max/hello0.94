import Direct300.Schedule

namespace Direct300.S5254

def slice : Slice := ⟨18474743218, 18478098941, 61164484512, 61176128460, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209733 := by decide +kernel

def plan : Schedule 18474743218 18478098941 61164484512 61176128460 :=
  .leaf slice bounds.1

end Direct300.S5254
