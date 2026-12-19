import Direct300.Schedule

namespace Direct300.S8801

def slice : Slice := ⟨30233848712, 30237130302, 102465573053, 102477217004, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205100 := by decide +kernel

def plan : Schedule 30233848712 30237130302 102465573053 102477217004 :=
  .leaf slice bounds.1

end Direct300.S8801
