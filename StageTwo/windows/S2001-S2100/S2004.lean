import Direct300.Schedule

namespace Direct300.S2004

def slice : Slice := ⟨7369147299, 7372651011, 23319139869, 23330784880, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218982 := by decide +kernel

def plan : Schedule 7369147299 7372651011 23319139869 23330784880 :=
  .leaf slice bounds.1

end Direct300.S2004
