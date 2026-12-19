import Direct300.Schedule

namespace Direct300.S8923

def slice : Slice := ⟨30634085332, 30637364988, 103886134880, 103897778833, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204979 := by decide +kernel

def plan : Schedule 30634085332 30637364988 103886134880 103897778833 :=
  .leaf slice bounds.1

end Direct300.S8923
