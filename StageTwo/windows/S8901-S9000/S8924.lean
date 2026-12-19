import Direct300.Schedule

namespace Direct300.S8924

def slice : Slice := ⟨30637364988, 30640644627, 103897778833, 103909422780, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204978 := by decide +kernel

def plan : Schedule 30637364988 30640644627 103897778833 103909422780 :=
  .leaf slice bounds.1

end Direct300.S8924
