import Direct300.Schedule

namespace Direct300.S4278

def slice : Slice := ⟨15185205428, 15188591911, 49799891310, 49811536319, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211656 := by decide +kernel

def plan : Schedule 15185205428 15188591911 49799891310 49811536319 :=
  .leaf slice bounds.1

end Direct300.S4278
